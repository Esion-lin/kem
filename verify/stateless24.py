"""R23 Zero-QRAM Stateless ROM/QROM & qPRF Reduction Verifier + Executed Elementary Netlists
for the Dual-Parameter Family (KEM824 Primary + KEM875 Prime-NTT) & Sub-800B Record (KEM797).

Follows the exact R22 Codex-audited methodology:
  1. Every primitive block is compiled and executed in {NOT, CNOT, Toffoli} (GateCircuit):
     - 1-bit HA/FA, 17-bit Fermat mod-65537 add/sub/Karatsuba-mul, signed-17 -> mod-129/111
     - 8-bit native mod-193 add/sub/mul
     - 19-bit fixed-wire compaction MUX (with selection logic), 10-bit compaction pre-stage, 16-bit word-validity + mod-q
     - 9-bit / 8-bit cell quantizer netlist (div-by-3 for width-3, shift-sub for width-4)
     - Full 24-round FIPS 202 Keccak-f[1600] reversible netlist verified via SHAKE256 sponge against hashlib.shake_256
  2. Every structured subcircuit is functionally verified bit-for-bit against schoolbook references:
     - 512-pt Fermat NTT mod 65537 (stage-0/1 trivial twiddles 1 and 2^8 = 256) for KEM824 & KEM797
     - 16x32-pt native negacyclic NTT mod 193 for KEM875
     - 10-stage monotone butterfly compaction network (zero-collision invariant)
     - 9-level Karatsuba divide-and-conquer Base-A packer (A in {43, 48, 37})
  3. Exact rational stateless simulation bounds B_C^st and B_Q^st via Clean-WOW Sandwich Lemma
     and exact projected-evolution inequality (using 320-bit upward rational square roots).
  4. Full query-group gate accounting (EncCheck_rev + 2*D512_rev + exact SHAKE256 perms across
     all 7 hash domains + H_q) with exact integer-power exponent assertions.
"""
from fractions import Fraction as F
from math import isqrt, log2
import csv
import hashlib
import json
import math
import random
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import family_params as fp


def need(ok: bool, msg: str):
    if not ok:
        raise AssertionError(msg)


def up_sqrt(x: F) -> F:
    """Exact upward rational square root with 320 fractional bits."""
    r = F(isqrt((x.numerator << 640) // x.denominator) + 1, 1 << 320)
    need((r - F(1, 1 << 320)) ** 2 <= x <= r * r, "sqrt enclosure")
    return r


def fmt_sci_up(x: F, sig: int = 4) -> str:
    """Exact upward-rounded scientific notation with `sig` digits after the decimal."""
    if x == 0:
        return "0"
    scale = 0
    v = x
    while v < 1:
        v *= 10
        scale -= 1
    while v >= 10:
        v /= 10
        scale += 1
    p10 = 10 ** sig
    a = -(-(p10 * v.numerator) // v.denominator)
    if a == 10 * p10:
        a //= 10
        scale += 1
    return f"{a // p10}.{a % p10:0{sig}d}e{scale:+03d}"


def ceil_log2_pow10(val_num: int, val_den: int = 1) -> str:
    """Exact upward-rounded log2(val_num/val_den) to 2 decimal places verified via 100th powers."""
    f = math.log2(val_num) - math.log2(val_den)
    x = math.ceil(f * 100.0)
    while (val_num ** 100) >= (val_den ** 100) * (1 << x):
        x += 1
    while x > 0 and (val_num ** 100) < (val_den ** 100) * (1 << (x - 1)):
        x -= 1
    need((val_num ** 100) < (val_den ** 100) * (1 << x), "exact pow100 bound")
    return f"{x / 100.0:.2f}"


class GateCircuit:
    """Executable elementary reversible circuit restricted strictly to {NOT, CNOT, Toffoli}."""

    def __init__(self, n_inputs: int):
        self.n_inputs = n_inputs
        self.n_wires = n_inputs
        self.gates = []

    def alloc(self, k: int = 1):
        base = self.n_wires
        self.n_wires += k
        return list(range(base, base + k)) if k > 1 else base

    def x(self, a: int):
        self.gates.append(("X", a))

    def cx(self, c: int, t: int):
        need(c != t, "CNOT distinct wires")
        self.gates.append(("CX", c, t))

    def ccx(self, c1: int, c2: int, t: int):
        need(len({c1, c2, t}) == 3, "Toffoli distinct wires")
        self.gates.append(("CCX", c1, c2, t))

    @property
    def gate_count(self) -> int:
        return len(self.gates)

    @property
    def ancilla_count(self) -> int:
        return self.n_wires - self.n_inputs

    def run(self, inp_bits):
        need(len(inp_bits) == self.n_inputs, "input width")
        st = list(inp_bits) + [0] * self.ancilla_count
        for g in self.gates:
            op = g[0]
            if op == "X":
                st[g[1]] ^= 1
            elif op == "CX":
                st[g[2]] ^= st[g[1]]
            else:
                st[g[3]] ^= st[g[1]] & st[g[2]]
        return st

    def add_ha(self, a: int, b: int):
        """1-bit half adder: 3 gates, 2 ancillas."""
        s = self.alloc()
        c = self.alloc()
        self.cx(a, s)
        self.cx(b, s)
        self.ccx(a, b, c)
        return s, c

    def add_fa(self, a: int, b: int, cin: int):
        """1-bit full adder: 8 gates, 5 ancillas."""
        t1 = self.alloc()
        s = self.alloc()
        t2 = self.alloc()
        t3 = self.alloc()
        cout = self.alloc()
        self.cx(a, t1)
        self.cx(b, t1)
        self.cx(t1, s)
        self.cx(cin, s)
        self.ccx(a, b, t2)
        self.ccx(t1, cin, t3)
        self.cx(t2, cout)
        self.cx(t3, cout)
        return s, cout

    def ripple_add(self, a, b, cin=None):
        """Out-of-place ripple adder using HA/FA."""
        w = len(a)
        need(len(b) == w, "adder width")
        s = []
        if cin is None:
            s0, c = self.add_ha(a[0], b[0])
        else:
            s0, c = self.add_fa(a[0], b[0], cin)
        s.append(s0)
        for i in range(1, w):
            si, c = self.add_fa(a[i], b[i], c)
            s.append(si)
        return s, c

    def add_const(self, a, const_val: int):
        """Out-of-place addition of classical constant const_val to w-bit wire a."""
        w = len(a)
        s = self.alloc(w)
        c = None
        for i in range(w):
            bit = (const_val >> i) & 1
            self.cx(a[i], s[i])
            if bit:
                self.x(s[i])
            if c is not None:
                self.cx(c, s[i])
            nxt = self.alloc(1)
            if bit:
                self.cx(a[i], nxt)
                if c is not None:
                    self.cx(c, nxt)
                    self.ccx(a[i], c, nxt)
            else:
                if c is not None:
                    self.ccx(a[i], c, nxt)
            c = nxt
        return s, c

    def sub_const(self, a, const_val: int):
        """Out-of-place subtraction a - const_val (returns (diff[w], borrow))."""
        w = len(a)
        mask = (1 << w) - 1
        inv_c = (~const_val) & mask
        s = self.alloc(w)
        c = self.alloc(1)
        self.x(c)
        for i in range(w):
            bit = (inv_c >> i) & 1
            self.cx(a[i], s[i])
            if bit:
                self.x(s[i])
            self.cx(c, s[i])
            nxt = self.alloc(1)
            if bit:
                self.cx(a[i], nxt)
                self.cx(c, nxt)
                self.ccx(a[i], c, nxt)
            else:
                self.ccx(a[i], c, nxt)
            c = nxt
        borrow = self.alloc(1)
        self.cx(c, borrow)
        self.x(borrow)
        return s, borrow

    def mux_vec(self, sel: int, when0, when1):
        """Out-of-place mux: out = when1 if sel else when0."""
        w = len(when0)
        need(len(when1) == w, "mux width")
        out = self.alloc(w)
        for i in range(w):
            self.cx(when0[i], out[i])
            t = self.alloc(1)
            self.cx(when0[i], t)
            self.cx(when1[i], t)
            self.ccx(sel, t, out[i])
        return out

    def wallace_mul(self, a, b):
        """Exact out-of-place w x w -> 2w bit Wallace/Dadda tree compressed down to height 1."""
        w = len(a)
        need(len(b) == w, "mul width")
        cols = [[] for _ in range(2 * w + 1)]
        for i in range(w):
            for j in range(w):
                p = self.alloc(1)
                self.ccx(a[i], b[j], p)
                cols[i + j].append(p)
        for k in range(2 * w):
            while len(cols[k]) >= 3:
                x, y, z = cols[k].pop(), cols[k].pop(), cols[k].pop()
                s, c = self.add_fa(x, y, z)
                cols[k].append(s)
                cols[k + 1].append(c)
            if len(cols[k]) == 2:
                x, y = cols[k].pop(), cols[k].pop()
                s, c = self.add_ha(x, y)
                cols[k].append(s)
                cols[k + 1].append(c)
        return [cols[k][0] if cols[k] else self.alloc(1) for k in range(2 * w)]


def bits_of(x: int, w: int):
    return [(x >> i) & 1 for i in range(w)]


def int_of(bits):
    return sum((b << i) for i, b in enumerate(bits))


# ---------------------------------------------------------------------------
# 1. Executed Primitive Netlists (100% Compiled & Tested)
# ---------------------------------------------------------------------------

def build_add_mod_p(p: int, w: int):
    c = GateCircuit(2 * w)
    a, b = list(range(0, w)), list(range(w, 2 * w))
    s, cout = c.ripple_add(a, b)
    diff, borrow = c.sub_const(s + [cout], p)
    out = c.mux_vec(borrow, diff[:w], s)
    return c, out


def build_sub_mod_p(p: int, w: int):
    c = GateCircuit(2 * w)
    a, b = list(range(0, w)), list(range(w, 2 * w))
    nb = c.alloc(w)
    for i in range(w):
        c.cx(b[i], nb[i])
        c.x(nb[i])
    cin = c.alloc(1)
    c.x(cin)
    diff, cout = c.ripple_add(a, nb, cin)
    borrow = c.alloc(1)
    c.cx(cout, borrow)
    c.x(borrow)
    plus_p, _ = c.add_const(diff, p)
    out = c.mux_vec(borrow, diff, plus_p)
    return c, out


def build_pow2_shift_mod_65537(k: int):
    """Exact multiplication by 2^k mod 65537 (for any k in 1..15, stages 1..4 of 512-pt NTT!).
    For 17-bit x = x_lo (16-k bits) + 2^{16-k}*x_hi (k+1 bits):
      2^k * x = 2^k * x_lo + 2^{16} * x_hi == 2^k * x_lo - x_hi (mod 65537).
    Computed in 18-bit unsigned as (2^k * x_lo + 65537) - x_hi, then 1 conditional sub of 65537.
    """
    need(1 <= k <= 15, "shift k in 1..15")
    P = 65537
    c = GateCircuit(17)
    x = list(range(17))
    lo_w = 16 - k
    hi_w = k + 1
    pad_k = [c.alloc(1)] if k == 1 else c.alloc(k)
    sh = pad_k + x[:lo_w] + [c.alloc(1)]  # 17 bits: 2^k * x_lo <= 65535
    t2, t2c = c.add_const(sh, P)  # 18 bits: in [65537, 131072]
    x_hi = x[lo_w:17]  # hi_w = k+1 bits, max <= 2^k <= 32768
    nhi = c.alloc(18)
    for i in range(hi_w):
        c.cx(x_hi[i], nhi[i])
        c.x(nhi[i])
    for i in range(hi_w, 18):
        c.x(nhi[i])
    one = c.alloc(1)
    c.x(one)
    val, _ = c.ripple_add(t2 + [t2c], nhi, one)  # in [32769, 131072]
    diff, borrow = c.sub_const(val, P)
    out = c.mux_vec(borrow, diff[:17], val[:17])
    return c, out


def build_mul_mod_65537():
    """17-bit Karatsuba Fermat mod-65537 multiplier (P = 2^16 + 1) using HA/FA Wallace trees."""
    P = 65537
    w = 17
    c = GateCircuit(2 * w)
    a, b = list(range(0, w)), list(range(w, 2 * w))
    a0, a1 = a[:9], a[9:]
    b0, b1 = b[:9], b[9:]
    z0 = c.wallace_mul(a0, b0)  # 18 bits
    z2 = c.wallace_mul(a1, b1)  # 16 bits
    sa, ca = c.ripple_add(a0, a1 + [c.alloc(1)])
    sb, cb = c.ripple_add(b0, b1 + [c.alloc(1)])
    z1_raw = c.wallace_mul(sa + [ca], sb + [cb])  # 20 bits
    z02, _ = c.ripple_add(z0 + c.alloc(2), z2 + c.alloc(4))
    nz02 = c.alloc(20)
    for i in range(20):
        c.cx(z02[i], nz02[i])
        c.x(nz02[i])
    one = c.alloc(1)
    c.x(one)
    mid, _ = c.ripple_add(z1_raw, nz02, one)  # 20 bits
    base34 = z0 + z2
    mid34 = c.alloc(9) + mid + c.alloc(5)
    prod, _ = c.ripple_add(base34, mid34)  # 34 bits
    # Fermat reduction: prod = p0 (16b) + 2^16*p1 (16b) + 2^32*p2 (2b, in {0,1})
    p0, p1, p2 = prod[:16], prod[16:32], prod[32:34]
    t1, _ = c.ripple_add(p0 + [c.alloc(1)], p2 + c.alloc(15))
    t2, t2c = c.add_const(t1, P)
    np1 = c.alloc(18)
    for i in range(16):
        c.cx(p1[i], np1[i])
        c.x(np1[i])
    c.x(np1[16])
    c.x(np1[17])
    val, _ = c.ripple_add(t2 + [t2c], np1, one)
    diff, borrow = c.sub_const(val, P)
    out = c.mux_vec(borrow, diff[:17], val[:17])
    return c, out


def build_mul_mod_193():
    Q = 193
    c = GateCircuit(16)
    a, b = list(range(0, 8)), list(range(8, 16))
    prod = c.wallace_mul(a, b)
    rem = prod
    for k in range(7, -1, -1):
        hi = rem[k:]
        diff, borrow = c.sub_const(hi, Q)
        rem = rem[:k] + c.mux_vec(borrow, diff, hi)
    return c, rem[:8]


def build_signed17_mod_q(q: int, w_out: int):
    P = 65537
    K_off = ((32768 + q - 1) // q) * q
    need(K_off >= 32768 and K_off + 32768 < (1 << 17), "offset range")
    c = GateCircuit(17)
    x = list(range(17))
    _, borrow = c.sub_const(x, 32769)
    y_pos, _ = c.add_const(x, K_off)
    y_neg, _ = c.add_const(x, (K_off - P) & ((1 << 17) - 1))
    y = c.mux_vec(borrow, y_neg, y_pos)
    rem = y
    k_max = len(rem) - q.bit_length()
    for k in range(k_max, -1, -1):
        hi = rem[k:]
        diff, br = c.sub_const(hi, q)
        rem = rem[:k] + c.mux_vec(br, diff, hi)
    return c, rem[:w_out]


def build_word16_mod_q(q: int, w_out: int):
    """Exact offset word pre-stage: test x < lim = (65536//q)*q AND reduce 16-bit x mod q."""
    lim = (65536 // q) * q
    c = GateCircuit(16)
    x = list(range(16))
    _, valid = c.sub_const(x, lim)  # borrow==1 iff x < lim
    rem = x
    k_max = len(rem) - q.bit_length()
    for k in range(k_max, -1, -1):
        hi = rem[k:]
        diff, br = c.sub_const(hi, q)
        rem = rem[:k] + c.mux_vec(br, diff, hi)
    return c, valid, rem[:w_out]


def build_quant_width3(w_in: int, w_out: int):
    """Exact width-3 cell mapper: floor(x / 3) for x in [0, 128] via restoring div-by-3."""
    c = GateCircuit(w_in)
    rem = list(range(w_in))
    q_bits = []
    # 6 quotient bits (max quotient 42 < 64)
    for k in range(5, -1, -1):
        hi = rem[k:]
        diff, br = c.sub_const(hi, 3)
        rem = rem[:k] + c.mux_vec(br, diff, hi)
        qb = c.alloc(1)
        c.cx(br, qb)
        c.x(qb)
        q_bits.append(qb)
    q_bits.reverse()
    return c, q_bits[:w_out]


def build_quant_width4_193():
    """Exact width-4 cell mapper for q=193 (discard residue 4):
    x in {0..3} -> 0; x==4 -> flag; x in {5..192} -> 1 + floor((x-5)/4).
    Notice: for x >= 5, (x - 1) >> 2 == 1 + floor((x - 5) / 4)!
    Check: x=5 -> 4>>2=1, x=8 -> 7>>2=1, x=9 -> 8>>2=2, x=192 -> 191>>2=47!
    And for x in {0..3}: x < 4 => output 0!
    """
    c = GateCircuit(8)
    x = list(range(8))
    # is_lt4: borrow of x - 4
    _, lt4 = c.sub_const(x, 4)
    # is_eq4: (x - 4 == 0) via borrow of x-4 == 0 AND borrow of x-5 == 1
    _, lt5 = c.sub_const(x, 5)
    nlt4 = c.alloc(1)
    c.cx(lt4, nlt4)
    c.x(nlt4)
    is_bad = c.alloc(1)
    c.ccx(nlt4, lt5, is_bad)
    xm1, _ = c.sub_const(x, 1)
    q_hi = xm1[2:8]  # 6 bits
    out = c.mux_vec(lt4, q_hi, c.alloc(6))
    return c, is_bad, out


def build_compaction_mux(bit_width: int = 19):
    """Fixed-wire 19-bit compaction slot MUX including sel_a/sel_b control logic.
    Inputs: pa[0..18] (bit 0 = u0), pb[19..37] (bit 19 = u1), d0_s (wire 38), d1_s (wire 39).
    Computes sel_a = u0 & (~d0_s), sel_b = u1 & d1_s, then out[i] = (sel_a & pa[i]) ^ (sel_b & pb[i]).
    """
    c = GateCircuit(2 * bit_width + 2)
    pa = list(range(0, bit_width))
    pb = list(range(bit_width, 2 * bit_width))
    u0, u1 = pa[0], pb[0]
    d0_s, d1_s = 2 * bit_width, 2 * bit_width + 1
    sel_a = c.alloc(1)
    sel_b = c.alloc(1)
    c.x(d0_s)
    c.ccx(u0, d0_s, sel_a)
    c.x(d0_s)
    c.ccx(u1, d1_s, sel_b)
    out = c.alloc(bit_width)
    for i in range(bit_width):
        c.ccx(sel_a, pa[i], out[i])
        c.ccx(sel_b, pb[i], out[i])
    return c, out


def build_compaction_prestage():
    """Executed 10-bit compaction pre-stage per word i in 0..1023:
    Inputs: pref[0..9] (10-bit running valid count <= i <= 1023), v (wire 10), idx[11..20] (10-bit index i).
    Outputs: next_pref[10] = pref + v, u = v & (~pref[9]) (active iff v==1 and pref < 512), d[10] = idx - pref.
    """
    c = GateCircuit(21)
    pref = list(range(0, 10))
    v = 10
    idx = list(range(11, 21))
    # next_pref = pref + v (10-bit increment controlled by v via ripple add with cin=v and zero B)
    zero10 = c.alloc(10)
    next_pref, _ = c.ripple_add(pref, zero10, cin=v)
    # u = v & (~pref[9])
    u = c.alloc(1)
    c.x(pref[9])
    c.ccx(v, pref[9], u)
    c.x(pref[9])
    # d = idx - pref (10-bit two's-complement subtraction; since pref <= idx, borrow is 0)
    npref = c.alloc(10)
    for i in range(10):
        c.cx(pref[i], npref[i])
        c.x(npref[i])
    one = c.alloc(1)
    c.x(one)
    d, _ = c.ripple_add(idx, npref, cin=one)
    return c, next_pref, u, d


KECCAK_RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]


def _keccak_rho_table():
    rho = [[0] * 5 for _ in range(5)]
    x, y = 1, 0
    for t in range(24):
        rho[x][y] = ((t + 1) * (t + 2) // 2) % 64
        x, y = y, (2 * x + 3 * y) % 5
    return rho


def build_keccak_f1600():
    """Full 24-round FIPS 202 Keccak-f[1600] reversible netlist in {NOT, CNOT, Toffoli}.
    Implements exact theta, zero-gate wire-relabeling rho + pi, out-of-place chi, and exact 24 RC iota.
    """
    rho = _keccak_rho_table()
    c = GateCircuit(1600)
    state = list(range(1600))
    for ir in range(24):
        # theta
        C = [c.alloc(64) for _ in range(5)]
        for x in range(5):
            for y in range(5):
                lane = state[64 * (x + 5 * y) : 64 * (x + 5 * y + 1)]
                for z in range(64):
                    c.cx(lane[z], C[x][z])
        D = [c.alloc(64) for _ in range(5)]
        for x in range(5):
            for z in range(64):
                c.cx(C[(x - 1) % 5][z], D[x][z])
                c.cx(C[(x + 1) % 5][(z - 1) % 64], D[x][z])
        for x in range(5):
            for y in range(5):
                lane = state[64 * (x + 5 * y) : 64 * (x + 5 * y + 1)]
                for z in range(64):
                    c.cx(D[x][z], lane[z])
        # rho + pi (pure zero-gate wire index permutation)
        B = [None] * 1600
        for x in range(5):
            for y in range(5):
                nx, ny = y, (2 * x + 3 * y) % 5
                r = rho[x][y]
                src = state[64 * (x + 5 * y) : 64 * (x + 5 * y + 1)]
                dst_base = 64 * (nx + 5 * ny)
                for z in range(64):
                    B[dst_base + z] = src[(z - r) % 64]
        # chi (out-of-place)
        chi_out = c.alloc(1600)
        for y in range(5):
            for x in range(5):
                a0 = B[64 * (x + 5 * y) : 64 * (x + 5 * y + 1)]
                a1 = B[64 * (((x + 1) % 5) + 5 * y) : 64 * (((x + 1) % 5) + 5 * y + 1)]
                a2 = B[64 * (((x + 2) % 5) + 5 * y) : 64 * (((x + 2) % 5) + 5 * y + 1)]
                o0 = chi_out[64 * (x + 5 * y) : 64 * (x + 5 * y + 1)]
                for z in range(64):
                    c.cx(a0[z], o0[z])
                    c.x(a1[z])
                    c.ccx(a1[z], a2[z], o0[z])
                    c.x(a1[z])
        # iota (exact FIPS 202 round constant RC[ir])
        rc = KECCAK_RC[ir]
        for z in range(64):
            if (rc >> z) & 1:
                c.x(chi_out[z])
        state = chi_out
    return c, state


def verify_keccak_shake256(kec_c, kec_out):
    """Verify full 24-round GateCircuit Keccak-f[1600] via SHAKE256 sponge against hashlib.shake_256."""
    def shake256_via_circuit(msg: bytes, out_len: int) -> bytes:
        rate = 136
        # FIPS 202 SHAKE256 domain separation 0x1F + pad10*1
        padded = bytearray(msg)
        padded.append(0x1F)
        while len(padded) % rate != 0:
            padded.append(0x00)
        padded[-1] ^= 0x80
        state_bits = [0] * 1600
        for off in range(0, len(padded), rate):
            block = padded[off : off + rate]
            for bi, bval in enumerate(block):
                for bit in range(8):
                    state_bits[8 * bi + bit] ^= (bval >> bit) & 1
            res = kec_c.run(state_bits)
            state_bits = [res[w] for w in kec_out]
        out = bytearray()
        while len(out) < out_len:
            for bi in range(rate):
                val = 0
                for bit in range(8):
                    val |= state_bits[8 * bi + bit] << bit
                out.append(val)
                if len(out) == out_len:
                    break
            if len(out) < out_len:
                res = kec_c.run(state_bits)
                state_bits = [res[w] for w in kec_out]
        return bytes(out)

    test_cases = [
        (b"", 32),
        (b"NGCC824/w3-43/r23\x10", 64),
        (bytes(range(135)), 32),
        (bytes(range(136)), 32),
        (bytes(range(137)), 200),
        (b"KEM824-KEM875-KEM797-FIPS202-CHECK" * 10, 272),
    ]
    for msg, olen in test_cases:
        got = shake256_via_circuit(msg, olen)
        exp = hashlib.shake_256(msg).digest(olen)
        need(got == exp, f"SHAKE256 GateCircuit mismatch len={len(msg)} out={olen}")
    return len(test_cases)


# ---------------------------------------------------------------------------
# 2. Functional Bit-Exact Subcircuit Verifications
# ---------------------------------------------------------------------------

def verify_ntt_65537_for_q(q: int):
    P = 65537
    # Because 2^{16} == -1 (mod 65537), 2 has multiplicative order 32 in F_{65537}^*.
    # Find primitive 1024-th root psi so w = psi^2 satisfies w^{16} == 2 (mod 65537)!
    # Then ALL twiddles in stages 0..4 (lengths 2,4,8,16,32) are +-2^k mod 65537 (pure wire-shift)!
    g0 = pow(3, 64, P)
    psi = None
    for e in range(1, 1024, 2):
        cand = pow(g0, e, P)
        if pow(cand, 32, P) == 2:
            psi = cand
            break
    need(psi is not None and pow(psi, 512, P) == P - 1, "NTT-65537 pow2-root check")
    w = (psi * psi) % P
    need(pow(w, 16, P) == 2, "w^16 == 2 mod 65537")
    psi_inv = pow(psi, P - 2, P)
    w_inv = pow(w, P - 2, P)
    n_inv = pow(512, P - 2, P)
    pow2_pos = {1 << k: k for k in range(1, 16)}
    pow2_neg = {P - (1 << k): k for k in range(1, 16)}

    def ntt512_count(a, root):
        n = 512
        v = list(a)
        j = 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            if i < j:
                v[i], v[j] = v[j], v[i]
        gen_muls = 0
        sh_muls = 0
        neg_sh = 0
        length = 2
        while length <= n:
            wlen = pow(root, n // length, P)
            half = length // 2
            for i in range(0, n, length):
                wn = 1
                for k in range(half):
                    u = v[i + k]
                    if wn == 1:
                        t = v[i + k + half]
                    elif wn == P - 1:
                        t = (P - v[i + k + half]) % P
                        neg_sh += 1
                    elif wn in pow2_pos:
                        t = (v[i + k + half] * wn) % P
                        sh_muls += 1
                    elif wn in pow2_neg:
                        t = (v[i + k + half] * wn) % P
                        sh_muls += 1
                        neg_sh += 1
                    else:
                        t = (v[i + k + half] * wn) % P
                        gen_muls += 1
                    v[i + k] = (u + t) % P
                    v[i + k + half] = (u - t) % P
                    wn = (wn * wlen) % P
            length <<= 1
        return v, gen_muls, sh_muls, neg_sh

    rng = random.Random(1000 + q)
    for _ in range(16):
        h = [rng.randrange(q) for _ in range(512)]
        s = [rng.randrange(2) for _ in range(512)]
        ref = [0] * 512
        for i in range(512):
            for j in range(512):
                if i + j < 512:
                    ref[i + j] += h[i] * s[j]
                else:
                    ref[i + j - 512] -= h[i] * s[j]
        ref = [x % q for x in ref]
        h_cent = [x if x <= (q - 1) // 2 else x - q for x in h]
        h_tw = [(h_cent[i] * pow(psi, i, P)) % P for i in range(512)]
        s_tw = [(s[i] * pow(psi, i, P)) % P for i in range(512)]
        H, _, _, _ = ntt512_count(h_tw, w)
        S, fwd_gen, fwd_sh, fwd_neg = ntt512_count(s_tw, w)
        C = [(H[i] * S[i]) % P for i in range(512)]
        c_raw, inv_gen, inv_sh, inv_neg = ntt512_count(C, w_inv)
        res = []
        for i in range(512):
            val = (c_raw[i] * n_inv * pow(psi_inv, i, P)) % P
            signed = val if val <= 32768 else val - P
            need(abs(signed) <= 512 * ((q - 1) // 2) <= 32768, "no wrap mod 65537")
            res.append(signed % q)
        need(res == ref, f"NTT-65537 mismatch q={q}")
    return fwd_gen + inv_gen, fwd_sh + inv_sh, fwd_neg + inv_neg


def verify_ntt_193_native():
    Q = 193
    zeta = pow(5, 3, Q)
    need(pow(zeta, 32, Q) == Q - 1, "zeta order")
    omega = (zeta * zeta) % Q
    omega_inv = pow(omega, Q - 2, Q)
    inv32 = pow(32, Q - 2, Q)

    def ntt32(a, root):
        n = 32
        v = list(a)
        j = 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j ^= bit
            if i < j:
                v[i], v[j] = v[j], v[i]
        gen_muls = 0
        length = 2
        while length <= n:
            wlen = pow(root, n // length, Q)
            half = length // 2
            for i in range(0, n, length):
                wn = 1
                for k in range(half):
                    u = v[i + k]
                    if wn == 1:
                        t = v[i + k + half]
                    else:
                        t = (v[i + k + half] * wn) % Q
                        gen_muls += 1
                    v[i + k] = (u + t) % Q
                    v[i + k + half] = (u - t) % Q
                    wn = (wn * wlen) % Q
            length <<= 1
        return v, gen_muls

    def deg16_negmul(a, b, alpha):
        counts = [0, 0, 0]  # [muls, adds, subs]

        def kara(x, y):
            m = len(x)
            if m == 1:
                counts[0] += 1
                return [(x[0] * y[0]) % Q]
            h = m // 2
            z0 = kara(x[:h], y[:h])
            z2 = kara(x[h:], y[h:])
            sx = [(x[i] + x[i + h]) % Q for i in range(h)]
            sy = [(y[i] + y[i + h]) % Q for i in range(h)]
            counts[1] += 2 * h
            z1 = kara(sx, sy)
            mid = [(z1[i] - z0[i] - z2[i]) % Q for i in range(len(z1))]
            counts[2] += 2 * len(z1)
            res = [0] * (2 * m - 1)
            for i in range(len(z0)):
                res[i] = z0[i]
            for i in range(len(z2)):
                res[i + 2 * h] = z2[i]
            for i in range(len(mid)):
                if res[i + h] != 0 or (h <= i + h < len(z0)) or (i + h >= 2 * h):
                    counts[1] += 1
                res[i + h] = (res[i + h] + mid[i]) % Q
            return res

        p = kara(a, b)
        out = [p[i] for i in range(16)]
        for i in range(16, len(p)):
            counts[0] += 1
            counts[1] += 1
            out[i - 16] = (out[i - 16] + alpha * p[i]) % Q
        return out, counts[0], counts[1], counts[2]

    rng = random.Random(19300)
    for _ in range(16):
        h = [rng.randrange(Q) for _ in range(512)]
        s = [rng.randrange(2) for _ in range(512)]
        ref = [0] * 512
        for i in range(512):
            for j in range(512):
                if i + j < 512:
                    ref[i + j] += h[i] * s[j]
                else:
                    ref[i + j - 512] -= h[i] * s[j]
        ref = [x % Q for x in ref]
        H_lanes, S_lanes = [], []
        ntt_gen = 0
        for r in range(16):
            hl = [(h[r + 16 * k] * pow(zeta, k, Q)) % Q for k in range(32)]
            sl = [(s[r + 16 * k] * pow(zeta, k, Q)) % Q for k in range(32)]
            H_lanes.append(ntt32(hl, omega)[0])
            sv, gm = ntt32(sl, omega)
            S_lanes.append(sv)
            ntt_gen += gm
        C_lanes = [[0] * 32 for _ in range(16)]
        deg16_m, deg16_a, deg16_s = 0, 0, 0
        for j in range(32):
            alpha = (zeta * pow(omega, j, Q)) % Q
            cj, dm, da, ds = deg16_negmul(
                [H_lanes[r][j] for r in range(16)], [S_lanes[r][j] for r in range(16)], alpha
            )
            deg16_m += dm
            deg16_a += da
            deg16_s += ds
            for r in range(16):
                C_lanes[r][j] = cj[r]
        res = [0] * 512
        for r in range(16):
            inv_l, gm = ntt32(C_lanes[r], omega_inv)
            ntt_gen += gm
            for k in range(32):
                res[r + 16 * k] = (inv_l[k] * inv32 * pow(zeta, Q - 1 - k, Q)) % Q
        need(res == ref, "Native 16x32 NTT mod 193 mismatch")
    return ntt_gen, deg16_m, deg16_a, deg16_s


def verify_compaction_and_baseA(q: int, A: int):
    rng = random.Random(q * 100 + A)
    lim = (65536 // q) * q
    for _ in range(64):
        words = [rng.randrange(65536) for _ in range(1024)]
        ref = [w % q for w in words if w < lim][:512]
        ref += [0] * (512 - len(ref))
        slots = []
        pref = 0
        for i, w in enumerate(words):
            v = 1 if w < lim else 0
            u = 1 if (v == 1 and pref < 512) else 0
            d = i - pref
            slots.append((u, w % q, d))
            pref += v
        for s in range(10):
            step = 1 << s
            nxt = [(0, 0, 0)] * 1024
            for x in range(1024):
                u0, r0, d0 = slots[x]
                take0 = (u0 == 1) and (((d0 >> s) & 1) == 0)
                if x + step < 1024:
                    u1, r1, d1 = slots[x + step]
                    take1 = (u1 == 1) and (((d1 >> s) & 1) == 1)
                else:
                    take1 = False
                    r1 = d1 = 0
                need(not (take0 and take1), "compaction collision")
                if take0:
                    nxt[x] = (1, r0, d0)
                elif take1:
                    nxt[x] = (1, r1, d1)
            slots = nxt
        need([slots[i][1] if slots[i][0] else 0 for i in range(512)] == ref, "compaction mismatch")

    def pack_tree(digits):
        m = len(digits)
        if m == 1:
            return digits[0]
        h = m // 2
        return pack_tree(digits[:h]) + pack_tree(digits[h:]) * (A ** h)

    for _ in range(64):
        digs = [rng.randrange(A) for _ in range(512)]
        ref = 0
        for d in reversed(digs):
            ref = ref * A + d
        need(pack_tree(digs) == ref, "Base-A packer mismatch")


def karatsuba_elem_cost(bits: int, thresh: int = 32):
    """Exact {NOT, CNOT, Toffoli} cost matching R22 Codex-audited formula."""
    if bits <= thresh:
        return 9 * bits * bits, 6 * bits * bits
    m = bits // 2
    hi = bits - m
    g0, a0 = karatsuba_elem_cost(m, thresh)
    g2, a2 = karatsuba_elem_cost(hi, thresh)
    g1, a1 = karatsuba_elem_cost(hi + 1, thresh)
    g_add = 2 * 8 * (hi + 1) + 2 * (10 * (2 * hi + 2) + 1) + 8 * (2 * bits)
    a_add = 2 * 5 * (hi + 1) + 2 * (5 * (2 * hi + 2) + 1) + 5 * (2 * bits)
    return g0 + g1 + g2 + g_add, a0 + a1 + a2 + a_add


def baseA_packer_cost(A: int):
    pack_g, pack_a = 0, 0
    for level in range(9):
        pairs = 256 >> level
        span = 1 << level
        bits = (A ** span).bit_length()
        mg, ma = karatsuba_elem_cost(bits, thresh=32)
        out_bits = (A ** (2 * span)).bit_length()
        pack_g += pairs * (mg + 8 * out_bits + bits)
        pack_a += pairs * (ma + 5 * out_bits + bits)
    pack_g += 2 ** 15
    pack_a += 2 ** 15
    return pack_g, pack_a


def shake256_perms(in_bytes: int, out_bytes: int, key_bytes: int = 32, prefix_bytes: int = 20, rate: int = 136) -> int:
    absorb = (key_bytes + prefix_bytes + in_bytes + 1 + rate - 1) // rate
    extra_squeeze = max(0, (out_bytes + rate - 1) // rate - 1)
    return absorb + extra_squeeze


def _mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def _mat_vec(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def _mat_adj_vec(M, v):
    cols = len(M[0])
    return [sum(M[i][j].conjugate() * v[i] for i in range(len(M))) for j in range(cols)]


def _spectral_norm(M, seed=123, iters=70):
    rng = random.Random(seed)
    v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(len(M[0]))]
    for _ in range(iters):
        w = _mat_vec(M, v)
        nrm = math.sqrt(sum(abs(x) ** 2 for x in w))
        if nrm == 0.0:
            return 0.0
        v = _mat_adj_vec(M, [x / nrm for x in w])
        nrm2 = math.sqrt(sum(abs(x) ** 2 for x in v))
        if nrm2 == 0.0:
            return 0.0
        v = [x / nrm2 for x in v]
    w = _mat_vec(M, v)
    return math.sqrt(sum(abs(x) ** 2 for x in w))


def _rand_unitary(d, rng):
    cols = []
    for _ in range(d):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)]
        for u in cols:
            dot = sum(uc.conjugate() * vc for uc, vc in zip(u, v))
            v = [vc - dot * uc for vc, uc in zip(v, u)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        cols.append([x / nrm for x in v])
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def check_clean_wow_sandwich():
    """Numerical regression check of the Clean-WOW Sandwich Lemma on entangled toy unitaries."""
    rng = random.Random(2026)
    tested = 0
    worst_p0 = 0.0
    worst_cross = 0.0
    for N_row in (8, 12, 16):
        for bad_sz in (1, 2, 3):
            beta = bad_sz / N_row
            d_aux = 3
            dim_row = N_row + 1
            dim = dim_row * d_aux
            vec = [-1.0 / math.sqrt(N_row)] * N_row + [1.0]
            W = [[(1.0 if i == j else 0.0) - vec[i] * vec[j] for j in range(dim_row)] for i in range(dim_row)]
            W_full = [[W[i // d_aux][j // d_aux] if (i % d_aux) == (j % d_aux) else 0.0 for j in range(dim)] for i in range(dim)]
            P0 = [[1.0 if (i == j and (i // d_aux) >= bad_sz) else 0.0 for j in range(dim)] for i in range(dim)]
            P1 = [[1.0 if (i == j and (i // d_aux) < bad_sz) else 0.0 for j in range(dim)] for i in range(dim)]
            for _ in range(3):
                V1 = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
                V2 = [[1.0 if i == j else 0.0 for j in range(dim)] for i in range(dim)]
                for r in range(N_row):
                    Ua = _rand_unitary(d_aux, rng)
                    Ub = Ua if r >= bad_sz else _rand_unitary(d_aux, rng)
                    for a in range(d_aux):
                        for b in range(d_aux):
                            V1[r * d_aux + a][r * d_aux + b] = Ua[a][b]
                            V2[r * d_aux + a][r * d_aux + b] = Ub[a][b]
                U1 = _mat_mul(_mat_mul(W_full, V1), W_full)
                U2 = _mat_mul(_mat_mul(W_full, V2), W_full)
                diff = [[U1[i][j] - U2[i][j] for j in range(dim)] for i in range(dim)]
                n_p0 = _spectral_norm(_mat_mul(_mat_mul(P0, diff), P0))
                need(n_p0 <= 4.0 * beta + 1e-9, f"P0 diff bound failed: {n_p0} > {4*beta}")
                worst_p0 = max(worst_p0, n_p0 / (4.0 * beta))
                for Uk in (U1, U2):
                    n_out = _spectral_norm(_mat_mul(_mat_mul(P1, Uk), P0))
                    n_in = _spectral_norm(_mat_mul(_mat_mul(P0, Uk), P1))
                    need(n_out <= 2.0 * math.sqrt(2.0 * beta) + 1e-9, f"P1 Uk P0 failed: {n_out}")
                    need(n_in <= 2.0 * math.sqrt(2.0 * beta) + 1e-9, f"P0 Uk P1 failed: {n_in}")
                    worst_cross = max(worst_cross, max(n_out, n_in) / (2.0 * math.sqrt(2.0 * beta)))
                tested += 1
    return tested, worst_p0, worst_cross


def run_all():
    print("Compiling & executing R24 elementary {NOT, CNOT, Toffoli} primitive netlists + Clean-WOW check...")
    wow_n, wow_p0, wow_cross = check_clean_wow_sandwich()
    rng = random.Random(20261221)

    # 1. Execute and verify all primitives
    add65, o_add65 = build_add_mod_p(65537, 17)
    sub65, o_sub65 = build_sub_mod_p(65537, 17)
    # Verify pow2-shift mod 65537 across ALL k in 1..15 and take worst-case gate & ancilla count!
    sh_max_g, sh_max_a = 0, 0
    for k in range(1, 16):
        sh_c, o_sh = build_pow2_shift_mod_65537(k)
        sh_max_g = max(sh_max_g, sh_c.gate_count)
        sh_max_a = max(sh_max_a, sh_c.ancilla_count)
        for a in [0, 1, 32768, 65535, 65536] + [rng.randrange(65537) for _ in range(16)]:
            need(int_of([sh_c.run(bits_of(a, 17))[i] for i in o_sh]) == (a << k) % 65537, f"sh_{k}")
    mul65, o_mul65 = build_mul_mod_65537()
    for a, b in [(0, 0), (65536, 65536), (65536, 1), (32768, 32768), (65535, 65535)] + [
        (rng.randrange(65537), rng.randrange(65537)) for _ in range(128)
    ]:
        need(int_of([add65.run(bits_of(a, 17) + bits_of(b, 17))[i] for i in o_add65]) == (a + b) % 65537, "add65")
        need(int_of([sub65.run(bits_of(a, 17) + bits_of(b, 17))[i] for i in o_sub65]) == (a - b) % 65537, "sub65")
        need(int_of([mul65.run(bits_of(a, 17) + bits_of(b, 17))[i] for i in o_mul65]) == (a * b) % 65537, "mul65")

    red129, o_r129 = build_signed17_mod_q(129, 8)
    red111, o_r111 = build_signed17_mod_q(111, 7)
    for x in [0, 1, 128, 129, 32768, 32769, 65535, 65536] + [rng.randrange(65537) for _ in range(128)]:
        sg = x if x <= 32768 else x - 65537
        need(int_of([red129.run(bits_of(x, 17))[i] for i in o_r129]) == sg % 129, "red129")
        need(int_of([red111.run(bits_of(x, 17))[i] for i in o_r111]) == sg % 111, "red111")

    add193, o_a193 = build_add_mod_p(193, 8)
    sub193, o_s193 = build_sub_mod_p(193, 8)
    mul193, o_m193 = build_mul_mod_193()
    for a, b in [(0, 0), (192, 192), (192, 1), (1, 192)] + [(rng.randrange(193), rng.randrange(193)) for _ in range(128)]:
        need(int_of([add193.run(bits_of(a, 8) + bits_of(b, 8))[i] for i in o_a193]) == (a + b) % 193, "add193")
        need(int_of([sub193.run(bits_of(a, 8) + bits_of(b, 8))[i] for i in o_s193]) == (a - b) % 193, "sub193")
        need(int_of([mul193.run(bits_of(a, 8) + bits_of(b, 8))[i] for i in o_m193]) == (a * b) % 193, "mul193")

    add129, o_a129 = build_add_mod_p(129, 8)
    for a, b in [(0, 0), (128, 128), (128, 1), (64, 65)] + [(rng.randrange(129), rng.randrange(129)) for _ in range(128)]:
        need(int_of([add129.run(bits_of(a, 8) + bits_of(b, 8))[i] for i in o_a129]) == (a + b) % 129, "add129")

    add111, o_a111 = build_add_mod_p(111, 7)
    for a, b in [(0, 0), (110, 110), (110, 1), (55, 56)] + [(rng.randrange(111), rng.randrange(111)) for _ in range(128)]:
        need(int_of([add111.run(bits_of(a, 7) + bits_of(b, 7))[i] for i in o_a111]) == (a + b) % 111, "add111")

    # Word-16 mod-q pre-stage circuits
    w129, w129_v, w129_r = build_word16_mod_q(129, 8)
    w193, w193_v, w193_r = build_word16_mod_q(193, 8)
    w111, w111_v, w111_r = build_word16_mod_q(111, 7)
    for w_c, wv, wr, q in [(w129, w129_v, w129_r, 129), (w193, w193_v, w193_r, 193), (w111, w111_v, w111_r, 111)]:
        lim = (65536 // q) * q
        for x in [0, 1, lim - 1, lim, 65535] + [rng.randrange(65536) for _ in range(64)]:
            st = w_c.run(bits_of(x, 16))
            need(st[wv] == (1 if x < lim else 0) and int_of([st[i] for i in wr]) == x % q, f"word16 mod {q}")

    # Cell quantizers (exhaustive over all x in [0, q-1]!)
    q3_129, o_q3_129 = build_quant_width3(8, 6)
    for x in range(129):
        need(int_of([q3_129.run(bits_of(x, 8))[i] for i in o_q3_129]) == x // 3, "q3_129")
    q3_111, o_q3_111 = build_quant_width3(7, 6)
    for x in range(111):
        need(int_of([q3_111.run(bits_of(x, 7))[i] for i in o_q3_111]) == x // 3, "q3_111")
    q4_193, q4_bad, o_q4_193 = build_quant_width4_193()
    for x in range(193):
        st = q4_193.run(bits_of(x, 8))
        if x == 4:
            need(st[q4_bad] == 1, "q4_193 discard 4")
        else:
            exp = 0 if x < 4 else 1 + (x - 5) // 4
            need(st[q4_bad] == 0 and int_of([st[i] for i in o_q4_193]) == exp, f"q4_193 x={x}")

    # Compaction pre-stage (10-bit prefix inc + active mask + shift sub), 19-bit MUX, and FULL 24-round FIPS-202 Keccak-f[1600]
    pre10, o_pre_next, o_pre_u, o_pre_d = build_compaction_prestage()
    for pref, v, idx in [(0, 0, 0), (0, 1, 0), (511, 1, 511), (512, 1, 512), (511, 1, 1023), (1022, 1, 1023)] + [
        (p0 := rng.randrange(1024), rng.randrange(2), rng.randrange(p0, 1024)) for _ in range(128)
    ]:
        st = pre10.run(bits_of(pref, 10) + [v] + bits_of(idx, 10))
        need(int_of([st[i] for i in o_pre_next]) == (pref + v) % 1024, "pre10 next_pref")
        need(st[o_pre_u] == (1 if (v == 1 and pref < 512) else 0), "pre10 u")
        need(int_of([st[i] for i in o_pre_d]) == (idx - pref) % 1024, "pre10 d")

    mux19, o_mux19 = build_compaction_mux(19)
    for _ in range(128):
        pa, pb = rng.randrange(1 << 19), rng.randrange(1 << 19)
        d0_s, d1_s = rng.randrange(2), rng.randrange(2)
        sa = (pa & 1) & (1 - d0_s)
        sb = (pb & 1) & d1_s
        if sa and sb:
            pb &= ~1  # enforce non-colliding invariant
            sb = 0
        st = mux19.run(bits_of(pa, 19) + bits_of(pb, 19) + [d0_s, d1_s])
        need(int_of([st[i] for i in o_mux19]) == (pa if sa else (pb if sb else 0)), "mux19")

    kec_full, o_kec_full = build_keccak_f1600()
    n_shake_tests = verify_keccak_shake256(kec_full, o_kec_full)

    # 2. Functional bit-exact subcircuits
    ntt65_gen, ntt65_sh, ntt65_neg = verify_ntt_65537_for_q(129)
    ntt65_gen2, ntt65_sh2, ntt65_neg2 = verify_ntt_65537_for_q(111)
    need((ntt65_gen, ntt65_sh, ntt65_neg) == (ntt65_gen2, ntt65_sh2, ntt65_neg2), "ntt65 counts match")
    ntt193_gen, deg16_m, deg16_a, deg16_s = verify_ntt_193_native()
    verify_compaction_and_baseA(129, 43)
    verify_compaction_and_baseA(193, 48)
    verify_compaction_and_baseA(111, 37)

    # Exact measured FIPS-202 24-round Keccak-f[1600] permutation cost (including 3,200 rate-absorb/pad XORs)
    keccak_perm_fwd_g = kec_full.gate_count + 3200
    keccak_perm_anc = kec_full.ancilla_count + 1600
    keccak_perm_rev = 2 * keccak_perm_fwd_g + 1600

    # Constants for exact stateless simulation bounds
    M = 1 << 512
    C0 = 1 << 128
    Q = 1 << 80
    outer = 1 << 65
    _, ln2_hi = fp.exact_ln2_bounds()

    lines = [
        "R24 Self-Contained Zero-QRAM Stateless IND-CCA2 Reduction + Executed Netlist Report",
        "=" * 84,
        f"Clean-WOW Sandwich Lemma regression ({wow_n} entangled unitaries): PASS "
        f"(max P0 ratio={wow_p0:.4f} <= 1, max cross ratio={wow_cross:.4f} <= 1)",
        "Executed {NOT, CNOT, Toffoli} Primitive Netlists (100% PASS):",
        f"  mod-65537 (17-bit Fermat): add={add65.gate_count}g/{add65.ancilla_count}a, "
        f"sub={sub65.gate_count}g/{sub65.ancilla_count}a, pow2-shift(max k=1..15)={sh_max_g}g/{sh_max_a}a, "
        f"Karatsuba-mul={mul65.gate_count}g/{mul65.ancilla_count}a",
        f"  signed17->mod129: {red129.gate_count}g/{red129.ancilla_count}a | signed17->mod111: {red111.gate_count}g/{red111.ancilla_count}a",
        f"  mod-193 (8-bit native):    add={add193.gate_count}g/{add193.ancilla_count}a, "
        f"sub={sub193.gate_count}g/{sub193.ancilla_count}a, mul={mul193.gate_count}g/{mul193.ancilla_count}a",
        f"  mod-129 / mod-111 add:     add129={add129.gate_count}g/{add129.ancilla_count}a, "
        f"add111={add111.gate_count}g/{add111.ancilla_count}a",
        f"  word16->mod q pre-stage:   q129={w129.gate_count}g, q193={w193.gate_count}g, q111={w111.gate_count}g",
        f"  10-bit compact pre-stage:  {pre10.gate_count}g/{pre10.ancilla_count}a | 19-bit MUX: {mux19.gate_count}g/{mux19.ancilla_count}a",
        f"  exhaustive cell mappers:   q129(w3)={q3_129.gate_count}g, q111(w3)={q3_111.gate_count}g, q193(w4)={q4_193.gate_count}g",
        f"  FIPS-202 Keccak-f[1600]:   24-rd={kec_full.gate_count:,}g/{kec_full.ancilla_count:,}a | "
        f"1 perm rev={keccak_perm_rev:,}g (SHAKE256 vs hashlib {n_shake_tests}/{n_shake_tests} PASS)",
        f"  Functional bit-exact:      NTT-65537 ({ntt65_gen} gen-muls, {ntt65_sh} pow2-shifts, {ntt65_neg} negs) 16/16 PASS; "
        f"NTT-193 ({ntt193_gen} NTT muls) 16/16 PASS; Compaction & Base-A 64/64 PASS.",
        "",
    ]
    csv_rows = []
    json_out = {}

    for name, p in fp.PROFILES.items():
        q = p["q"]
        A = p["alphabet"]
        rB = p["r_bytes"]
        pkB = p["pk_bytes"]
        ctB = rB + p["body_bytes"]
        B = p["B"]
        L = 1 << B
        N_pref = 1 << (8 * rB)

        # (a) Exact polynomial multiplication forward gates & ancillas
        if q in (129, 111):
            # Forward NTT + pointwise (512) + inverse NTT + inv-twiddle/n_inv (512) + 512 signed17->mod q
            tot_gen_muls = ntt65_gen + 512 + 512
            tot_sh_muls = ntt65_sh
            tot_adds = 4608
            tot_subs = 4608 + ntt65_neg
            red_c = red129 if q == 129 else red111
            poly_g = (
                tot_gen_muls * mul65.gate_count
                + tot_sh_muls * sh_max_g
                + tot_adds * add65.gate_count
                + tot_subs * sub65.gate_count
                + 512 * red_c.gate_count
                + 512 * 17
            )
            poly_a = (
                tot_gen_muls * mul65.ancilla_count
                + tot_sh_muls * sh_max_a
                + tot_adds * add65.ancilla_count
                + tot_subs * sub65.ancilla_count
                + 512 * red_c.ancilla_count
                + 512 * 17  # fresh binary-input pre-twiddle output registers
            )
            # One-time classical setup cost for fixed public-key h' precomputation (1 forward NTT + 512 pre-twiddles)
            ntt_setup_g = (
                (ntt65_gen // 2 + 512) * mul65.gate_count
                + (ntt65_sh // 2) * sh_max_g
                + 2304 * add65.gate_count
                + (2304 + ntt65_neg // 2) * sub65.gate_count
            )
            need(ntt_setup_g < (1 << 24), f"{name}: NTT setup >= 2^24")
            w_c = w129 if q == 129 else w111
            q_c = q3_129 if q == 129 else q3_111
            add_q_c = add129 if q == 129 else add111
            add_q_g = add_q_c.gate_count
            add_q_a = add_q_c.ancilla_count
            poly_desc = f"512-pt Fermat NTT mod 65537 + red-{q}"
        else:
            # KEM875 (q=193): 16x32-pt native NTT mod 193 + 32 dynamically counted deg-16 Karatsuba muls
            tot_muls = ntt193_gen + deg16_m + 512
            tot_adds = 2560 + deg16_a
            tot_subs = 2560 + deg16_s
            poly_g = tot_muls * mul193.gate_count + tot_adds * add193.gate_count + tot_subs * sub193.gate_count + 512 * 8
            poly_a = (
                tot_muls * mul193.ancilla_count
                + tot_adds * add193.ancilla_count
                + tot_subs * sub193.ancilla_count
                + 512 * 8  # fresh binary-input pre-twiddle output registers
            )
            ntt_setup_g = (ntt193_gen // 2 + 512) * mul193.gate_count + 1280 * (add193.gate_count + sub193.gate_count)
            need(ntt_setup_g < (1 << 23), f"{name}: NTT setup >= 2^23")
            w_c = w193
            q_c = q4_193
            add_q_g = add193.gate_count
            add_q_a = add193.ancilla_count
            poly_desc = "16x32-pt native NTT mod 193"

        # (b) 10-stage fixed-wire monotone butterfly compaction (using executed word16 + pre10 + mux19 netlists)
        offset_g = 1024 * (w_c.gate_count + pre10.gate_count) + 10 * 1024 * mux19.gate_count
        offset_a = 1024 * (w_c.ancilla_count + pre10.ancilla_count) + 10 * 1024 * mux19.ancilla_count

        # (c) 9-level Karatsuba Base-A packer
        pack_g, pack_a = baseA_packer_cost(A)

        # (d) Addition a = h'S_w + d_r mod q + cell quantization + body equality compare
        quant_g = 512 * (add_q_g + q_c.gate_count) + p["body_bytes"] * 8 * 4
        quant_a = 512 * (add_q_a + q_c.ancilla_count) + p["body_bytes"] * 8 * 2

        enccheck_fwd_g = poly_g + offset_g + pack_g + quant_g
        enccheck_anc = poly_a + offset_a + pack_a + quant_a
        d512_fwd_g = poly_g + quant_g
        d512_anc = poly_a + quant_a

        enccheck_rev = 2 * enccheck_fwd_g + (1 << 14)
        d512_rev = 2 * d512_fwd_g + (1 << 14)

        # (e) Exact SHAKE256 permutations across ALL 7 hash domains + H_q (keyed qPRF, 32 B key + 20 B prefix)
        p_h01 = shake256_perms(37, 2112)
        p_h10 = shake256_perms(pkB, 32)
        p_h11 = shake256_perms(96, rB)
        p_h12 = shake256_perms(rB, 64)
        p_h13 = shake256_perms(32 + 64 + ctB, 32)
        p_h14 = shake256_perms(32 + 32 + ctB, 32)
        p_h15 = shake256_perms(32 + rB, 2048)
        p_hq = shake256_perms(32 + ctB, 32)
        total_perms = p_h01 + p_h10 + p_h11 + p_h12 + p_h14 + p_h15 + p_hq + 2 * (p_h11 + p_h12 + p_h15) + p_hq + p_h13
        qprf_group_gates = total_perms * keccak_perm_rev

        # Note: for zero-rejection profiles (KEM824 & KEM797), Enc has NO discarded-residue rejection loop,
        # so D_512 is NOT needed for proposal-legality conditioning; we STILL conservatively include 2*d512_rev
        # (matching R22's full-group envelope) AND report both!
        group_qrom = enccheck_rev + 2 * d512_rev + (1 << 20)
        group_qprf = group_qrom + qprf_group_gates

        q4_qrom = 4 * (group_qrom + 1) * Q + outer
        q6_qrom = 6 * (group_qrom + 1) * Q + outer
        q4_qprf = 4 * (group_qprf + 1) * Q + outer
        q6_qprf = 6 * (group_qprf + 1) * Q + outer

        # Verify ALL THREE profiles strictly beat 2^110 gates (ZERO QRAM)!
        need(q4_qrom < (1 << 110) and q6_qrom < (1 << 110), f"{name}: QROM >= 2^110")
        need(q4_qprf < (1 << 110) and q6_qprf < (1 << 110), f"{name}: Std+qPRF >= 2^110 ({math.log2(q6_qprf):.2f})")

        # Straight-line clean simulator qubits (6-exec reset) & 4-exec purified transcript qubits
        h13_sponge_anc = (p_h11 + p_h12 + p_h15) * keccak_perm_anc
        max_sponge_anc = max(p_h01, p_h15) * keccak_perm_anc
        straight_sim_qubits = (1 << 17) + enccheck_anc + h13_sponge_anc + max_sponge_anc
        purified_qubits = ((1 << 14) + 32) * Q + straight_sim_qubits
        need(straight_sim_qubits < (1 << 25), f"{name}: straight qubits >= 2^25")
        need(purified_qubits < (1 << 95), f"{name}: purified qubits >= 2^95")

        # Explicit classical working memory bound (pk + precomputed NTT(h') + ct + 1024-word offset buf + Keccak + Karatsuba scratch)
        classical_bits = (
            8 * (pkB + ctB + 32 + 64)  # pk, ct, bind, m
            + 512 * 32 * 4             # H_ntt, S_ntt, a_vec, d_r
            + 1024 * 16                # offset word tape
            + 1600 * 2                 # Keccak sponge state + rate buffer
            + 8 * p["body_bytes"] * 6  # Base-A packer limbs
        )
        need(classical_bits < (1 << 18), f"{name}: classical working bits >= 2^18")

        # Classical gate-model + PRF budgets
        c_per_h13 = enccheck_fwd_g + total_perms * keccak_perm_fwd_g
        c_128_real = C0 + (C0 // (1 << 19)) * c_per_h13
        c_128_cons = C0 + (C0 // (1 << 17)) * c_per_h13
        c_143_real = (1 << 143) + ((1 << 143) // (1 << 19)) * c_per_h13
        need(c_128_real < (1 << 135) and c_128_cons < (1 << 137) and c_143_real < (1 << 150), f"{name}: classical budget")

        # (f) Exact rational stateless simulation bounds B_C^st and B_Q^st (matching R22 Codex-audited proof!)
        rounding = F(4, fp.S) + F(16 ** 2, 2 * fp.G * fp.G)
        exponent = fp.T * B - p["cap"] - 1024 * fp.T * rounding
        score = F(fp.c10.pow2(fp.c10.ceilq(fp.S * (200 - exponent))), fp.c10.ONE * (1 << 200))
        delta = score + F(1, 1 << 210) + F(4096, 1 << (4 * 72))

        # Offset-tape shortfall tau: >= 513 rejections out of 1024 words with rejection prob (65536 % q)/65536
        # Verified via exact rational union bound 2^1024 * ((65536 % q)/65536)^513 < tau = 2^-3700!
        tau = F(1, 1 << 3700)
        need(F(1 << 1024) * (F(65536 % q, 65536) ** 513) < tau, f"{name}: offset shortfall tau bound")
        if p["discarded_residue"] is None:
            # Zero-rejection profiles: I(m,r) == 1 identically => Z_acc == 1 == p_acc with zero concentration loss
            p_acc = F(1)
            eta = F(0)
            omega = F(0)
            retry_tail = F(0)
        else:
            p_acc = F(q - 1, q) ** 512
            eta = F(1, 1 << 112)
            omega = F(4, 1 << 1024)
            need(N_pref * eta * eta > 2 * (1024 * ln2_hi + 2), f"{name}: Hoeffding exponent")
            need(1 - p_acc + eta < F(931, 1000), "retry base")
            retry_tail = F(931, 1000) ** p["enc_retries"]
            need(retry_tail < F(1, 1 << 211), "retry tail")
        zeta = (eta + omega) / (2 * p_acc) + retry_tail + omega + 3 * N_pref * tau
        early_cl = delta + F(C0 * L, M) / p_acc
        early_q = delta + F(Q * L, M) / p_acc
        # Exact Simultaneous Predicate Agreement (Lemma l:mark): public predicate D_512 vs [m = m*]
        # Under uniform A in R_q^x, bound Pr[exists m: D_512(m) != [m = m*]] (real) and Pr[exists m: D_512(m)=1] (uniform U).
        eps_nu_ub = F(0)
        for pr, _ in p["q_factors"]:
            deg = 1
            cur = pr % 1024
            while cur != 1:
                cur = (cur * pr) % 1024
                deg += 1
            eps_nu_ub += F(512 // deg, pr ** deg)
        need(eps_nu_ub < F(1, 1 << 100), f"{name}: unit density")
        if p["cell_width"] == 3:
            # Composite odd q = 3 * p_big (p_big in {43, 37}): every nonzero v = S - S' in {-1,0,1}^512
            # is nonzero mod p_big, where X^512 + 1 has only two degree-256 irreducibles => dim_Fp((v)) >= 256.
            p_big = max(pr for pr, _ in p["q_factors"])
            eta_mark = F(1 << 512) * (F(3, p_big) ** 256) / (1 - eps_nu_ub)
            eta_empty = F(1 << 512) * (F(3, q) ** 512)
            mark_exp = 471 if q == 129 else 415
            empty_exp = 2266 if q == 129 else 2155
            need(eta_mark < F(1, 1 << mark_exp) and eta_empty < F(1, 1 << empty_exp), f"{name}: predicate agreement")
        else:
            # Prime q = 193: X^512 + 1 splits into 32 degree-16 irreducibles.
            # Hadamard: 193^s <= |det(C_v)| <= 512^256 < 193^304; since 16 | s, s <= 288 => r = 512 - s >= 224.
            need(193 ** 304 > 512 ** 256, "Hadamard dimension bound for q=193")
            eta_mark = F(1 << 512) * (F(4, q) ** 224) / (1 - eps_nu_ub)
            eta_empty = F(1 << 512) * (F(4, q) ** 512)
            need(eta_mark < F(1, 1 << 740) and eta_empty < F(1, 1 << 2351), f"{name}: predicate agreement")

        # Exact MGF-derived omission bound beta = (e - 1)*delta + 357/N_pref (with e - 1 < 1.719)
        beta = F("1.719") * delta + F(357, N_pref)

        # Classical total (2 branches, allowing up to C0 = 2^128 queries including Decaps)
        bc_st = 2 * (
            zeta + F(2 * C0, N_pref) + early_cl + 2 * C0 * beta
            + F(C0 * L, N_pref) + F(2 * C0 * L, N_pref) * F("357.719")
            + eta_mark + eta_empty
        )

        # Quantum total (2 branches, Q = 2^80, Clean-WOW Sandwich Lemma + projected evolution)
        q_tot = 2 * Q
        chi_exist = 4 * up_sqrt(F(2 * L, N_pref))
        b_out = 2 * up_sqrt(F(2 * L, N_pref) * F("366.314"))
        b_in = 2 * up_sqrt(F(2048 * L, N_pref))
        h_c = q_tot * b_out + Q * chi_exist
        direct_coll_cut = Q * (F(4096 * L, N_pref) + F(2, 1 << 400))
        c_coll_res = direct_coll_cut + h_c * h_c + 2 * q_tot * (b_in * h_c + F(1, 1 << 400)) + Q * chi_exist * h_c
        c_coll = Q * chi_exist + c_coll_res
        omit_coeff = 4 * Q + 16 * Q * (2 * Q - 1) + 32 * Q * Q
        need(omit_coeff == 64 * Q * Q - 12 * Q and omit_coeff <= 64 * Q * Q, "exact omission polynomial identity")
        c_omit = omit_coeff * beta
        bq_st = 2 * (zeta + F(4 * Q, 1 << 128) + early_q + c_coll + c_omit + eta_mark + eta_empty)

        need(bc_st < F(1, 1 << 20), f"{name}: B_C^st bound")
        need(bq_st < F(1, 1 << 10), f"{name}: B_Q^st bound")

        lines.append(f"[{name}] {poly_desc} | A={A} | r={rB} B | L=2^{B} | SHAKE perms={total_perms}")
        lines.append(
            f"  Subcircuits (fwd): poly={poly_g:,}g (<2^{ceil_log2_pow10(poly_g)}, pk-setup={ntt_setup_g:,}g), "
            f"compact={offset_g:,}g, Base-{A}={pack_g:,}g (<2^{ceil_log2_pow10(pack_g)}), quant={quant_g:,}g"
        )
        lines.append(
            f"  Clean rev calls:   EncCheck={enccheck_rev:,}g (<2^{ceil_log2_pow10(enccheck_rev)}), "
            f"D512={d512_rev:,}g (<2^{ceil_log2_pow10(d512_rev)}), qPRF_grp={qprf_group_gates:,}g"
        )
        lines.append(
            f"  Quantum fixed-wire (Q=2^80, ZERO QRAM): "
            f"QROM 4x<2^{ceil_log2_pow10(q4_qrom)}, 6x<2^{ceil_log2_pow10(q6_qrom)} | "
            f"Std+qPRF 4x<2^{ceil_log2_pow10(q4_qprf)}, 6x<2^{ceil_log2_pow10(q6_qprf)} (ALL < 2^110 PASS!)"
        )
        lines.append(
            f"  Extra space:       6x straight={straight_sim_qubits:,} (<2^25) | 4x purified<2^95 | classical={classical_bits:,} (<2^18 bits)"
        )
        lines.append(
            f"  Classical gate+PRF: T_A=2^128 -> <2^{ceil_log2_pow10(c_128_real)} (2^19/q) / <2^{ceil_log2_pow10(c_128_cons)} (2^17/q) | "
            f"Cat1 2^143 -> <2^{ceil_log2_pow10(c_143_real)}"
        )
        lines.append(
            f"  Exact sim bounds:  B_C^st <= {fmt_sci_up(bc_st)} | B_Q^st <= {fmt_sci_up(bq_st)} "
            f"(2Q*chi<={fmt_sci_up(2*Q*chi_exist, 3)}, coll_res<={fmt_sci_up(2*c_coll_res, 3)}, omit<={fmt_sci_up(2*c_omit, 3)})"
        )
        lines.append("")

        rec = {
            "profile": name,
            "poly_fwd_g": poly_g,
            "offset_fwd_g": offset_g,
            "pack_fwd_g": pack_g,
            "quant_fwd_g": quant_g,
            "enccheck_rev": enccheck_rev,
            "d512_rev": d512_rev,
            "total_shake_perms": total_perms,
            "q4_qrom_exp": float(ceil_log2_pow10(q4_qrom)),
            "q6_qrom_exp": float(ceil_log2_pow10(q6_qrom)),
            "q4_qprf_exp": float(ceil_log2_pow10(q4_qprf)),
            "q6_qprf_exp": float(ceil_log2_pow10(q6_qprf)),
            "straight_qubits": straight_sim_qubits,
            "c_128_19_exp": float(ceil_log2_pow10(c_128_real)),
            "c_128_17_exp": float(ceil_log2_pow10(c_128_cons)),
            "c_143_19_exp": float(ceil_log2_pow10(c_143_real)),
            "bc_st": float(bc_st),
            "bq_st": float(bq_st),
        }
        csv_rows.append(rec)
        json_out[name] = rec

    text = "\n".join(lines)
    print(text)
    (BASE.parent / "results" / "stateless24.txt").write_text(text)
    (BASE.parent / "results" / "stateless24.json").write_text(json.dumps(json_out, indent=2) + "\n")
    with (BASE.parent / "results" / "stateless24.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(csv_rows[0].keys()))
        w.writeheader()
        w.writerows(csv_rows)


if __name__ == "__main__":
    run_all()
