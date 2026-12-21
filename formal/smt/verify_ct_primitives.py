#!/usr/bin/env python3
"""Z3 SMT Formal Verification of Constant-Time Hot-Path Primitives in src/ct_kem24.hpp.

Combines:
  - Exact QF_BV bit-vector proofs over full 32/64-bit domains for all 13 masking/select/abs
    primitives, branchless modular add/sub, signed-to-mod-P reductions, width-3/width-4 cell
    quantizers, and the 9-stage oblivious barrel-shifter orientation inverse (all 2^20 states).
  - Exact QF_LIA integer + explicit 32/64/128-bit C++ width/overflow-freedom proofs for all
    wide-multiplier Barrett & Montgomery kernels (CtMod, CtModWide, FermatNTT65537::fmul,
    NativeNTT193::m193, MontNTT512::mred, CrtNTT512::crt_reconstruct, CtBaseACodec Barrett
    division), composing soundly with the QF_BV masking proofs of Group 1.

Exit code is 0 iff EVERY SMT proof returns UNSAT (zero counterexamples across the entire domain).
"""
from __future__ import annotations

import builtins
import glob
import pathlib
import sys
import time

try:
    import z3
except ImportError:
    for p in sorted(glob.glob("/opt/homebrew/Cellar/z3/*/lib/python*/site-packages"), reverse=True):
        sys.path.insert(0, p)
    for p in sorted(glob.glob("/usr/local/Cellar/z3/*/lib/python*/site-packages"), reverse=True):
        sys.path.insert(0, p)
    builtins.Z3_LIB_DIRS = ["/opt/homebrew/lib", "/usr/local/lib"]
    import z3

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
RESULTS = ROOT / "results"

U32_MAX = (1 << 32) - 1
U64_MAX = (1 << 64) - 1
I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1
U128_MAX = (1 << 128) - 1


def prove_unsat(name: str, solver: z3.Solver, log_lines: list[str]) -> None:
    t0 = time.perf_counter()
    res = solver.check()
    dt = time.perf_counter() - t0
    if res != z3.unsat:
        model = solver.model() if res == z3.sat else None
        msg = f"[FAIL] {name}: expected UNSAT, got {res} (model={model})"
        print(msg, file=sys.stderr)
        raise SystemExit(1)
    line = f"  [UNSAT / PROVED] {name} ({dt:.3f}s)"
    print(line)
    log_lines.append(line)


def int_div_floor(expr: z3.ArithRef, d: int, tag: str, s: z3.Solver) -> z3.ArithRef:
    """Introduce exact Euclidean floor quotient q = floor(expr / d) for positive constant d."""
    q = z3.Int(f"q_{tag}")
    r = z3.Int(f"r_{tag}")
    s.add(expr == q * d + r, r >= 0, r < d)
    return q


def int_mod_pos(expr: z3.ArithRef, d: int, tag: str, s: z3.Solver) -> tuple[z3.ArithRef, z3.ArithRef]:
    q = z3.Int(f"qm_{tag}")
    r = z3.Int(f"rm_{tag}")
    s.add(expr == q * d + r, r >= 0, r < d)
    return q, r


# ---------------------------------------------------------------------------
# Exact Z3 QF_BV models of src/ct_kem24.hpp Section 1 primitives
# ---------------------------------------------------------------------------
def bv_ct_nz_u64(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.BitVecVal(0, 64) - z3.LShR(x | (z3.BitVecVal(0, 64) - x), 63)


def bv_ct_eq_u64(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return ~bv_ct_nz_u64(a ^ b)


def bv_ct_nz_u32(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.BitVecVal(0, 32) - z3.LShR(x | (z3.BitVecVal(0, 32) - x), 31)


def bv_ct_eq_u32(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return ~bv_ct_nz_u32(a ^ b)


def bv_ct_lt_u32(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    d = z3.ZeroExt(32, a) - z3.ZeroExt(32, b)
    return z3.BitVecVal(0, 32) - z3.Extract(31, 0, z3.LShR(d, 63))


def bv_ct_ge_u32(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return ~bv_ct_lt_u32(a, b)


def bv_ct_lt_i64(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    d = z3.SignExt(64, a) - z3.SignExt(64, b)
    return z3.BitVecVal(0, 64) - z3.Extract(63, 0, z3.LShR(d, 127))


def bv_ct_le_i64(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return ~bv_ct_lt_i64(b, a)


def bv_ct_ge_i64(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return ~bv_ct_lt_i64(a, b)


def bv_ct_eq_i64(a: z3.BitVecRef, b: z3.BitVecRef) -> z3.BitVecRef:
    return bv_ct_eq_u64(a, b)


def bv_ct_select_i64(mask: z3.BitVecRef, when1: z3.BitVecRef, when0: z3.BitVecRef) -> z3.BitVecRef:
    return (when1 & mask) | (when0 & ~mask)


def bv_ct_select_u32(mask: z3.BitVecRef, when1: z3.BitVecRef, when0: z3.BitVecRef) -> z3.BitVecRef:
    return (when1 & mask) | (when0 & ~mask)


def bv_ct_abs_i64(x: z3.BitVecRef) -> z3.BitVecRef:
    s = x >> 63
    return (x ^ s) - s


# ---------------------------------------------------------------------------
# Proof Group 1: All 13 Constant-Time Masking / Comparison / Select / Abs (QF_BV)
# ---------------------------------------------------------------------------
def verify_ct_masks(log: list[str]) -> None:
    log.append("\n[1] Constant-Time Bit-Vector Masking Primitives (QF_BV, 13 primitives, full 32/64-bit domains)")
    print(log[-1])

    a64, b64 = z3.BitVecs("a64 b64", 64)
    a32, b32 = z3.BitVecs("a32 b32", 32)
    ALL1_64 = z3.BitVecVal(U64_MAX, 64)
    ZERO_64 = z3.BitVecVal(0, 64)
    ALL1_32 = z3.BitVecVal(U32_MAX, 32)
    ZERO_32 = z3.BitVecVal(0, 32)

    checks = [
        ("ct_nz_u64 (all 2^64 inputs)", bv_ct_nz_u64(a64) != z3.If(a64 != 0, ALL1_64, ZERO_64), []),
        ("ct_eq_u64 (all 2^128 pairs)", bv_ct_eq_u64(a64, b64) != z3.If(a64 == b64, ALL1_64, ZERO_64), []),
        ("ct_nz_u32 (all 2^32 inputs)", bv_ct_nz_u32(a32) != z3.If(a32 != 0, ALL1_32, ZERO_32), []),
        ("ct_eq_u32 (all 2^64 pairs)", bv_ct_eq_u32(a32, b32) != z3.If(a32 == b32, ALL1_32, ZERO_32), []),
        ("ct_lt_u32 (all 2^64 pairs)", bv_ct_lt_u32(a32, b32) != z3.If(z3.ULT(a32, b32), ALL1_32, ZERO_32), []),
        ("ct_ge_u32 (all 2^64 pairs)", bv_ct_ge_u32(a32, b32) != z3.If(z3.UGE(a32, b32), ALL1_32, ZERO_32), []),
        ("ct_lt_i64 (all 2^128 signed pairs)", bv_ct_lt_i64(a64, b64) != z3.If(a64 < b64, ALL1_64, ZERO_64), []),
        ("ct_le_i64 (all 2^128 signed pairs)", bv_ct_le_i64(a64, b64) != z3.If(a64 <= b64, ALL1_64, ZERO_64), []),
        ("ct_ge_i64 (all 2^128 signed pairs)", bv_ct_ge_i64(a64, b64) != z3.If(a64 >= b64, ALL1_64, ZERO_64), []),
        ("ct_eq_i64 (all 2^128 signed pairs)", bv_ct_eq_i64(a64, b64) != z3.If(a64 == b64, ALL1_64, ZERO_64), []),
        (
            "ct_select_i64 (masks 0 / ~0)",
            z3.Not(z3.And(bv_ct_select_i64(ALL1_64, a64, b64) == a64, bv_ct_select_i64(ZERO_64, a64, b64) == b64)),
            [],
        ),
        (
            "ct_select_u32 (masks 0 / ~0)",
            z3.Not(z3.And(bv_ct_select_u32(ALL1_32, a32, b32) == a32, bv_ct_select_u32(ZERO_32, a32, b32) == b32)),
            [],
        ),
        (
            "ct_abs_i64 (all signed x > -2^63)",
            bv_ct_abs_i64(a64) != z3.If(a64 < 0, -a64, a64),
            [a64 != z3.BitVecVal(I64_MIN, 64)],
        ),
    ]
    for name, bad, pre in checks:
        s = z3.Solver()
        for c in pre:
            s.add(c)
        s.add(bad)
        prove_unsat(name, s, log)


# ---------------------------------------------------------------------------
# Proof Group 2: CtMod::reduce_u32 & CtMod::center_i64 (all 9 moduli, QF_LIA + width checks)
# ---------------------------------------------------------------------------
def verify_ctmod(log: list[str]) -> None:
    log.append("\n[2] CtMod::reduce_u32 (x < 2^23) & CtMod::center_i64 (|x| <= 2^29) across all 9 moduli")
    print(log[-1])

    moduli = [111, 129, 193, 222, 258, 386, 444, 516, 772]
    for m in moduli:
        recip = ((1 << 40) + m - 1) // m
        k_off_mul = (1 << 29) // m + 2
        center_off = k_off_mul * m

        # 2a. reduce_u32
        s = z3.Solver()
        x = z3.Int("x")
        s.add(x >= 0, x < (1 << 23))
        prod = x * recip
        q_est = int_div_floor(prod, 1 << 40, f"red_{m}", s)
        r0 = x - q_est * m
        r1 = z3.If(r0 < 0, r0 + m, r0)
        r2 = z3.If(r1 >= m, r1 - m, r1)
        q_fin = q_est - z3.If(r0 < 0, 1, 0) + z3.If(r1 >= m, 1, 0)
        ok = z3.And(
            prod <= U64_MAX,
            q_est <= U32_MAX,
            r0 >= I64_MIN,
            r0 <= I64_MAX,
            r2 >= 0,
            r2 < m,
            q_fin * m + r2 == x,
        )
        s.add(z3.Not(ok))
        prove_unsat(f"CtMod({m})::reduce_u32 exact & overflow-free for all x in [0, 2^23)", s, log)

        # 2b. center_i64
        s2 = z3.Solver()
        x = z3.Int("x")
        s2.add(x >= -(1 << 29), x <= (1 << 29))
        y = x + center_off
        prod = y * recip
        q_est = int_div_floor(prod, 1 << 40, f"ctr_{m}", s2)
        r0 = y - q_est * m
        r1 = z3.If(r0 < 0, r0 + m, r0)
        r2 = z3.If(r1 >= m, r1 - m, r1)
        half = m // 2
        rc = z3.If(r2 >= half, r2 - m, r2)
        q_wit = q_est - k_off_mul - z3.If(r0 < 0, 1, 0) + z3.If(r1 >= m, 1, 0) + z3.If(r2 >= half, 1, 0)
        ok2 = z3.And(
            y >= 0,
            y <= I64_MAX,
            prod <= U128_MAX,
            q_est <= U64_MAX,
            r0 >= I64_MIN,
            r0 <= I64_MAX,
            rc >= half - m,
            rc < half,
            q_wit * m + rc == x,
        )
        s2.add(z3.Not(ok2))
        prove_unsat(f"CtMod({m})::center_i64 exact & overflow-free for all |x| <= 2^29", s2, log)


# ---------------------------------------------------------------------------
# Proof Group 3: CtModWide::center_i64 (|x| < 2^60) across all 9 profile periods
# ---------------------------------------------------------------------------
def verify_ctmod_wide(log: list[str]) -> None:
    log.append("\n[3] CtModWide::center_i64 (|x| < 2^60) across all 9 profile periods")
    print(log[-1])

    R0 = 1 << 24
    Q0 = 1 << 17
    periods = []
    for name, q in [("KEM824", 129), ("KEM875", 193), ("KEM797", 111)]:
        D = 2 * q
        M = 2 * D
        periods.append((f"{name}:R0*D", R0 * D))
        periods.append((f"{name}:2D*Q0", M * Q0))
        periods.append((f"{name}:R0*2D*Q0", R0 * M * Q0))

    for label, m in periods:
        recip = (1 << 96) // m
        recip_hi = recip >> 32
        recip_lo = recip & 0xFFFFFFFF

        s = z3.Solver()
        x = z3.Int("x")
        s.add(x > -(1 << 60), x < (1 << 60))
        ax = z3.If(x < 0, -x, x)
        prod_hi = ax * recip_hi
        prod_lo = ax * recip_lo
        hi = int_div_floor(prod_hi, 1 << 64, f"whi_{m}", s)
        lo = int_div_floor(prod_lo, 1 << 96, f"wlo_{m}", s)
        q_est = hi + lo
        r0 = ax - q_est * m
        r1 = z3.If(r0 >= m, r0 - m, r0)
        r2 = z3.If(r1 >= m, r1 - m, r1)
        r3 = z3.If(r2 < 0, r2 + m, r2)
        r_neg = z3.If(r3 == 0, 0, m - r3)
        r_pos = z3.If(x < 0, r_neg, r3)
        half = m // 2
        res = z3.If(r_pos >= half, r_pos - m, r_pos)

        q_abs = q_est + z3.If(r0 >= m, 1, 0) + z3.If(r1 >= m, 1, 0) - z3.If(r2 < 0, 1, 0)
        q_signed = z3.If(x < 0, z3.If(r3 == 0, -q_abs, -(q_abs + 1)), q_abs)
        q_wit = q_signed + z3.If(r_pos >= half, 1, 0)
        ok = z3.And(
            prod_hi <= U128_MAX,
            prod_lo <= U128_MAX,
            q_est <= U64_MAX,
            q_est * m <= I64_MAX,
            r0 >= I64_MIN,
            r0 <= I64_MAX,
            r3 >= 0,
            r3 < m,
            q_abs * m + r3 == ax,
            res >= -half,
            res < half,
            q_wit * m + res == x,
        )
        s.add(z3.Not(ok))
        prove_unsat(f"CtModWide({label}, m={m})::center_i64 exact for all |x| < 2^60", s, log)


# ---------------------------------------------------------------------------
# Proof Group 4: FermatNTT65537 & NativeNTT193 Arithmetic
# ---------------------------------------------------------------------------
def verify_ntt_enc(log: list[str]) -> None:
    log.append("\n[4] Constant-Time FermatNTT65537 & NativeNTT193 Arithmetic")
    print(log[-1])

    PMOD = 65537
    # 4a. FermatNTT65537::fmul (QF_LIA + bit-decomposition)
    s = z3.Solver()
    a, b = z3.Ints("a b")
    s.add(a >= 0, a < PMOD, b >= 0, b < PMOD)
    p = z3.Int("p")
    # p = lo + 2^16 * mid + 2^32 * hi with lo,mid in [0, 65535], hi in [0, 1] (since 65536^2 = 2^32)
    lo, mid, hi = z3.Ints("lo mid hi")
    s.add(p >= 0, p <= (PMOD - 1) * (PMOD - 1))
    s.add(lo >= 0, lo < 65536, mid >= 0, mid < 65536, hi >= 0, hi <= 1)
    s.add(p == lo + 65536 * mid + (1 << 32) * hi)
    r0 = lo - mid + hi
    r = z3.If(r0 < 0, r0 + PMOD, r0)
    q_wit = mid + 65535 * hi - z3.If(r0 < 0, 1, 0)
    s.add(z3.Not(z3.And(r >= 0, r < PMOD, q_wit * PMOD + r == p)))
    prove_unsat("FermatNTT65537::fmul exact for all p = a*b with a,b in [0, 65536]", s, log)

    # 4b/4c. FermatNTT65537::fadd & fsub (QF_BV)
    a32, b32 = z3.BitVecs("a32 b32", 32)
    s = z3.Solver()
    s.add(z3.ULT(a32, PMOD), z3.ULT(b32, PMOD))
    sum32 = a32 + b32
    d = sum32 - z3.BitVecVal(PMOD, 32)
    neg = d >> 31
    res = (sum32 & neg) | (d & ~neg)
    s.add(res != z3.If(z3.UGE(sum32, PMOD), sum32 - z3.BitVecVal(PMOD, 32), sum32))
    prove_unsat("FermatNTT65537::fadd (QF_BV) exact for all a,b in [0, 65536]", s, log)

    s = z3.Solver()
    s.add(z3.ULT(a32, PMOD), z3.ULT(b32, PMOD))
    d = a32 - b32
    neg = d >> 31
    res = d + (z3.BitVecVal(PMOD, 32) & neg)
    s.add(res != z3.If(z3.ULT(a32, b32), a32 + z3.BitVecVal(PMOD, 32) - b32, a32 - b32))
    prove_unsat("FermatNTT65537::fsub (QF_BV) exact for all a,b in [0, 65536]", s, log)

    # 4d. Signed-65537 -> [0, q-1] final reduction for q in {129, 111}
    for q in [129, 111]:
        k_mul = PMOD // q + 2
        k_off = k_mul * q
        recip = ((1 << 40) + q - 1) // q
        s = z3.Solver()
        val = z3.Int("val")
        s.add(val >= 0, val < PMOD)
        y = val + k_off - z3.If(val >= 32769, PMOD, 0)
        prod = y * recip
        q_est = int_div_floor(prod, 1 << 40, f"f2q_{q}", s)
        r0 = y - q_est * q
        r1 = z3.If(r0 < 0, r0 + q, r0)
        r2 = z3.If(r1 >= q, r1 - q, r1)
        signed_v = z3.If(val >= 32769, val - PMOD, val)
        q_wit = q_est - k_mul - z3.If(r0 < 0, 1, 0) + z3.If(r1 >= q, 1, 0)
        ok = z3.And(y >= 0, y <= U32_MAX, prod <= U64_MAX, r2 >= 0, r2 < q, q_wit * q + r2 == signed_v)
        s.add(z3.Not(ok))
        prove_unsat(f"FermatNTT65537 signed->mod-{q} final reduction exact for all val in [0, 65536]", s, log)

    # 4e. NativeNTT193::m193 (QF_LIA), add193 & sub193 (QF_BV)
    Q193, MU193 = 193, 86928
    s = z3.Solver()
    x = z3.Int("x193")
    s.add(x >= 0, x <= 16 * 192 * 192)
    prod = x * MU193
    q_est = int_div_floor(prod, 1 << 24, "m193", s)
    r = x - q_est * Q193
    res = z3.If(r >= Q193, r - Q193, r)
    q_wit = q_est + z3.If(r >= Q193, 1, 0)
    s.add(z3.Not(z3.And(prod <= U64_MAX, r >= 0, res >= 0, res < Q193, q_wit * Q193 + res == x)))
    prove_unsat("NativeNTT193::m193 exact & overflow-free for all x <= 16*192^2", s, log)

    s = z3.Solver()
    s.add(z3.ULT(a32, Q193), z3.ULT(b32, Q193))
    add_res = (a32 + b32) - (z3.BitVecVal(Q193, 32) & bv_ct_ge_u32(a32 + b32, z3.BitVecVal(Q193, 32)))
    s.add(add_res != z3.If(z3.UGE(a32 + b32, Q193), a32 + b32 - z3.BitVecVal(Q193, 32), a32 + b32))
    prove_unsat("NativeNTT193::add193 (QF_BV) exact for all a,b in [0, 192]", s, log)

    s = z3.Solver()
    s.add(z3.ULT(a32, Q193), z3.ULT(b32, Q193))
    d64 = z3.ZeroExt(32, a32) - z3.ZeroExt(32, b32)
    sub_res = z3.Extract(31, 0, d64 + ((d64 >> 63) & z3.BitVecVal(Q193, 64)))
    s.add(sub_res != z3.If(z3.ULT(a32, b32), a32 + z3.BitVecVal(Q193, 32) - b32, a32 - b32))
    prove_unsat("NativeNTT193::sub193 (QF_BV) exact for all a,b in [0, 192]", s, log)


# ---------------------------------------------------------------------------
# Proof Group 5: 2-Prime CRT Montgomery NTT (P1, P2) & crt_reconstruct
# ---------------------------------------------------------------------------
def verify_crt_mont(log: list[str]) -> None:
    log.append("\n[5] Constant-Time 2-Prime CRT Montgomery NTT (P1=998244353, P2=1004535809)")
    print(log[-1])

    P1, PINV1, R2_1 = 998244353, 998244351, 932051910
    P2, PINV2, R2_2 = 1004535809, 1004535807, 542374313
    P12 = P1 * P2
    HALF_P12 = P12 // 2
    R32 = 1 << 32

    for tag, P, PINV, R2 in [("P1", P1, PINV1, R2_1), ("P2", P2, PINV2, R2_2)]:
        assert (P * PINV) % R32 == R32 - 1
        assert R2 == (1 << 64) % P
        # Algebraic constant: P * PINV + 1 = K_pinv * 2^32
        K_pinv = (P * PINV + 1) // R32
        assert P * PINV + 1 == K_pinv * R32

        # 5a. mred exact & overflow-free for all t < P * 2^32 (QF_LIA):
        s = z3.Solver()
        t = z3.Int(f"t_{tag}")
        s.add(t >= 0, t < P * R32)
        t_hi, t_lo = int_mod_pos(t, R32, f"tlo_{tag}", s)
        # m = (t_lo * PINV) mod 2^32
        q_m, m = int_mod_pos(t_lo * PINV, R32, f"m_{tag}", s)
        sum64 = t + m * P
        # Because t + m*P == t_lo + t_lo*PINV*P == t_lo*(1 + PINV*P) == 0 (mod 2^32),
        # exact integer quotient u = (t + m*P) / 2^32 = t_hi + t_lo*K_pinv - q_m*P!
        u = int_div_floor(sum64, R32, f"u_{tag}", s)
        rem_u = sum64 - u * R32
        res = z3.If(u >= P, u - P, u)
        q_wit = m - z3.If(u >= P, R32, 0)
        ok = z3.And(
            sum64 <= U64_MAX,
            rem_u == 0,
            u >= 0,
            u < 2 * P,
            res >= 0,
            res < P,
            res * R32 == t + q_wit * P,
        )
        s.add(z3.Not(ok))
        prove_unsat(f"MontNTT512({tag})::mred exact & overflow-free for all t < P*2^32", s, log)

        # 5b/5c/5d. madd, msub, reduce_signed_small (QF_BV)
        a, b = z3.BitVecs(f"a_{tag} b_{tag}", 32)
        s = z3.Solver()
        s.add(z3.ULT(a, P), z3.ULT(b, P))
        s32 = a + b
        d = s32 - z3.BitVecVal(P, 32)
        neg = d >> 31
        madd_r = (s32 & neg) | (d & ~neg)
        s.add(madd_r != z3.If(z3.UGE(s32, P), s32 - z3.BitVecVal(P, 32), s32))
        prove_unsat(f"MontNTT512({tag})::madd (QF_BV) exact for all a,b in [0, P-1]", s, log)

        s = z3.Solver()
        s.add(z3.ULT(a, P), z3.ULT(b, P))
        d = a - b
        neg = d >> 31
        msub_r = d + (z3.BitVecVal(P, 32) & neg)
        s.add(msub_r != z3.If(z3.ULT(a, b), a + z3.BitVecVal(P, 32) - b, a - b))
        prove_unsat(f"MontNTT512({tag})::msub (QF_BV) exact for all a,b in [0, P-1]", s, log)

        x64 = z3.BitVec(f"xs_{tag}", 64)
        s = z3.Solver()
        s.add(x64 > -P, x64 < P)
        rs = z3.Extract(31, 0, x64 + ((x64 >> 63) & z3.BitVecVal(P, 64)))
        s.add(rs != z3.Extract(31, 0, z3.If(x64 < 0, x64 + z3.BitVecVal(P, 64), x64)))
        prove_unsat(f"MontNTT512({tag})::reduce_signed_small (QF_BV) exact for all |x| < P", s, log)

    # 5e. to_signed_p1 (QF_BV)
    v = z3.BitVec("v_p1", 32)
    H1 = P1 // 2
    s = z3.Solver()
    s.add(z3.ULT(v, P1))
    hi = (z3.BitVecVal(H1, 32) - v) >> 31
    out = z3.ZeroExt(32, v) - z3.ZeroExt(32, hi & z3.BitVecVal(P1, 32))
    s.add(out != z3.If(z3.UGT(v, H1), z3.ZeroExt(32, v) - z3.BitVecVal(P1, 64), z3.ZeroExt(32, v)))
    prove_unsat("CrtNTT512::to_signed_p1 (QF_BV) exact for all v in [0, P1-1]", s, log)

    # 5f. crt_reconstruct (QF_LIA composing mred + msub + 64-bit branchless centering!)
    p1_inv_p2 = 669690699
    assert (P1 * p1_inv_p2) % P2 == 1
    p1_inv_p2_mont = (p1_inv_p2 * R32) % P2
    q_p1p2 = (P1 * p1_inv_p2 - 1) // P2
    c_m = (p1_inv_p2 * R32) // P2
    assert p1_inv_p2_mont == p1_inv_p2 * R32 - c_m * P2

    s = z3.Solver()
    a1, a2 = z3.Ints("a1 a2")
    s.add(a1 >= 0, a1 < P1, a2 >= 0, a2 < P2)
    diff = z3.If(a2 < a1, a2 + P2 - a1, a2 - a1)
    t_crt = diff * p1_inv_p2_mont
    # Exact mred on t_crt:
    _, t_lo = int_mod_pos(t_crt, R32, "crt_tlo", s)
    _, m_crt = int_mod_pos(t_lo * PINV2, R32, "crt_m", s)
    sum_crt = t_crt + m_crt * P2
    u_crt = int_div_floor(sum_crt, R32, "crt_u", s)
    k = z3.If(u_crt >= P2, u_crt - P2, u_crt)
    x_pos = a1 + k * P1
    ge_b = z3.If(x_pos > HALF_P12, 1, 0)
    out_crt = x_pos - ge_b * P12
    # Exact modular congruence witnesses mod P1 and mod P2:
    diff_wrap = z3.If(a2 < a1, 1, 0)
    sub_b = z3.If(u_crt >= P2, 1, 0)
    q2_wit = (
        diff_wrap * R32
        + diff * q_p1p2 * R32
        + P1 * (m_crt - diff * c_m - sub_b * R32)
        - ge_b * P1 * R32
    )
    ok = z3.And(
        t_crt < P2 * R32,
        sum_crt <= U64_MAX,
        k >= 0,
        k < P2,
        x_pos >= 0,
        x_pos < P12,
        HALF_P12 - x_pos >= I64_MIN,
        HALF_P12 - x_pos <= I64_MAX,
        out_crt >= -HALF_P12,
        out_crt <= HALF_P12,
        out_crt - a1 == (k - ge_b * P2) * P1,
        (out_crt - a2) * R32 == q2_wit * P2,
    )
    s.add(z3.Not(ok))
    prove_unsat("CrtNTT512::crt_reconstruct exact & overflow-free for all (r1,r2) in Z_P1 x Z_P2", s, log)


# ---------------------------------------------------------------------------
# Proof Group 6: Chunked Base-A Barrett Division (barrett_divmod_u60 & divmod_A_u28)
# ---------------------------------------------------------------------------
def verify_baseA_barrett(log: list[str]) -> None:
    log.append("\n[6] CtBaseACodec Barrett Division (barrett_divmod_u60 & divmod_A_u28)")
    print(log[-1])

    for A in [43, 48, 37]:
        for pw, tag in [(5, f"{A}^5"), (2, f"{A}^2")]:
            d = A ** pw
            inv_s68 = (1 << 68) // d
            s = z3.Solver()
            val = z3.Int("val")
            s.add(val >= 0, val < (d << 32))
            prod = val * inv_s68
            q0 = int_div_floor(prod, 1 << 68, f"b60_{d}", s)
            r0 = val - q0 * d
            ge = z3.If(r0 >= d, 1, 0)
            q = q0 + ge
            r = r0 - ge * d
            ok = z3.And(
                prod <= U128_MAX,
                q0 <= U64_MAX,
                r0 >= 0,
                r0 - d >= I64_MIN,
                r0 - d <= I64_MAX,
                r >= 0,
                r < d,
                q >= 0,
                q <= U32_MAX,
                q * d + r == val,
            )
            s.add(z3.Not(ok))
            prove_unsat(f"CtBaseACodec::barrett_divmod_u60 (d={tag}={d}) exact for all val < d*2^32", s, log)

        inv_s36 = (1 << 36) // A
        s = z3.Solver()
        v = z3.Int("v28")
        s.add(v >= 0, v < (1 << 28))
        prod = v * inv_s36
        q0 = int_div_floor(prod, 1 << 36, f"b28_{A}", s)
        r0 = v - q0 * A
        ge = z3.If(r0 >= A, 1, 0)
        q = q0 + ge
        r = r0 - ge * A
        ok = z3.And(prod <= U64_MAX, r0 >= 0, r >= 0, r < A, q * A + r == v)
        s.add(z3.Not(ok))
        prove_unsat(f"CtBaseACodec::divmod_A_u28 (A={A}) exact for all v < 2^28", s, log)


# ---------------------------------------------------------------------------
# Proof Group 7: Constant-Time Cell Quantizers & Doubled Quantization Errors (QF_BV)
# ---------------------------------------------------------------------------
def verify_cell_quantizers(log: list[str]) -> None:
    log.append("\n[7] Constant-Time Width-3 & Width-4 Cell Quantizers and Doubled Error Ranges (QF_BV)")
    print(log[-1])

    for name, q, A in [("KEM824", 129, 43), ("KEM797", 111, 37)]:
        x = z3.BitVec("x_w3", 32)
        s = z3.Solver()
        s.add(z3.ULT(x, q))
        j = z3.LShR(x * z3.BitVecVal(43691, 32), 17)
        rem3 = x - j * z3.BitVecVal(3, 32)
        c2 = z3.BitVecVal(6, 64) * z3.ZeroExt(32, j) + z3.BitVecVal(2, 64)
        e = c2 - z3.BitVecVal(2, 64) * z3.ZeroExt(32, x)
        err_ok = z3.Or(e == -2, e == 0, e == 2)
        s.add(z3.Not(z3.And(z3.ULT(rem3, 3), z3.ULT(j, A), err_ok)))
        prove_unsat(f"{name} width-3 ct_cell & ct_midpoint2 exact (e in {{-2,0,+2}})", s, log)

    x = z3.BitVec("x_w4", 32)
    s = z3.Solver()
    s.add(z3.ULT(x, 193))
    lt4 = bv_ct_lt_u32(x, z3.BitVecVal(4, 32))
    bad = bv_ct_eq_u32(x, z3.BitVecVal(4, 32))
    hi = z3.LShR(x - z3.BitVecVal(1, 32), 2)
    j = bv_ct_select_u32(lt4, z3.BitVecVal(0, 32), hi)
    eq0 = bv_ct_eq_u64(z3.ZeroExt(32, j), z3.BitVecVal(0, 64))
    c2 = bv_ct_select_i64(
        eq0,
        z3.BitVecVal(3, 64),
        z3.BitVecVal(13, 64) + z3.BitVecVal(8, 64) * (z3.ZeroExt(32, j) - z3.BitVecVal(1, 64)),
    )
    e = c2 - z3.BitVecVal(2, 64) * z3.ZeroExt(32, x)
    err_ok = z3.Or(e == -3, e == -1, e == 1, e == 3)
    rem4 = (x - z3.BitVecVal(5, 32)) - z3.BitVecVal(4, 32) * (j - z3.BitVecVal(1, 32))
    cell_spec = z3.If(z3.ULT(x, 4), j == 0, z3.And(z3.UGE(j, 1), z3.ULT(rem4, 4)))
    prop = z3.And(
        (bad != 0) == (x == 4),
        z3.Implies(x != 4, z3.And(cell_spec, z3.ULT(j, 48), err_ok)),
    )
    s.add(z3.Not(prop))
    prove_unsat("KEM875 width-4 ct_cell & ct_midpoint2 exact (discard 4, e in {-3,-1,+1,+3})", s, log)


# ---------------------------------------------------------------------------
# Proof Group 8: 9-Stage Oblivious Barrel-Shifter Orientation Inverse (QF_BV)
# ---------------------------------------------------------------------------
def verify_barrel_orientation_inverse(log: list[str]) -> None:
    log.append("\n[8] 9-Stage Oblivious Barrel-Shifter Orientation Inverse (QF_BV, all 2^20 states)")
    print(log[-1])

    i = z3.BitVec("i", 16)
    a = z3.BitVec("a", 16)
    e_neg = z3.Bool("e_neg")
    s_neg = z3.Bool("s_neg")

    s = z3.Solver()
    s.add(z3.ULT(i, 512), z3.ULT(a, 512))

    pos = i
    flip = s_neg
    for b in range(8, -1, -1):
        step = 1 << b
        bit_set = z3.Extract(b, b, a) == 1
        under = z3.ULT(pos, step)
        pos_if_bit = z3.If(under, pos + z3.BitVecVal(512 - step, 16), pos - z3.BitVecVal(step, 16))
        flip_if_bit = z3.Xor(flip, under)
        pos = z3.If(bit_set, pos_if_bit, pos)
        flip = z3.If(bit_set, flip_if_bit, flip)

    src_idx = z3.If(e_neg, z3.BitVecVal(511, 16) - pos, pos)
    raw_fwd = z3.If(e_neg, a + z3.BitVecVal(511, 16) - src_idx, a + src_idx) & z3.BitVecVal(1023, 16)
    fwd_idx = raw_fwd & z3.BitVecVal(511, 16)
    fwd_flip = z3.Xor(s_neg, z3.UGE(raw_fwd, 512))

    total_flip = z3.Xor(flip, fwd_flip)
    s.add(z3.Not(z3.And(fwd_idx == i, z3.Not(total_flip))))
    prove_unsat("ct_undo_doubled 9-stage oblivious barrel shifter == T_dir^{-1} (all 2^20 states)", s, log)


def main() -> None:
    t_start = time.perf_counter()
    log: list[str] = [
        "Z3 SMT Formal Verification Report for src/ct_kem24.hpp",
        "=================================================================",
        f"Z3 version: {z3.get_version_string()}",
    ]
    print("\n".join(log))

    verify_ct_masks(log)
    verify_ctmod(log)
    verify_ctmod_wide(log)
    verify_ntt_enc(log)
    verify_crt_mont(log)
    verify_baseA_barrett(log)
    verify_cell_quantizers(log)
    verify_barrel_orientation_inverse(log)

    dt_all = time.perf_counter() - t_start
    n_proved = sum(1 for ln in log if ln.startswith("  [UNSAT / PROVED] "))
    footer = [
        "",
        "=================================================================",
        f"ALL {n_proved}/{n_proved} Z3 SMT FORMAL PROOFS PASSED (0 counterexamples / 100% UNSAT) in {dt_all:.2f}s.",
    ]
    print("\n".join(footer))
    log.extend(footer)

    RESULTS.mkdir(parents=True, exist_ok=True)
    det_lines = []
    for ln in log:
        if ln.startswith("  [UNSAT / PROVED] "):
            det_lines.append(ln.rsplit(" (", 1)[0])
        elif ln.startswith("ALL "):
            det_lines.append(f"ALL {n_proved}/{n_proved} Z3 SMT FORMAL PROOFS PASSED (0 counterexamples / 100% UNSAT).")
        else:
            det_lines.append(ln)
    (RESULTS / "formal_smt24.txt").write_text("\n".join(det_lines) + "\n")


if __name__ == "__main__":
    main()
