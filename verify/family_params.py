"""R23 Dual-Parameter Family (KEM824 primary + KEM875 prime-NTT) & Sub-800B Record (KEM797).
Exact integer arithmetic verification of:
  1. Canonical public-key orbit capacity & Theorem t:size separate/joint bit bounds.
  2. Ring factorization of X^512 + 1 mod q and exact unit density lower bounds.
  3. Exact sub-Gaussian constants gamma (width-3: gamma = 8/3; width-4: gamma = 5).
  4. Exact directed rational per-key DFR < 2^-200 using prices10.inc eleventh-moment tables.
  5. Exact C++ 64-bit / 128-bit integer overflow bounds for predictor & energy checks.
"""
from fractions import Fraction as F
from math import comb, isqrt, log2
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import certificate10 as c10

N = 512
Q0 = 131072
R0 = 1 << 24
S = 1 << 20
G = 2048
T = 11

PROFILES = {
    "KEM824": {
        "role": "Primary (zero-rejection odd Fermat-type q=3*43)",
        "n": 512,
        "q": 129,
        "q_factors": [(3, 1), (43, 1)],
        "cell_width": 3,
        "discarded_residue": None,
        "alphabet": 43,
        "gamma_num": 8,
        "gamma_den": 3,
        "pk_bytes": 448,
        "r_bytes": 28,
        "body_bytes": 348,
        "total_bytes": 824,
        "wf": 115,
        "wg1": 145,
        "wg2": 15,
        "B": 23,
        "cap": 51,
        "enc_retries": 1,
        "domain": "NGCC824/w3-43/r23",
    },
    "KEM875": {
        "role": "Prime-NTT Alternative (prime q=193, native 32-pt NTT)",
        "n": 512,
        "q": 193,
        "q_factors": [(193, 1)],
        "cell_width": 4,
        "discarded_residue": 4,
        "alphabet": 48,
        "gamma_num": 5,
        "gamma_den": 1,
        "pk_bytes": 485,
        "r_bytes": 32,
        "body_bytes": 358,
        "total_bytes": 875,
        "wf": 145,
        "wg1": 250,
        "wg2": 60,
        "B": 25,
        "cap": 74,
        "enc_retries": 2048,
        "domain": "NGCC875/w4-48/r23",
    },
    "KEM797": {
        "role": "Sub-800B Record (zero-rejection odd q=3*37)",
        "n": 512,
        "q": 111,
        "q_factors": [(3, 1), (37, 1)],
        "cell_width": 3,
        "discarded_residue": None,
        "alphabet": 37,
        "gamma_num": 8,
        "gamma_den": 3,
        "pk_bytes": 434,
        "r_bytes": 29,
        "body_bytes": 334,
        "total_bytes": 797,
        "wf": 109,
        "wg1": 117,
        "wg2": 5,
        "B": 26,
        "cap": 85,
        "enc_retries": 1,
        "domain": "NGCC797/w3-37/r23",
    },
}


def orbit_capacity(n: int, q: int) -> int:
    A = [0] * (n + 1)
    A[1] = 1
    for k in range(2, n + 1):
        s = 0
        for d in range(1, n // k + 1):
            s += comb(n - k * d + k - 2, k - 2)
        A[k] = (1 << (k - 1)) * s
    total = 1
    for t in range(1, (q - 1) // 2 + 1):
        b = q - 2 * t
        for k in range(1, n + 1):
            if k <= n - 3:
                pk = (b * (b + 1) // 2) * (b ** (n - k - 2))
            else:
                pk = b ** (n - k)
            total += A[k] * pk
    return total


def mult_order(a: int, m: int) -> int:
    e = 1
    v = a % m
    while v != 1:
        v = (v * a) % m
        e += 1
    return e


def exact_ln2_bounds():
    """Tight rational bounds lo < ln(2) < hi via atanh(1/3)."""
    s = 2 * sum(F(1, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(16))
    rem = F(2, 33 * 3 ** 33) * F(9, 8)
    return s, s + rem


def verify_subgaussian_width3():
    """Exact proof that uniform e in {-2, 0, +2} is sub-Gaussian with gamma = 8/3.
    E[e^{se}] = (1 + 2*cosh(2s))/3 = 1 + (2/3) * sum_{k>=1} (2s)^{2k} / (2k)!.
    We show term-by-term for every k >= 1:
      (2/3) * 4^k / (2k)! <= (4/3)^k / k!
    Proof:
      k=1: (2/3)*4/2 = 4/3 == (4/3)^1 / 1!
      Ratio LHS_{k+1}/LHS_k = 4 / ((2k+1)(2k+2)) = 2 / ((2k+1)(k+1)).
      Ratio RHS_{k+1}/RHS_k = (4/3) / (k+1).
      LHS ratio / RHS ratio = 3 / (2*(2k+1)) <= 3/6 = 1/2 < 1 for all k >= 1!
    Hence EVERY even Taylor coefficient of E[e^{se}] is <= the corresponding coefficient
    of exp((4/3) s^2) = exp((8/3) s^2 / 2), establishing E[e^{se}] <= exp((8/3) s^2 / 2)
    EXACTLY for ALL real s!
    """
    lhs = F(2, 3) * 4 / 2
    rhs = F(4, 3)
    assert lhs == rhs
    for k in range(1, 30):
        lhs_ratio = F(4, (2 * k + 1) * (2 * k + 2))
        rhs_ratio = F(4, 3 * (k + 1))
        assert lhs_ratio < rhs_ratio
        lhs *= lhs_ratio
        rhs *= rhs_ratio
        assert lhs <= rhs
    return F(8, 3)


def verify_subgaussian_width4():
    """Exact proof that uniform e in {-3, -1, +1, +3} is sub-Gaussian with gamma = 5.
    E[e^{se}] = (cosh(3s) + cosh(s))/2 = cosh(2s)*cosh(s)
              <= exp((2s)^2/2) * exp(s^2/2) = exp(5 s^2 / 2) for all real s,
    using the elementary term-by-term inequality cosh(x) <= exp(x^2/2)
    (since (2k)! >= 2^k * k! for all k >= 0).
    """
    fact2k = 1
    pow2_factk = 1
    for k in range(1, 30):
        fact2k *= (2 * k - 1) * (2 * k)
        pow2_factk *= 2 * k
        assert fact2k >= pow2_factk
    return F(5, 1)


def fmt_sci_up(x: F, sig: int = 3) -> str:
    """Exact directed upward scientific notation with `sig` digits after decimal."""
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


def verify_all():
    # First verify shared prices10.inc exact directed tables
    c10.verify(verbose=False)
    ln2_lo, ln2_hi = exact_ln2_bounds()
    assert verify_subgaussian_width3() == F(8, 3)
    assert verify_subgaussian_width4() == F(5, 1)

    rounding = F(4, S) + F(16 ** 2, 2 * G * G)
    out_lines = [
        "R23 Dual-Parameter Family (KEM824 + KEM875) & Sub-800B Record (KEM797)",
        "Exact Integer & Directed Rational Verification",
        "=" * 78,
        "Exact sub-Gaussian proofs: width-3 gamma=8/3 PASS (term-by-term Taylor); width-4 gamma=5 PASS (cosh(2s)cosh(s)).",
        "Exact prices10.inc directed check: PASS (83,025 normalizers, 81 moments).",
        "",
    ]
    summary = {}

    for name, p in PROFILES.items():
        n = p["n"]
        q = p["q"]
        A = p["alphabet"]
        w = p["cell_width"]
        rB = p["r_bytes"]
        pkB = p["pk_bytes"]
        bodyB = p["body_bytes"]
        totB = p["total_bytes"]
        assert pkB + rB + bodyB == totB

        # 1. Exact cell partition
        if p["discarded_residue"] is None:
            assert q == w * A
            enc_fail = F(0)
            p_acc_single = F(1)
        else:
            assert q - 1 == w * A
            p_acc_single = F(q - 1, q) ** n
            # Exact upper bound on (1 - p_acc)^2048:
            # Since p_acc > 69/1000 for q=193, (1 - 69/1000)^2048 < 2^-211
            assert p_acc_single > F(69, 1000)
            enc_fail = (F(931, 1000)) ** p["enc_retries"]
            assert enc_fail < F(1, 1 << 211)

        # 2. Exact orbit capacity & wire bounds (Theorem t:size)
        C = orbit_capacity(n, q)
        assert (1 << (8 * pkB - 8)) <= C < (1 << (8 * pkB))
        # Exact unit count in R_q = Z_q[X]/(X^512+1) via CRT over prime factors of q
        unit_count = 1
        nonunit_ub = F(0)
        fac_desc = []
        for pr, exp in p["q_factors"]:
            assert exp == 1
            d = mult_order(pr, 2 * n)
            m = n // d
            assert m * d == n
            fac_desc.append(f"mod {pr}: {m}x deg-{d}")
            unit_count *= (pr ** d - 1) ** m
            nonunit_ub += F(m, pr ** d)
        U0 = unit_count // (4 * n)
        assert U0 <= C
        Y = (1 << (8 * rB)) * (A ** n)
        assert (1 << (8 * bodyB - 8)) <= A ** n < (1 << (8 * bodyB))
        pk_min_bits = U0.bit_length()
        ct_min_bits = Y.bit_length()
        joint_min_bits = (U0 * Y).bit_length()
        joint_max_bits = (C * Y).bit_length()
        assert (joint_min_bits + 7) // 8 == totB or (joint_min_bits + 7) // 8 == totB - 1

        # 3. Exact predictor slope constant K_q = floor((2q)^2 / (2 ln 2))
        D = 2 * q
        Kq = int(F(D * D, 2) / ln2_hi)
        assert F(D * D) > 2 * ln2_hi * Kq
        assert F(D * D) < 2 * ln2_lo * (Kq + 1)

        # 4. Exact directed rational DFR < 2^-200 (with finite-tape shortfall & conditioning!)
        B = p["B"]
        cap = p["cap"]
        L = 1 << B
        N_pref = 1 << (8 * rB)
        # Finite-tape offset shortfall: >= 513 rejected 16-bit words out of 1,024
        tau = F(1, 1 << 3700)
        assert F(1 << 1024) * (F(65536 % q, 65536) ** 513) < tau
        exponent = T * B - cap - 1024 * T * rounding
        score = F(c10.pow2(c10.ceilq(S * (200 - exponent))), c10.ONE * (1 << 200))
        # Energy filter false-reject < e^-146 < 2^-210; raw & predicted truncation both have lambda >= 72
        assert 210 * ln2_hi < 146
        delta = score + F(1, 1 << 210) + F(4096, 1 << (4 * 72))
        if p["discarded_residue"] is None:
            # Zero-rejection profiles: every proposal is legal (p_acc = 1, Z_acc = 1 identically)
            fail = delta + F(L - 1, N_pref) + N_pref * tau
        else:
            # Prime-NTT KEM875: R22 first-successful-proposal conditioning over ideal tables
            eta = F(1, 1 << 112)
            omega = F(4, 1 << 1024)
            # Verify Hoeffding exponent: N_pref * eta^2 / 2 > 1024 * ln(2) + 1 (since N_pref = 2^256)
            assert N_pref * eta * eta > 2 * (1024 * ln2_hi + 2)
            assert 1 - p_acc_single + eta < F(931, 1000)
            enc_fail = F(931, 1000) ** p["enc_retries"]
            assert enc_fail < F(1, 1 << 211)
            fail = (p_acc_single / (p_acc_single - eta)) * (delta + F(L - 1, N_pref)) + omega + enc_fail + N_pref * tau
        assert fail < F(1, 1 << 200), f"{name}: DFR failed! fail={float(fail)}"
        # Exact certified downward-rounded 2-decimal floor of -log2(fail) via 100th powers
        dfr_bits_exact = log2(fail.denominator) - log2(fail.numerator)
        dfr_x100 = int(dfr_bits_exact * 100.0)
        while (fail.numerator ** 100) * (1 << dfr_x100) >= (fail.denominator ** 100):
            dfr_x100 -= 1
        while (fail.numerator ** 100) * (1 << (dfr_x100 + 1)) < (fail.denominator ** 100):
            dfr_x100 += 1
        assert (fail.numerator ** 100) * (1 << dfr_x100) < (fail.denominator ** 100)
        dfr_cert_str = f"{dfr_x100 / 100.0:.2f}"

        # 5. Exact integer arithmetic overflow checks for C++ Predictor (64-bit / 128-bit)
        gd, gn = p["gamma_den"], p["gamma_num"]
        den2 = 4 * gd * Q0 * Q0
        d_wide = R0 * R0 * den2
        # Any passing row has upper/d <= Kq*256/(257*72)
        max_b_ceil = (Kq * 256) // (257 * 72) + 1
        assert Kq * 256 * 8 * d_wide < (1 << 127)
        assert max_b_ceil * d_wide * 257 * 12 < (1 << 127)
        assert (max_b_ceil * 1000 + 1) * d_wide < (1 << 127)
        # Complete cross-term l1 sum check: 512 output coords * 512 conv terms each -> 256^2 * l1c_max^2 < 2^127
        h_cap = max_b_ceil * den2
        a_lim = isqrt(h_cap // gd)
        b_lim = isqrt(h_cap // gn)
        l1c_max = 512 * 512 * (gd * 2 * a_lim + gn * b_lim)
        cross_sq_max = (256 ** 2) * (l1c_max ** 2)
        assert cross_sq_max < (1 << 127)
        cross_sq_bits = cross_sq_max.bit_length()

        # Exact decoding SNR proxy
        wg_norm = p["wg1"] + 4 * p["wg2"]
        var_u = wg_norm + p["wf"] * (gn / gd)
        snr1 = q / (var_u ** 0.5)
        snr2 = (p["wf"] + wg_norm / (gn / gd)) ** 0.5

        out_lines.append(f"[{name}] {p['role']}")
        out_lines.append(
            f"  Wire: pk={pkB} B (C.bit_len={C.bit_length()}, U0.bit_len={pk_min_bits}) "
            f"+ r={rB} B + body={bodyB} B ({A}^512 bit_len={(A**n).bit_length()}) = {totB} B "
            f"(joint min={joint_min_bits}b -> {(joint_min_bits+7)//8} B, max={joint_max_bits}b)"
        )
        out_lines.append(
            f"  Ring: q={q} ({', '.join(fac_desc)}), non-unit prob <= {fmt_sci_up(nonunit_ub, 3)}"
        )
        out_lines.append(
            f"  Quantizer: width-{w} (A={A}, discarded={p['discarded_residue']}), "
            f"exact gamma={gn}/{gd}, max_enc_attempts={p['enc_retries']}, p_acc={float(p_acc_single):.6f}"
        )
        out_lines.append(
            f"  Secret: wf={p['wf']}, g=({p['wg1']}, {p['wg2']}) (||g||^2={wg_norm}), "
            f"SNR1={snr1:.3f}, SNR2={snr2:.2f}"
        )
        out_lines.append(
            f"  DFR Cert: K_q={Kq}, B={B} (L=2^{B}), cap={cap}, exponent={float(exponent):.4f}, "
            f"-log2(DFR upper bound) >= {dfr_cert_str} (approx {dfr_bits_exact:.6f}) > 200 PASS"
        )
        out_lines.append(
            f"  Overflow: max_b_ceil={max_b_ceil}, cross_sq_max={cross_sq_bits}b (<127b), 128-bit checks PASS"
        )
        out_lines.append("")

        summary[name] = {
            "q": q,
            "pk_bytes": pkB,
            "r_bytes": rB,
            "body_bytes": bodyB,
            "total_bytes": totB,
            "C_bits": C.bit_length(),
            "U0_bits": pk_min_bits,
            "body_bits": (A ** n).bit_length(),
            "joint_min_bits": joint_min_bits,
            "joint_max_bits": joint_max_bits,
            "nonunit_ub": float(nonunit_ub),
            "Kq": Kq,
            "B": B,
            "cap": cap,
            "L": L,
            "dfr_cert_neg_log2": float(dfr_cert_str),
            "dfr_exact_neg_log2": round(dfr_bits_exact, 6),
            "cross_sq_bits": cross_sq_bits,
            "delta_float": float(delta),
            "fail_float": float(fail),
            "enc_fail_float": float(enc_fail),
            "p_acc_single": float(p_acc_single),
            "snr1": round(snr1, 4),
            "snr2": round(snr2, 4),
        }

    out_text = "\n".join(out_lines)
    print(out_text)
    (BASE.parent / "results" / "family_params23.txt").write_text(out_text)
    (BASE.parent / "results" / "family_params23.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


if __name__ == "__main__":
    verify_all()
