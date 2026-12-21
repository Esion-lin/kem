"""R24 Independent Per-Key Exact-Integer DFR Certificate Verifier (Strictly Zero Floating Point).

Independently audits all 15 real accepted keys exported to work-r24/checks/results/keys_dump24.json
using ONLY Python exact integers and Fractions (no float, no math.log2, no floating-point helpers):
  1. Verifies prices10.inc directly via exact integer directed pow2 arithmetic (83,025 normalizers,
     81 moments, 7^11 histogram tuples).
  2. Enforces strict schema & type checks on keys_dump24.json: exact profile set, exact array lengths,
     exact Python `int` element types, canonical h coefficients in [0, q-1], and exact ring-unit
     membership of f, g, h in R_q^x via exact modular norm-tower inversion.
  3. For every dumped key across KEM824, KEM875, and KEM797:
     (a) Fixed weights (wf, wg1, wg2), parity F,G in 2*R, ||F||,||G|| <= 2048, ||w|| <= 2^26.
     (b) Exact negacyclic identities g*F - f*G == 2*q in Z[X]/(X^512+1) and f*h == g (mod q).
     (c) Exact Layer-1 and Layer-2 integer Gram vectors, raw-coordinate variance screen
         72 * norm <= K_q * den, exact residual matrix H = (R0*I - P)*Gamma, exact l1_max,
         margin mg = 512 * err * l1_max, and exact per-row certified slope j_i >= 48 matching all
         1,024 stored slopes identically.
     (d) Exact cross-covariance l1 spectral bound 256^2 * l1c^2 <= g_den * g_num * Q0^2 * D^2.
     (e) Exact eleventh-moment certificate sum tot_m <= cap * 2^20.
     (f) Exact Hanson-Wright energy-filter bound matching k.energy_limit identically.
     (g) Exact per-key directed rational DFR upper bound certified via exact integer binary search
         on 100th powers (zero math.log2, zero float!).
"""
from fractions import Fraction as F
from math import isqrt
import json
import operator
from pathlib import Path
import sys
import time

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import certificate10 as c10
import family_params as fp

N = 512
Q0 = 131072
R0 = 16777216
SCALE = 1 << 20


def need(ok: bool, msg: str):
    if not ok:
        raise AssertionError(msg)


def check_int_list(arr, expected_len: int, label: str):
    need(isinstance(arr, list) and len(arr) == expected_len, f"{label}: bad length")
    for x in arr:
        need(type(x) is int, f"{label}: non-int element {type(x)}")


def negacyclic_mul(a, b):
    """Exact negacyclic polynomial product in Z[X]/(X^512 + 1)."""
    t = [0] * (2 * N)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                t[i + j] += ai * bj
    return [t[i] - t[i + N] for i in range(N)]


def negacyclic_mul_mod(a, b, q: int):
    n = len(a)
    t = [0] * (2 * n)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                t[i + j] += ai * bj
    return [(t[i] - t[i + n]) % q for i in range(n)]


def is_unit_mod_prime(a, p: int) -> bool:
    """Exact norm-tower unit test in F_p[X]/(X^n + 1) for power-of-2 n."""
    cur = [x % p for x in a]
    n = len(cur)
    while n > 1:
        b = [cur[i] if (i % 2 == 0) else (-cur[i]) % p for i in range(n)]
        prod = negacyclic_mul_mod(cur, b, p)
        cur = [prod[2 * i] for i in range(n // 2)]
        n //= 2
    return (cur[0] % p) != 0


def is_unit_mod_q(a, q_factors) -> bool:
    return all(is_unit_mod_prime(a, pr) for pr, _ in q_factors)


def adjoint(a):
    return [a[0]] + [-a[N - i] for i in range(1, N)]


def iroot_ceil(val: int, k: int) -> int:
    """Exact ceiling of val^(1/k) for non-negative integer val."""
    if val <= 0:
        return 0
    if k == 2:
        r = isqrt(val)
        return r if r * r == val else r + 1
    lo, hi = 1, 1 << ((val.bit_length() + k - 1) // k + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k >= val:
            hi = mid
        else:
            lo = mid + 1
    need((lo - 1) ** k < val <= lo ** k, "iroot_ceil check")
    return lo


def verify_prices10_exact_int():
    """Exact integer verification of prices10.inc (zero floating point)."""
    tab, mom = c10.read_tables()
    need(len(tab) == len(mom) == c10.MAX - c10.MIN + 1, "prices10 size")
    h = c10.histogram()
    for j, row, v in zip(range(c10.MIN, c10.MAX + 1), tab, mom):
        need(len(row) == c10.G // 2 + 1 and 0 < v < 2 * c10.S, "prices10 row")
        m = sum(n * c10.pow2(-(c10.S * j * q // (8 * (c10.T + 1)))) for q, n in h.items())
        need(m <= c10.pow2(v, False), "prices10 moment check")
        for i, c_val in enumerate(row):
            need(0 < c_val < 2 * c10.S, "prices10 cell")
            diffs = (c10.G - 2 * i, c10.G + 2 * i, 4 * c10.G - 4 * i)
            args = [-c10.S * j * a // (8 * c10.G) for a in diffs]
            need(all(c10.S * j * a % (8 * c10.G) == 0 for a in diffs), "prices10 grid")
            need(c10.ONE + sum(c10.pow2(e) for e in args) <= c10.pow2(c_val, False), "prices10 upper")
            need(c10.ONE + sum(c10.pow2(e, False) for e in args) >= c10.pow2(c_val - 2), "prices10 lower")
    return tab, mom


def cert_predictor_exact(a, b, sec: bool, gd: int, gn: int, Kq: int, p_flat, expected_slopes):
    """Pure exact-integer independent audit of one 512x512 Predictor layer."""
    lim = 30_000_000_000 if sec else 2
    norm = 0
    for i in range(N):
        need(abs(a[i]) <= lim and abs(b[i]) <= lim, "coeff lim")
        norm += gd * a[i] * a[i] + gn * b[i] * b[i]
    den = 4 * gd * Q0 * Q0 if sec else gd
    need(norm > 0 and 72 * norm <= Kq * den, "raw-coordinate variance screen")

    gram = [0] * (2 * N)
    for j in range(N):
        v = 0
        for l in range(N):
            k = (j + l) & 511
            sgn = 1 if (l + j < N) else -1
            v += sgn * (gd * a[k] * a[l] + gn * b[k] * b[l])
        gram[N + j] = gram[N - j] = v

    l1m = R0
    err = 0
    dg = [0] * N
    mul = operator.mul
    off = 0
    for i in range(N):
        row_c = p_flat[off : off + i]
        off += i
        if i > 0:
            l1 = R0 + sum(abs(x) for x in row_c)
            need(l1 <= 256 * R0, "row l1 bound")
            if l1 > l1m:
                l1m = l1
        for j in range(i + 1):
            base = N - j
            v = R0 * gram[base + i] - (sum(map(mul, row_c, gram[base : base + i])) if i > 0 else 0)
            if j < i:
                av = -v if v < 0 else v
                if av > err:
                    err = av
            else:
                dg[i] = v

    d = R0 * R0 * den
    umax = (Kq * 256 * d) // (257 * 72)
    need(err <= umax // (N * l1m), "err overflow pre-check")
    mg = N * err * l1m
    slopes = []
    for i in range(N):
        up = dg[i] * R0 + mg
        need(0 < up <= umax, f"row {i} up bound")
        ji = (Kq * 256 * 8 * d) // (257 * 12 * up)
        need(ji >= 48, f"row {i} slope < 48")
        slopes.append(min(128, ji))
    need(slopes == expected_slopes, "independent exact slope mismatch vs C++ key!")
    return slopes, err, l1m


def floor_neg_log2_x100_exact(fail: F) -> int:
    """Exact integer binary search for max integer x such that fail^100 * 2^x < 1 (ZERO float!)."""
    num100 = fail.numerator ** 100
    den100 = fail.denominator ** 100
    lo, hi = 0, 30000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (num100 << mid) < den100:
            lo = mid
        else:
            hi = mid - 1
    need((num100 << lo) < den100 and (num100 << (lo + 1)) >= den100, "exact pow100 floor check")
    return lo


def fmt_x100(x: int) -> str:
    return f"{x // 100}.{x % 100:02d}"


def fmt_rat_2dec(num: int, den: int) -> str:
    """Exact integer-scaled 2-decimal upward string of num/den (zero float)."""
    v = (num * 100 + den - 1) // den
    return f"{v // 100}.{v % 100:02d}"


EXPECTED_KEY_FIELDS = frozenset({"f", "g", "h", "F", "G", "w", "p1", "s1", "p2", "s2", "energy_limit"})


def no_dup_object_pairs_hook(pairs):
    """Reject duplicate JSON object keys strictly."""
    out = {}
    for k, v in pairs:
        need(k not in out, f"duplicate JSON key: {k}")
        out[k] = v
    return out


def verify_all():
    t0_ns = time.monotonic_ns()
    print("R24 Independent Per-Key Exact-Integer DFR Certificate Verifier (Zero Floating Point)")
    print("=" * 84)
    _, log_moment = verify_prices10_exact_int()
    ln2_lo, ln2_hi = fp.exact_ln2_bounds()
    rounding = F(4, fp.S) + F(16 ** 2, 2 * fp.G * fp.G)

    dump_path = BASE.parent / "results" / "keys_dump24.json"
    need(dump_path.exists(), f"Missing {dump_path}; run native key dumper first.")
    data = json.loads(dump_path.read_text(), object_pairs_hook=no_dup_object_pairs_hook)
    need(isinstance(data, dict) and set(data.keys()) == set(fp.PROFILES.keys()), "exact profile set mismatch")

    lines = [
        "R24 Independent Per-Key Exact-Integer DFR Certificate Audit Report (Zero Floating Point)",
        "=" * 88,
        "Verified prices10.inc via pure exact integers (83,025 normalizers, 81 moments, 7^11 histogram): PASS",
        "",
    ]
    out_json = {}

    for name, p in fp.PROFILES.items():
        q = p["q"]
        D = 2 * q
        gd, gn = p["gamma_den"], p["gamma_num"]
        B, cap, rB = p["B"], p["cap"], p["r_bytes"]
        L = 1 << B
        N_pref = 1 << (8 * rB)
        Kq_frac = F(D * D, 2) / ln2_hi
        Kq = Kq_frac.numerator // Kq_frac.denominator
        need(F(D * D) > 2 * ln2_hi * Kq and F(D * D) < 2 * ln2_lo * (Kq + 1), "Kq exact check")
        tau = F(1, 1 << 3700)
        need(F(1 << 1024) * (F(65536 % q, 65536) ** 513) < tau, "tau check")

        keys = data[name]
        need(isinstance(keys, list) and len(keys) == 5, f"{name}: expected exactly 5 dumped keys")
        key_reports = []
        worst_x100 = 10 ** 9
        best_x100 = 0
        max_tot_m = 0

        for idx, kd in enumerate(keys):
            need(isinstance(kd, dict) and set(kd.keys()) == EXPECTED_KEY_FIELDS, f"{name} key {idx}: unexpected/missing JSON fields")
            f, g, h = kd["f"], kd["g"], kd["h"]
            F_poly, G_poly, w = kd["F"], kd["G"], kd["w"]
            p1, s1, p2, s2 = kd["p1"], kd["s1"], kd["p2"], kd["s2"]
            en_stored = kd["energy_limit"]
            need(type(en_stored) is int, "energy_limit must be int")
            for arr, exp_l, lbl in [
                (f, N, "f"), (g, N, "g"), (h, N, "h"), (F_poly, N, "F"), (G_poly, N, "G"), (w, N, "w"),
                (p1, N * (N - 1) // 2, "p1"), (s1, N, "s1"), (p2, N * (N - 1) // 2, "p2"), (s2, N, "s2"),
            ]:
                check_int_list(arr, exp_l, f"{name}[{idx}].{lbl}")

            # (a) Weights, canonical h range, bounds, parity, and exact ring unit membership
            need(all(0 <= x < q for x in h), "h canonical range [0, q-1]")
            need(sum(1 for x in f if abs(x) == 1) == p["wf"] and all(abs(x) <= 1 for x in f), "f weight")
            need(sum(1 for x in g if abs(x) == 1) == p["wg1"] and sum(1 for x in g if abs(x) == 2) == p["wg2"], "g weight")
            need(all(abs(x) <= 2 for x in g), "g range")
            need(all((x % 2 == 0) and abs(x) <= 2048 for x in F_poly), "F parity/bound")
            need(all((x % 2 == 0) and abs(x) <= 2048 for x in G_poly), "G parity/bound")
            need(all(abs(x) <= (1 << 26) for x in w), "w bound")
            need(is_unit_mod_q(f, p["q_factors"]), f"{name} key {idx}: f not unit mod {q}")
            need(is_unit_mod_q(g, p["q_factors"]), f"{name} key {idx}: g not unit mod {q}")
            need(is_unit_mod_q(h, p["q_factors"]), f"{name} key {idx}: h not unit mod {q}")

            # (b) Exact algebraic identities: g*F - f*G == D and f*h == g (mod q)
            lhs = negacyclic_mul(g, F_poly)
            rhs = negacyclic_mul(f, G_poly)
            fh = negacyclic_mul(f, h)
            for i in range(N):
                need(lhs[i] - rhs[i] == (D if i == 0 else 0), f"{name} key {idx}: gF-fG != 2q")
                need((fh[i] - g[i]) % q == 0, f"{name} key {idx}: fh != g mod q")

            # (c) Exact Layer-1 & Layer-2 Predictor independent integer certification
            wg = negacyclic_mul(w, g)
            wf_p = negacyclic_mul(w, f)
            A_poly = [Q0 * G_poly[i] - wg[i] for i in range(N)]
            B_poly = [Q0 * F_poly[i] - wf_p[i] for i in range(N)]

            sl1, _, _ = cert_predictor_exact(g, f, False, gd, gn, Kq, p1, s1)
            sl2, _, _ = cert_predictor_exact(A_poly, B_poly, True, gd, gn, Kq, p2, s2)

            # (d) Exact cross-covariance l1 spectral check
            ca = negacyclic_mul(g, adjoint(A_poly))
            cb = negacyclic_mul(f, adjoint(B_poly))
            l1c = sum(abs(gd * ca[i] + gn * cb[i]) for i in range(N))
            need(256 * 256 * l1c * l1c <= gd * gn * Q0 * Q0 * D * D, f"{name} key {idx}: cross-cov failed")

            # (e) Exact eleventh-moment certificate sum
            tot_m = sum(log_moment[j - 48] for j in sl1) + sum(log_moment[j - 48] for j in sl2)
            need(tot_m <= cap * SCALE, f"{name} key {idx}: moment cap exceeded")
            if tot_m > max_tot_m:
                max_tot_m = tot_m

            # (f) Exact Hanson-Wright energy-filter bound
            gg = negacyclic_mul(g, adjoint(g))
            ff = negacyclic_mul(f, adjoint(f))
            J = [gd * gg[i] + gn * ff[i] for i in range(N)]
            sq = sum(x * x for x in J)
            tr = (J[0] * N + gd - 1) // gd
            var = (sq * N + gd * gd - 1) // (gd * gd)
            J8 = J
            for _ in range(3):
                J8 = negacyclic_mul(J8, J8)
            tr8 = N * J8[0]
            root8 = iroot_ceil(tr8, 8)
            root2 = iroot_ceil(var * 146, 2)
            en_lim = tr + 2 * root2 + 292 * ((root8 + gd - 1) // gd)
            need(en_lim == en_stored, f"{name} key {idx}: energy_limit mismatch ({en_lim} != {en_stored})")

            # (g) Per-key exact directed rational DFR upper bound (pure exact integer binary search!)
            actual_exp = fp.T * B - F(tot_m, SCALE) - 1024 * fp.T * rounding
            score_k = F(c10.pow2(c10.ceilq(fp.S * (200 - actual_exp))), c10.ONE * (1 << 200))
            delta_k = score_k + F(1, 1 << 210) + F(4096, 1 << (4 * 72))
            if p["discarded_residue"] is None:
                fail_k = delta_k + F(L - 1, N_pref) + N_pref * tau
            else:
                p_acc = F(q - 1, q) ** N
                eta = F(1, 1 << 112)
                omega = F(4, 1 << 1024)
                enc_fail = F(931, 1000) ** p["enc_retries"]
                fail_k = (p_acc / (p_acc - eta)) * (delta_k + F(L - 1, N_pref)) + omega + enc_fail + N_pref * tau
            need(fail_k < F(1, 1 << 200), f"{name} key {idx}: per-key DFR >= 2^-200")
            cert_x100 = floor_neg_log2_x100_exact(fail_k)
            if cert_x100 < worst_x100:
                worst_x100 = cert_x100
            if cert_x100 > best_x100:
                best_x100 = cert_x100
            key_reports.append({
                "key_idx": idx,
                "moment_raw_scaled": tot_m,
                "moment_upper_2dec": fmt_rat_2dec(tot_m, SCALE),
                "cap": cap,
                "min_slope": min(min(sl1), min(sl2)),
                "energy_limit": en_lim,
                "cert_neg_log2_dfr_ub_floor": fmt_x100(cert_x100),
            })

        lines.append(
            f"[{name}] Independently audited {len(keys)}/{len(keys)} real accepted keys (strict zero-float Python int): 100% PASS"
        )
        lines.append(
            "  Checks per key: schema/types, f,g,h units mod q, gF-fG=2q, fh=g mod q, 72*norm<=Kq*den, 1024/1024 slopes, cross-cov, moment<=cap, Hanson-Wright"
        )
        lines.append(
            f"  Max moment: {fmt_rat_2dec(max_tot_m, SCALE)}/{cap} | certified per-key -log2(DFR_ub) floor range: [{fmt_x100(worst_x100)}, {fmt_x100(best_x100)}] (all > 200)"
        )
        for kr in key_reports:
            lines.append(
                f"    key #{kr['key_idx']}: moment<={kr['moment_upper_2dec']}/{kr['cap']} (raw={kr['moment_raw_scaled']}), "
                f"min_slope={kr['min_slope']}, energy_lim={kr['energy_limit']}, "
                f"certified -log2(DFR_ub) >= {kr['cert_neg_log2_dfr_ub_floor']}"
            )
        lines.append("")
        out_json[name] = {
            "keys_audited": len(keys),
            "all_pass": True,
            "worst_cert_floor": fmt_x100(worst_x100),
            "best_cert_floor": fmt_x100(best_x100),
            "keys": key_reports,
        }

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    lines.append("ALL 15/15 KEYS PASS INDEPENDENT ZERO-FLOAT EXACT-INTEGER AUDIT.")
    text = "\n".join(lines) + "\n"
    print(text)
    print(f"(wall-clock audit time: {elapsed_ms} ms — excluded from deterministic report file)")
    (BASE.parent / "results" / "dfr_cert24.txt").write_text(text)
    (BASE.parent / "results" / "dfr_cert24.json").write_text(json.dumps(out_json, indent=2) + "\n")


if __name__ == "__main__":
    verify_all()
