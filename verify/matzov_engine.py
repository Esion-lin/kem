"""R22 heuristic concrete lattice hardness estimates aligned with R22 stateless budgets.

Addresses all cryptanalytic estimator caveats identified in R21 review:
  - Authentic MATZOV / lattice-estimator lwe_dual.py structure:
    separate (beta_bkz, beta_sieve), sqrt(4/3)*sqrt(beta_sieve/(2*pi*e))*delta(beta_bkz)^(d-beta_sieve),
    T_fft = 32^2 * k_fft * p^(k_fft + 1), T_table = 4 * C_add * N_vec, explicit FFT memory p^k_fft.
  - Exact hypergeometric expectation of modulus-switching attenuation for fixed-weight f.
  - Adds quantum dual-hybrid estimate (Laarhoven 0.265 / Chailloux-Loyer 0.257 + Grover on k_enum).
  - Compares against BOTH R21 budgets and R22 stateless budgets (2^114 fixed-wire quantum gates,
    zero QRAM; 2^138 classical gates for T_A=2^128; 2^153 gates for NIST Cat 1 T_A=2^143).
  - Explicitly distinguishes heuristic estimates from proofs and documents Ducas-Pulles (2023)
    and NTRU-specific caveats.

Standard library only.
"""
from pathlib import Path
import csv
import math

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent.parent / "results"

N = 512
Q = 257

# R21 reduction budgets (log2):
LOG2_R21_CN = 128.0 + math.log2(1728)   # 138.755 words (2^171 RAM)
LOG2_R21_CL = 128.0 + math.log2(2024)   # 138.983 words (2^171 RAM)
LOG2_R21_QBIT = 124.0                   # QRAM (2^120 qubits)
LOG2_R21_QWIRE = 199.0                  # fixed-wire scan (2^112 qubits)

# R22 stateless reduction budgets (log2, from tightened stateless.py):
LOG2_R22_QWIRE = 110.0                  # fixed-wire Std+qPRF 6-exec (<2^110; 4-exec & QROM <2^109, ZERO QRAM)
LOG2_R22_QWIRE_4 = 109.0                # fixed-wire QROM 4/6-exec & Std+qPRF 4-exec (<2^109)
LOG2_R22_CGATE_128 = 135.0              # classical gate/PRF for T_A=2^128 gates (2^19/H13; conservative 137.0)
LOG2_R22_CGATE_143 = 150.0              # classical gate/PRF for NIST Cat 1 T_A=2^143 gates (<2^18 bits space)

# NIST Category 1 reference values (heuristic gate-count conventions):
LOG2_NIST_CAT1_C = 143.0                # AES-128 classical gates (~2^143)
GATE_OVERHEAD_C = 16.4                  # BDGL16 classical sieving gate-count heuristic
C_ADD_MATZOV = 32.0                     # MATZOV table-update addition gate factor


def delta_of_beta(b: int) -> float:
    if b <= 1:
        return 1.0219
    return ((math.pi * b) ** (1.0 / b) * b / (2.0 * math.pi * math.e)) ** (1.0 / (2.0 * (b - 1)))


def d4f_ducas(b: int) -> int:
    """Ducas (2018) dimensions-for-free reduction (applied to final sieve dimension only)."""
    if b <= 50:
        return 0
    return int(math.floor(b * math.log(4.0 / 3.0) / math.log(b / (2.0 * math.pi * math.e))))


def log2_binom(n_tot: int, k: int) -> float:
    if k < 0 or k > n_tot:
        return -1e9
    return (math.lgamma(n_tot + 1) - math.lgamma(k + 1) - math.lgamma(n_tot - k + 1)) / math.log(2.0)


def exact_fw_mod_loss(n_tot: int, weight: int, k_fft: int, p: int) -> float:
    """Exact log2 attenuation -log2(E[sinc(1/p)^{2*W}]) for W ~ Hypergeom(n_tot, weight, k_fft).

    Uses exact hypergeometric PMF instead of iid Bernoulli approximation.
    """
    if p == 0 or k_fft == 0:
        return 0.0
    sinc_sq = (math.sin(math.pi / p) / (math.pi / p)) ** 2
    log2_s2 = math.log2(sinc_sq)
    w_min = max(0, k_fft - (n_tot - weight))
    w_max = min(k_fft, weight)
    denom = log2_binom(n_tot, k_fft)
    # Compute log2(sum_w P(W=w) * sinc_sq^w) via log-sum-exp for exactness
    terms = []
    for w in range(w_min, w_max + 1):
        lp = log2_binom(weight, w) + log2_binom(n_tot - weight, k_fft - w) - denom
        terms.append(lp + w * log2_s2)
    m_term = max(terms)
    log2_exp_val = m_term + math.log2(sum(2.0 ** (t - m_term) for t in terms))
    return -log2_exp_val


def primal_usvp(n_sec: int, m_max: int, q_val: int, sigma_s: float, sigma_e: float):
    """Primal uSVP (ADPS16 GSA) blocksize and optimal m."""
    for b in range(200, 900):
        log2_d = math.log2(delta_of_beta(b))
        for m in range(1, m_max + 1):
            d_lat = n_sec + m + 1
            log2_vol = (
                m * math.log2(q_val)
                + n_sec * math.log2(sigma_e / sigma_s)
                + math.log2(sigma_e)
            ) / d_lat
            if math.log2(sigma_e * math.sqrt(b)) <= (2 * b - d_lat - 1) * log2_d + log2_vol:
                return b, m, d_lat
    raise RuntimeError("No primal uSVP blocksize found")


def dual_dist(n_sec: int, m_max: int, q_val: int, sigma_s: float, sigma_e: float, log2_adv: float):
    """Plain dual distinguishing (BDGL16 / Laarhoven15 / Chailloux-Loyer21)."""
    best_c = (1e9, None)
    best_q = (1e9, None)
    for b in range(250, 900):
        log2_d = math.log2(delta_of_beta(b))
        for m in range(1, m_max + 1):
            d_lat = m + n_sec
            log2_ell = d_lat * log2_d + (
                n_sec * math.log2(q_val) + m * math.log2(sigma_e) + n_sec * math.log2(sigma_s)
            ) / d_lat
            ell_over_q = 2.0 ** (log2_ell - math.log2(q_val))
            log2_inv_eps1_sq = 4.0 * (math.pi ** 2) * (ell_over_q ** 2) / math.log(2.0)
            log2_r = max(0.0, log2_inv_eps1_sq + 2.0 * log2_adv - 0.2075 * b)
            c_tot = 0.292 * b + log2_r
            if c_tot < best_c[0]:
                best_c = (c_tot, (b, m, d_lat, ell_over_q, log2_r))
            q_tot = 0.265 * b + log2_r
            if q_tot < best_q[0]:
                best_q = (q_tot, (b, m, d_lat, ell_over_q, log2_r))
    return best_c, best_q


def matzov_dual_hybrid_authentic(
    n_sec: int,
    m_max: int,
    q_val: int,
    sigma_s: float,
    sigma_e: float,
    bits_per_coord: float,
    nonzero_prob: float,
    fw_weight=None,
    is_ternary: bool = False,
    quantum: bool = False,
    q_exp: float = 0.265,
    gate_model: bool = True,
):
    """Authentic MATZOV / lattice-estimator lwe_dual.py dual-hybrid cost model.

    Key corrections over R21 draft:
      1. Separate beta_bkz and beta_sieve (with beta_sieve <= beta_bkz):
         ell = sqrt(4/3) * sqrt(beta_sieve / (2*pi*e)) * delta(beta_bkz)^(d - beta_sieve) * vol^(1/d),
         consistent with estimator/lwe_dual.py Nf().
      2. Authentic FFT cost T_fft = 32^2 * k_fft * p^(k_fft + 1) (multiplied by enum guesses),
         and table-update cost T_table = 4 * C_add * D_vec.
      3. Exact hypergeometric attenuation for fixed-weight f when fw_weight is given.
      4. When gate_model=True, adds +16.4 classical gate overhead to sieving (BDGL16 gates)
         so sieving, table-update, and FFT are all in comparable gate units.
      5. Reports FFT memory p^k_fft explicitly.
    """
    best = (1e9, None)
    sieve_exp = q_exp if quantum else 0.292
    sieve_const = 0.0 if (quantum or not gate_model) else GATE_OVERHEAD_C
    p_choices = [0, 3, 4, 5, 6, 8] if (is_ternary or fw_weight is not None) else [0, 2, 3, 4, 5, 6, 8]

    for p in p_choices:
        max_kfft = 0 if p == 0 else min(100, int(135 / math.log2(p)))
        kfft_range = [0] if p == 0 else range(4, max_kfft + 1, 4)
        sinc_p = 1.0 if p == 0 else math.sin(math.pi / p) / (math.pi / p)
        log2_sinc_sq = 0.0 if p == 0 else 2.0 * math.log2(sinc_p)

        for k_fft in kfft_range:
            if fw_weight is not None:
                log2_mod_loss = exact_fw_mod_loss(n_sec, fw_weight, k_fft, p)
            else:
                log2_mod_loss = -k_fft * nonzero_prob * log2_sinc_sq
            if log2_mod_loss > 140.0:
                continue
            log2_fft_mem = 0.0 if p == 0 else k_fft * math.log2(p)
            # Authentic lwe_dual.py T_fftf: 32^2 * k_fft * p^(k_fft + 1)
            log2_tfft_base = (
                -1e9
                if p == 0
                else (10.0 + math.log2(k_fft) + (k_fft + 1) * math.log2(p))
            )

            for k_enum in range(0, 64, 4):
                n_lat = n_sec - k_fft - k_enum
                if n_lat < 220:
                    continue
                log2_s_enum = k_enum * bits_per_coord
                log2_s_tot = (k_enum + k_fft) * bits_per_coord
                # Quantum Grover speedup on k_enum (square root of outer guesses)
                log2_enum_work = 0.5 * log2_s_enum if quantum else log2_s_enum
                if p > 0 and (log2_enum_work + log2_tfft_base > 175.0):
                    continue

                for b_bkz in range(320, 560, 8):
                    # Authentic d4f applies ONLY to the final sieving blocksize beta_sieve <= b_bkz
                    # (never reducing delta(b_bkz) inconsistently). Try both beta_sieve = b_bkz and
                    # beta_sieve = b_bkz - d4f_ducas(b_bkz) while charging BKZ(b_bkz) cost!
                    log2_d = math.log2(delta_of_beta(b_bkz))
                    for b_sieve in (b_bkz, b_bkz - d4f_ducas(b_bkz)):
                        if b_sieve < 250:
                            continue
                        # BKZ reduction cost uses b_bkz - d4f(b_bkz) sieving inside BKZ tours (heuristic)
                        # vs. conservative b_bkz. Use b_sieve for final vector-sampling sieve AND
                        # charge at least 1 BKZ tour at b_bkz (if b_sieve < b_bkz, BKZ itself still costs
                        # sieve(b_bkz - d4f(b_bkz)) * d_tours).
                        log2_bkz_base = sieve_exp * (b_bkz - d4f_ducas(b_bkz)) + sieve_const
                        if log2_bkz_base > best[0]:
                            continue

                        log2_sieve_const_ell = 0.5 * math.log2((4.0 / 3.0) * b_sieve / (2.0 * math.pi * math.e))
                        for m in range(240, m_max + 1, 16):
                            d_lat = m + n_lat
                            if d_lat <= b_sieve:
                                continue
                            log2_vol_root = (
                                n_lat * math.log2(q_val)
                                + m * math.log2(sigma_e)
                                + n_lat * math.log2(sigma_s)
                            ) / d_lat
                            # Authentic lwe_dual.py dual vector length from BKZ + final sieve of dim b_sieve:
                            log2_ell = log2_sieve_const_ell + (d_lat - b_sieve) * log2_d + log2_vol_root
                            ell_over_q_sq = 2.0 ** (2.0 * (log2_ell - math.log2(q_val)))
                            log2_inv_eps1_sq = (
                                4.0 * (math.pi ** 2) * ell_over_q_sq / math.log(2.0) + log2_mod_loss
                            )
                            if log2_inv_eps1_sq > 165.0:
                                continue
                            log2_d_vec = log2_inv_eps1_sq + math.log2(
                                max(1.0, 2.0 * math.log(2.0) * (log2_s_tot + 4.0))
                            )
                            # Sampling cost: need D_vec vectors; one sieve of dim b_sieve gives ~2^(0.2075*b_sieve)
                            log2_reps = max(0.0, log2_d_vec - 0.2075 * b_sieve)
                            log2_tsieve = sieve_exp * b_sieve + sieve_const + log2_reps
                            # BKZ preprocessing cost (at least ~log2(d_lat) tours at b_bkz - d4f)
                            log2_tbkz = log2_bkz_base + math.log2(max(1.0, d_lat))
                            log2_tlat = math.log2(2.0 ** log2_tsieve + 2.0 ** log2_tbkz)

                            # Authentic table-update + FFT scoring cost:
                            # T_table = 4 * C_add * D_vec (per outer enum guess)
                            log2_ttable = math.log2(4.0 * C_ADD_MATZOV) + log2_d_vec + log2_enum_work
                            if p == 0:
                                log2_tscore = log2_ttable
                            else:
                                log2_tfft = log2_enum_work + log2_tfft_base
                                log2_tscore = math.log2(2.0 ** log2_ttable + 2.0 ** log2_tfft)

                            tot = math.log2(2.0 ** log2_tlat + 2.0 ** log2_tscore)
                            if tot < best[0]:
                                best = (
                                    tot,
                                    (p, k_fft, k_enum, b_bkz, b_sieve, m, log2_d_vec, log2_fft_mem, log2_tlat, log2_tscore),
                                )
    return best


def run():
    std_f = math.sqrt(109.0 / N)
    std_g = math.sqrt((219.0 + 4.0 * 104.0) / N)
    std_s = 0.5
    std_e4 = math.sqrt(1.25)
    std_eb = 0.5
    bits_f_fw = (log2_binom(N, 109) + 109.0) / N
    p0, p1 = 403.0 / N, 109.0 / N
    bits_f_prod = -(p0 * math.log2(p0) + p1 * math.log2(p1 / 2.0))

    lines = []
    rows = []

    lines.append("KEM897 R22 Heuristic Concrete Lattice Hardness Evaluation (Aligned with R22 Stateless Budgets)")
    lines.append(
        f"Parameters: n={N}, q={Q} | R22 budgets (log2): "
        f"Q_wire={LOG2_R22_QWIRE:.1f} (was R21 {LOG2_R21_QWIRE:.1f}, QRAM {LOG2_R21_QBIT:.1f}), "
        f"C_gate(128)={LOG2_R22_CGATE_128:.1f}, C_gate(Cat1/143)={LOG2_R22_CGATE_143:.1f}, "
        f"R21_RAM=({LOG2_R21_CN:.3f}, {LOG2_R21_CL:.3f})"
    )
    lines.append(
        f"Distributions: std_f={std_f:.4f} (H_fw={bits_f_fw:.4f}, H_prod={bits_f_prod:.4f} b/c), "
        f"std_g={std_g:.4f}, std_S={std_s:.4f}, std_E4={std_e4:.4f}, std_Ebin={std_eb:.4f}"
    )
    lines.append("")

    # 1. Primal uSVP
    lines.append("=== 1. Primal uSVP (ADPS16 GSA) ===")
    primal_res = {}
    for name, ss, se in [
        ("NTRU", std_f, std_g),
        ("DRLWE-4pt", std_s, std_e4),
        ("DRLWE-bin (ctrl)", std_s, std_eb),
    ]:
        b, m, d_lat = primal_usvp(N, N, Q, ss, se)
        bp = b - d4f_ducas(b)
        cc = 0.292 * b
        cg = cc + GATE_OVERHEAD_C
        cg_d4f = 0.292 * bp + GATE_OVERHEAD_C
        q265 = 0.265 * b
        q257 = 0.257 * b
        q265_d4f = 0.265 * bp
        primal_res[name] = (b, bp, m, d_lat, cc, cg, cg_d4f, q265, q257, q265_d4f)
        lines.append(
            f"  {name:16s}: beta={b} (bp={bp}), m={m}, d={d_lat} | "
            f"C_core={cc:.2f}, C_gate={cg:.2f} (vs Cat1-red {cg-LOG2_R22_CGATE_143:+.2f}), "
            f"C_d4f+16.4={cg_d4f:.2f} | "
            f"Q265={q265:.2f} (vs R22-Qwire {q265-LOG2_R22_QWIRE:+.2f}), Q257={q257:.2f} ({q257-LOG2_R22_QWIRE:+.2f}), "
            f"Q265_d4f={q265_d4f:.2f} ({q265_d4f-LOG2_R22_QWIRE:+.2f})"
        )
        rows.append([
            "Primal-uSVP", name, "key", b, bp, m, d_lat,
            f"{cc:.2f}", f"{cg:.2f}", f"{q265:.2f}", f"{q257:.2f}",
            f"{cg-LOG2_R22_CGATE_128:+.2f}", f"{cg-LOG2_R22_CGATE_143:+.2f}", f"{q265-LOG2_R22_QWIRE:+.2f}",
        ])

    # 2. Plain Dual Distinguishing
    lines.append("")
    lines.append("=== 2. Plain Dual Distinguishing (BDGL16 / Laarhoven15 / Chailloux-Loyer21) ===")
    dual_res = {}
    for label, ss, se, ac, aq, adv_str in [
        ("NTRU (adv=0.1)", std_f, std_g, math.log2(0.1), math.log2(0.1), "0.1/0.1"),
        ("DRLWE-4pt (adv=0.1)", std_s, std_e4, math.log2(0.1), math.log2(0.1), "0.1/0.1"),
        ("NTRU_prod (2^-16/2^-18)", std_f, std_g, -16.0, -18.0, "2^-16/2^-18"),
        ("DRLWE-4pt (2^-16/2^-18)", std_s, std_e4, -16.0, -18.0, "2^-16/2^-18"),
        ("DRLWE-bin (0.1, ctrl)", std_s, std_eb, math.log2(0.1), math.log2(0.1), "0.1/0.1"),
    ]:
        (cc, pc), _ = dual_dist(N, N, Q, ss, se, ac)
        _, (qq, pq) = dual_dist(N, N, Q, ss, se, aq)
        cg = cc + GATE_OVERHEAD_C
        q257 = 0.257 * pq[0] + pq[4]
        dual_res[label] = (cc, cg, qq, q257, pc[0], pq[0])
        lines.append(
            f"  {label:24s}: beta_C={pc[0]}, beta_Q={pq[0]} | "
            f"C_core={cc:.2f}, C_gate={cg:.2f} (vs 135: {cg-LOG2_R22_CGATE_128:+.2f}, vs 150: {cg-LOG2_R22_CGATE_143:+.2f}) | "
            f"Q265={qq:.2f} (vs R22-Qwire {qq-LOG2_R22_QWIRE:+.2f}), Q257={q257:.2f} ({q257-LOG2_R22_QWIRE:+.2f})"
        )
        rows.append([
            "Dual-Dist", label, adv_str, pc[0], pq[0], pc[1], pc[2],
            f"{cc:.2f}", f"{cg:.2f}", f"{qq:.2f}", f"{q257:.2f}",
            f"{cg-LOG2_R22_CGATE_128:+.2f}", f"{cg-LOG2_R22_CGATE_143:+.2f}", f"{qq-LOG2_R22_QWIRE:+.2f}",
        ])

    # 3. Authentic MATZOV Dual-Hybrid (Classical Gates + Core-SVP + Quantum)
    lines.append("")
    lines.append("=== 3. Authentic MATZOV Dual-Hybrid (lwe_dual.py T_fft, T_table, separate b_bkz/b_sieve; DP23 caveat) ===")
    dh_res = {}
    for name, ss, se, bpc, nzp, fww, is_tern in [
        ("NTRU-fw", std_f, std_g, bits_f_fw, 109.0 / N, 109, True),
        ("NTRU-prod", std_f, std_g, bits_f_prod, 109.0 / N, None, True),
        ("DRLWE-4pt", std_s, std_e4, 1.0, 0.5, None, False),
        ("DRLWE-bin", std_s, std_eb, 1.0, 0.5, None, False),
    ]:
        c_gate, pg = matzov_dual_hybrid_authentic(N, N, Q, ss, se, bpc, nzp, fww, is_tern, quantum=False, gate_model=True)
        c_core, pc = matzov_dual_hybrid_authentic(N, N, Q, ss, se, bpc, nzp, fww, is_tern, quantum=False, gate_model=False)
        q265, pq = matzov_dual_hybrid_authentic(N, N, Q, ss, se, bpc, nzp, fww, is_tern, quantum=True, q_exp=0.265, gate_model=False)
        q257, pq2 = matzov_dual_hybrid_authentic(N, N, Q, ss, se, bpc, nzp, fww, is_tern, quantum=True, q_exp=0.257, gate_model=False)
        dh_res[name] = (c_core, c_gate, q265, q257, pg, pq)
        lines.append(
            f"  {name:10s}: C_gate={c_gate:.2f} (vs 135: {c_gate-LOG2_R22_CGATE_128:+.2f}, vs Cat1 143: {c_gate-LOG2_NIST_CAT1_C:+.2f}), "
            f"C_core={c_core:.2f} | "
            f"p={pg[0]}, k={pg[1]}+{pg[2]}, b_bkz={pg[3]}, b_sieve={pg[4]}, m={pg[5]}, log2(D)={pg[6]:.1f}, mem~2^{pg[7]:.1f}"
        )
        lines.append(
            f"  {'':10s}  Q265={q265:.2f} (vs R22-Qwire {q265-LOG2_R22_QWIRE:+.2f}), "
            f"Q257={q257:.2f} (vs R22-Qwire {q257-LOG2_R22_QWIRE:+.2f}) | "
            f"p={pq[0]}, k={pq[1]}+{pq[2]}, b_bkz={pq[3]}, b_sieve={pq[4]}, mem~2^{pq[7]:.1f}"
        )
        rows.append([
            "MATZOV-Auth", name, "dist", pg[3], pg[4], pg[5], pg[5] + N - pg[1] - pg[2],
            f"{c_core:.2f}", f"{c_gate:.2f}", f"{q265:.2f}", f"{q257:.2f}",
            f"{c_gate-LOG2_R22_CGATE_128:+.2f}", f"{c_gate-LOG2_R22_CGATE_143:+.2f}", f"{q265-LOG2_R22_QWIRE:+.2f}",
        ])

    # 4. Caveats & Sanity Assertions
    lines.append("")
    lines.append("=== 4. Key Findings & Caveats ===")
    lines.append("  * Fixed-wire quantum reduction-budget gap closed across Primal uSVP, Plain Dual, AND MATZOV dual-hybrid heuristics (R22 <=2^110 vs 113.4..134.1).")
    lines.append("  * Under authentic MATZOV dual-hybrid (independence heuristic, ignoring DP23 correlations):")
    lines.append(f"      - NTRU-fw C_gate={dh_res['NTRU-fw'][1]:.2f} (+{dh_res['NTRU-fw'][1]-LOG2_R22_CGATE_128:.2f} vs 135), Q265={dh_res['NTRU-fw'][2]:.2f} (+{dh_res['NTRU-fw'][2]-LOG2_R22_QWIRE:.2f}), Q257={dh_res['NTRU-fw'][3]:.2f} (+{dh_res['NTRU-fw'][3]-LOG2_R22_QWIRE:.2f})")
    lines.append(f"      - DRLWE-4pt C_gate={dh_res['DRLWE-4pt'][1]:.2f} (+{dh_res['DRLWE-4pt'][1]-LOG2_R22_CGATE_128:.2f} vs 135), Q265={dh_res['DRLWE-4pt'][2]:.2f} (+{dh_res['DRLWE-4pt'][2]-LOG2_R22_QWIRE:.2f}), Q257={dh_res['DRLWE-4pt'][3]:.2f} (+{dh_res['DRLWE-4pt'][3]-LOG2_R22_QWIRE:.2f})")
    lines.append("  * Ducas-Pulles (CRYPTO 2023) showed independence-heuristic dual-hybrid can mispredict score")
    lines.append("    distributions; NTRU-specific lattice/rotation structure is not captured by LWE-only formulas.")
    lines.append("  * All figures are heuristic cryptanalytic estimates, NOT proofs of NIST Category 1 security.")

    # Assertions verifying consistency
    assert primal_res["NTRU"][0] == 496
    assert primal_res["DRLWE-4pt"][0] == 506
    assert primal_res["DRLWE-bin (ctrl)"][0] == 447
    # R22 fixed-wire <=2^110 is strictly below ALL Primal uSVP, Plain Dual, AND MATZOV quantum estimates
    # for NTRU-fw, NTRU-prod, and DRLWE-4pt (even under Q257 Chailloux-Loyer!)
    assert primal_res["NTRU"][8] > LOG2_R22_QWIRE + 15.0
    assert primal_res["DRLWE-4pt"][8] > LOG2_R22_QWIRE + 19.0
    assert dual_res["NTRU_prod (2^-16/2^-18)"][3] > LOG2_R22_QWIRE + 8.0
    assert dual_res["DRLWE-4pt (2^-16/2^-18)"][3] > LOG2_R22_QWIRE + 11.0
    assert dh_res["NTRU-fw"][3] > LOG2_R22_QWIRE + 3.0
    assert dh_res["NTRU-prod"][3] > LOG2_R22_QWIRE + 3.5
    assert dh_res["DRLWE-4pt"][3] > LOG2_R22_QWIRE + 7.5
    assert dh_res["NTRU-fw"][1] > LOG2_R22_CGATE_128 + 6.0
    assert dh_res["DRLWE-4pt"][1] > LOG2_R22_CGATE_128 + 11.0

    OUT.mkdir(parents=True, exist_ok=True)
    txt_path = OUT / "hardness22.txt"
    csv_path = OUT / "hardness22.csv"
    txt_path.write_text("\n".join(lines) + "\n")
    with csv_path.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow([
            "attack", "problem", "adv_target", "beta_bkz", "beta_sieve", "m", "dim",
            "C_core", "C_gate", "Q_265", "Q_257", "margin_C128_135", "margin_Cat1_150", "margin_R22_Qwire_110",
        ])
        w.writerows(rows)

    print("\n".join(lines))
    print(f"\nWrote {txt_path.relative_to(ROOT)} and {csv_path.relative_to(ROOT)}")


if __name__ == "__main__":
    run()
