"""R24 Concrete Lattice Hardness Evaluation (Primal uSVP, Plain Dual, Authentic MATZOV Dual-Hybrid)
for KEM824 (Primary), KEM875 (Prime-NTT), KEM797 (Sub-800B), plus KEM897 baseline & negative controls.
Self-contained inside work-r24/checks/ using matzov_engine.py.
"""
import csv
import json
import math
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import matzov_engine as h
import family_params as fp


def eval_instance(label: str, n: int, q: int, sf: float, sg: float, bpc: float,
                  p_nz: float, wt, is_ternary: bool, is_ntru: bool, budget_cl: float = 135.0, budget_q: float = 110.0):
    b_p, _, _ = h.primal_usvp(n, n, q, sf, sg)
    p_core = 0.292 * b_p
    p_gate = 0.292 * b_p + 16.4
    p_q265 = 0.265 * b_p
    p_q257 = 0.257 * b_p

    # Authentic MATZOV Dual-Hybrid
    m_core, _ = h.matzov_dual_hybrid_authentic(n, n, q, sf, sg, bpc, p_nz, wt, is_ternary, quantum=False, gate_model=False)
    m_gate, _ = h.matzov_dual_hybrid_authentic(n, n, q, sf, sg, bpc, p_nz, wt, is_ternary, quantum=False, gate_model=True)
    m_q265, _ = h.matzov_dual_hybrid_authentic(n, n, q, sf, sg, bpc, p_nz, wt, is_ternary, quantum=True, q_exp=0.265, gate_model=False)
    m_q257, _ = h.matzov_dual_hybrid_authentic(n, n, q, sf, sg, bpc, p_nz, wt, is_ternary, quantum=True, q_exp=0.257, gate_model=False)

    return {
        "instance": label,
        "q": q,
        "primal_beta": b_p,
        "primal_C_core": round(p_core, 2),
        "primal_C_gate": round(p_gate, 2),
        "primal_Q265": round(p_q265, 2),
        "primal_Q257": round(p_q257, 2),
        "matzov_C_core": round(m_core, 2),
        "matzov_C_gate": round(m_gate, 2),
        "matzov_Q265": round(m_q265, 2),
        "matzov_Q257": round(m_q257, 2),
        "margin_vs_135": round(m_gate - budget_cl, 2),
        "margin_vs_143": round(m_gate - 143.0, 2),
        "margin_vs_110": round(m_q257 - budget_q, 2),
    }


def main():
    n = 512
    specs = []
    # R23 profiles
    for name, p in fp.PROFILES.items():
        q = p["q"]
        wf, wg1, wg2 = p["wf"], p["wg1"], p["wg2"]
        wg_norm = wg1 + 4 * wg2
        sf = math.sqrt(wf / n)
        sg = math.sqrt(wg_norm / n)
        bpc = (h.log2_binom(n, wf) + wf) / n
        lwe_var = (2.0 / 3.0) if p["cell_width"] == 3 else 1.25
        lwe_tag = "DRLWE-3pt" if p["cell_width"] == 3 else "DRLWE-4pt"
        specs.append((f"{name} NTRU-fw", q, sf, sg, bpc, wf / n, wf, True, True))
        specs.append((f"{name} {lwe_tag}", q, 0.5, math.sqrt(lwe_var), 1.0, 0.5, None, False, False))

    # Baseline KEM897 & Negative control
    bpc897 = (h.log2_binom(n, 109) + 109) / n
    specs.append(("KEM897 (R22) NTRU-fw", 257, math.sqrt(109 / n), math.sqrt(635 / n), bpc897, 109 / n, 109, True, True))
    specs.append(("KEM897 (R22) DRLWE-4pt", 257, 0.5, math.sqrt(1.25), 1.0, 0.5, None, False, False))
    specs.append(("NegCtrl DRLWE-bin (q=257)", 257, 0.5, 0.5, 1.0, 0.5, None, False, False))

    rows = []
    lines = [
        "R24 Concrete Lattice Hardness Evaluation (Primal uSVP & Authentic MATZOV Dual-Hybrid)",
        "=" * 94,
        f"{'Instance':28s} | {'q':>3s} | {'beta':>4s} {'P_gate':>6s} | {'M_core':>6s} {'M_gate':>6s} {'vs143':>6s} | {'Q265':>6s} {'Q257':>6s} {'vs110':>6s}",
        "-" * 94,
    ]
    for s in specs:
        r = eval_instance(s[0], n, *s[1:])
        rows.append(r)
        lines.append(
            f"{r['instance']:28s} | {r['q']:3d} | {r['primal_beta']:4d} {r['primal_C_gate']:6.2f} | "
            f"{r['matzov_C_core']:6.2f} {r['matzov_C_gate']:6.2f} {r['margin_vs_143']:+6.2f} | "
            f"{r['matzov_Q265']:6.2f} {r['matzov_Q257']:6.2f} {r['margin_vs_110']:+6.2f}"
        )
    text = "\n".join(lines) + "\n"
    print(text)
    (BASE.parent / "results" / "hardness24.txt").write_text(text)
    (BASE.parent / "results" / "hardness24.json").write_text(json.dumps(rows, indent=2) + "\n")
    with (BASE.parent / "results" / "hardness24.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
