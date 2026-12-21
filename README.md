# Certified List Decoding for Compact Lattice KEMs (`KEM824`, `KEM875`, `KEM797`)

Companion code and reproducible verification artifact repository for *Certified List Decoding for Compact Lattice KEMs: Per-Key Correlated-Noise Correctness and Sub-800-Byte Constructions*.

## Parameter Sets & Verified Results

| Profile | $q$ | Wire $\pk + \ct$ | Certified `decaps_full` DFR | KeyGen $\hat\alpha_{\mathrm{tot}}$ (500 trials, 95% CI) | MATZOV ($\log_2$ gates) | Zero-QRAM 6× Std+qPRF | Cached Enc | `ct_decaps_fixed` / `decaps_full` (med) |
|---|---|---|---|---|---|---|---|---|
| **`KEM824`** (Primary) | $129=3\cdot 43$ | $448+376=\mathbf{824\text{ B}}$ | $<2^{-200.27}$ | $88.00\%$ `[84.82, 90.72]` | `145.31 / 154.29` | $<2^{109.80}$ | `14.8 µs` | `78.8 µs` / `77.7 µs` |
| **`KEM875`** (Prime-NTT) | $193$ | $485+390=\mathbf{875\text{ B}}$ | $<2^{-200.61}$ | $88.80\%$ `[85.70, 91.43]` | `150.31 / 152.22` | $<2^{109.63}$ | `144.8 µs`\* | `78.5 µs` / `77.4 µs` |
| **`KEM797`** (Sub-800B) | $111=3\cdot 37$ | $434+363=\mathbf{797\text{ B}}$ | $<2^{-200.57}$ | $71.80\%$ `[67.63, 75.71]` | `143.06 / 156.95` | $<2^{109.78}$ | `14.8 µs` | `78.4 µs` / `78.0 µs` |

\*`KEM875` variable-retry wrapper (15.27 avg proposals; single fixed-work proposal 95%-cropped Dudect mean `14.0 µs`).

**Strict Separation of Decapsulation Guarantees:**
- **`ct_decaps_fixed`**: Fixed-work constant-time Babai/greedy path (Clang 21 ARM64 assembly inspected: 0 hardware divisions, 0 secret branches, 0 secret-indexed loads; 6/6 controlled Dudect tests passing with $|t_{\mathrm{crop95}}|\in[0.28,2.10]\ll 4.5$; `60,000/60,000` empirical zero misses across 15 fresh keys, one-sided 95% UB $1.50\times 10^{-4}$/profile). Does **not** by itself carry the formal $2^{-200}$ DFR proof.
- **`decaps_full`**: Runs `ct_decaps_fixed` first and invokes the rare variable-work band-ordered list fallback only on fast-path failure + energy-filter pass, guaranteeing per-key DFR $<2^{-200}$ (0/60,000 fallbacks observed across 20,000 honest ciphertexts/profile).

## Repository Layout

```text
.
├── Makefile                    # Reproducible verification, native build, and benchmark targets
├── SHA256SUMS                  # SHA-256 manifest of all release sources and verified snapshots
├── src/
│   ├── ct_kem24.hpp            # Accelerated constant-time C++17+NEON KEM engine
│   ├── prices10.inc            # Verified eleventh-moment exact integer cost table
│   └── arm_shim/immintrin.h    # ARM64 shim for unmodified END-512 C reference
├── bench/
│   ├── bench_kem24.cpp         # Round-trip, 15-key export, controlled Dudect & OpenSSL ML-KEM-512 harness
│   ├── eval_large24.cpp        # 500-trial KeyGen acceptance & 20,000-CT/profile fixed vs full evaluator
│   ├── bench_end512.c          # Official END-512 C reference benchmark harness
│   └── bench_fcl512.c          # Official FCL-ML-KEM-512 C reference benchmark harness
├── verify/
│   ├── family_params.py        # Sub-Gaussian proofs, CRT splitting, orbit wire bounds, directed rational DFR < 2^-200
│   ├── dfr_cert24.py           # Strictly zero-float pure-Python exact-integer 15-key DFR auditor
│   ├── stateless24.py          # Clean-WOW Sandwich regression, executed {NOT,CNOT,Toffoli} netlists, <2^110 budgets
│   ├── hardness24.py           # Primal uSVP + MATZOV dual-hybrid hardness estimators
│   ├── matzov_engine.py        # Self-contained MATZOV dual-hybrid cost engine
│   └── certificate10.py        # 7^11 exact-integer eleventh-moment table verifier
├── formal/
│   ├── lean/                   # Lean 4.37.1 machine-checked proofs (44 theorems, 0 sorry, 0 custom axioms)
│   │   ├── KemFormal/AlgebraicStates.lean       # Layer-1/2 congruences, reconstruction, Lagrange identity, orientation inverse
│   │   ├── KemFormal/SubGaussian.lean           # Lemma 1 width-3 (gamma=8/3) & width-4 (gamma=5) Taylor dominance
│   │   ├── KemFormal/MomentAndKraft.lean        # Theorem 1 T-th-moment quadratic bound, 4-lift dominance, Kraft + greedy bound
│   │   ├── KemFormal/ChallengeAndReduction.lean # Lemma 2 bijections, Lemma 5 projected evolution, 7-hop CCA2 triangle
│   │   └── KemFormal/ParameterCertificates.lean # Kernel-checked wire, Prop 1, Lemma 3, Theorem 2 DFR < 2^-200, 128-bit bounds
│   └── smt/
│       └── verify_ct_primitives.py              # Z3 5.5.0 SMT proofs (71/71 UNSAT) for all CT hot-path kernels in ct_kem24.hpp
├── results/
│   ├── keys_dump24.json        # 15 audited accepted keys (5/profile, 30 full 512x512 predictors)
│   ├── formal_lean24.txt       # Deterministic Lean 4.37.1 axiom-audit report (44/44 theorems, 0 sorryAx)
│   ├── formal_smt24.txt        # Deterministic Z3 5.5.0 SMT proof report (71/71 UNSAT)
│   ├── claims24.csv            # Machine-readable claim summary (18/18 PASS)
│   └── *.{txt,json,csv}        # Saved deterministic Python reports and Apple M5 Pro benchmark snapshots
└── third_party/
    └── end_ref/                # Unmodified official END-512 & FCL-ML-KEM-512 C references
```

## Reproducing All Results

Prerequisites: Python 3.9+, C++17 compiler (`clang++` / `g++`), GMP (`libgmp`, `libgmpxx`), and OpenSSL 3 (`libcrypto`). On macOS with Homebrew, the `Makefile` automatically picks up `$(HOMEBREW)/include` and `$(HOMEBREW)/opt/openssl@3`.

```bash
# 1. Verify SHA-256 release integrity first
make check-hashes

# 2. Deterministically regenerate all Python proofs and exact-integer certificates (byte-identical to results/)
make verify

# 3. Run machine-checked formal verification (Lean 4.37.1 44 theorems + Z3 5.5.0 71 SMT proofs)
make formal

# 4. Compile and run fresh live native benchmarks and 60,000-CT evaluation into build/
make native eval_large bench_baselines
```
