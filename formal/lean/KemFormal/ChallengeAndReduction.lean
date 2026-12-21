/-!
# Exact Challenge Embedding Bijections (Lemma 2), Projected-Evolution Induction (Lemma 5),
# and 7-Hop IND-CCA2 Game-Hopping Triangle Inequality (Section 6)

Machine-checked in Lean 4 with zero `sorry` and zero custom axioms.
-/

namespace KemFormal

-- ===========================================================================
-- 1. Lemma 2: Exact Width-3 & Width-4 Row-Signed Challenge Embedding Bijections
-- ===========================================================================

/-- Width-3 cell embedding map (KEM824 `A=43, q=129` and KEM797 `A=37, q=111`):
for every `j < A` and `e ∈ {-1, 0, +1}`, `a = 3*j + 1 - e` lies in `[0, 3*A - 1]` and
maps back to `j` via `a / 3`. -/
theorem width3_embedding_exact (A j : Nat) (e : Int)
    (hj : j < A) (he : e = -1 ∨ e = 0 ∨ e = 1) :
    let a : Int := 3 * (j : Int) + 1 - e
    0 ≤ a ∧ a < 3 * (A : Int) ∧ a / 3 = (j : Int) := by
  rcases he with rfl | rfl | rfl <;> grind

/-- Width-3 embedding is injective on `[0, A-1] × {-1, 0, +1}`. -/
theorem width3_embedding_injective (j1 j2 : Nat) (e1 e2 : Int)
    (he1 : e1 = -1 ∨ e1 = 0 ∨ e1 = 1) (he2 : e2 = -1 ∨ e2 = 0 ∨ e2 = 1)
    (heq : 3 * (j1 : Int) + 1 - e1 = 3 * (j2 : Int) + 1 - e2) :
    j1 = j2 ∧ e1 = e2 := by
  rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl <;> omega

/-- Width-3 embedding is surjective onto `[0, 3*A - 1]`. -/
theorem width3_embedding_surjective (A a : Nat) (ha : a < 3 * A) :
    ∃ j : Nat, ∃ e : Int, j < A ∧ (e = -1 ∨ e = 0 ∨ e = 1) ∧ 3 * (j : Int) + 1 - e = (a : Int) := by
  refine ⟨a / 3, 1 - ((a % 3 : Nat) : Int), by omega, ?_, ?_⟩
  · have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]
  · omega

/-- Width-4 cell left endpoint `l_0(j)` for KEM875 (`q = 193`, discarded residue `4`). -/
def w4Left (j : Nat) : Int := if j = 0 then 0 else 5 + 4 * ((j : Int) - 1)

/-- Width-4 row-signed endpoint `v*(j, σ)` from Lemma 2(2):
`r_0(j) = l_0(j) + 3` if `σ = +1` (`sNeg = false`), and `l_0(j)` if `σ = -1` (`sNeg = true`). -/
def w4Endpoint (j : Nat) (sNeg : Bool) : Int :=
  if sNeg then w4Left j else w4Left j + 3

/-- Width-4 cell label decoder for accepted residue `a ∈ [0, 192] \ {4}`. -/
def w4Cell (a : Int) : Int := if a < 4 then 0 else 1 + (a - 5) / 4

/-- Width-4 row-signed challenge embedding (Lemma 2(2), KEM875 `q = 193, A = 48`):
for EVERY `j < 48`, `e ∈ {0, 1, 2, 3}`, and sign `σ ∈ {±1}`,
`a = v*(j, σ) - σ * e` lies in `[0, 192]`, NEVER equals the discarded residue `4`,
and decodes back to cell `j`. -/
theorem width4_row_signed_embedding_exact (j : Nat) (e : Int) (sNeg : Bool)
    (hj : j < 48) (he : 0 ≤ e ∧ e ≤ 3) :
    let σ : Int := if sNeg then -1 else 1
    let a : Int := w4Endpoint j sNeg - σ * e
    0 ≤ a ∧ a < 193 ∧ a ≠ 4 ∧ w4Cell a = (j : Int) := by
  unfold w4Endpoint w4Left w4Cell
  cases sNeg <;> by_cases hj0 : j = 0 <;> simp only [hj0, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Width-4 row-signed embedding is injective for each fixed row sign `σ ∈ {±1}`. -/
theorem width4_row_signed_embedding_injective (sNeg : Bool) (j1 j2 : Nat) (e1 e2 : Int)
    (hj1 : j1 < 48) (hj2 : j2 < 48) (he1 : 0 ≤ e1 ∧ e1 ≤ 3) (he2 : 0 ≤ e2 ∧ e2 ≤ 3)
    (heq : w4Endpoint j1 sNeg - (if sNeg then -1 else 1) * e1
         = w4Endpoint j2 sNeg - (if sNeg then -1 else 1) * e2) :
    j1 = j2 ∧ e1 = e2 := by
  unfold w4Endpoint w4Left at heq
  cases sNeg <;> by_cases h1 : j1 = 0 <;> by_cases h2 : j2 = 0 <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega

/-- Width-4 row-signed embedding is surjective onto `[0, 192] \ {4}` for each fixed sign `σ`. -/
theorem width4_row_signed_embedding_surjective (sNeg : Bool) (a : Nat)
    (ha : a < 193) (hne4 : a ≠ 4) :
    ∃ j : Nat, ∃ e : Int, j < 48 ∧ (0 ≤ e ∧ e ≤ 3) ∧
      w4Endpoint j sNeg - (if sNeg then -1 else 1) * e = (a : Int) := by
  by_cases ha4 : a < 4
  · refine ⟨0, if sNeg then (a : Int) else 3 - (a : Int), by omega, ?_, ?_⟩
    · cases sNeg <;> simp <;> omega
    · cases sNeg <;> simp [w4Endpoint, w4Left] <;> omega
  · have ha5 : 5 ≤ a := by omega
    let j : Nat := 1 + (a - 5) / 4
    let r : Nat := (a - 5) % 4
    refine ⟨j, if sNeg then (r : Int) else 3 - (r : Int), by omega, ?_, ?_⟩
    · cases sNeg <;> simp <;> omega
    · cases sNeg <;> simp [w4Endpoint, w4Left, j, r] <;> omega

-- ===========================================================================
-- 2. Lemma 5: State-Dependent Projected-Evolution Induction
-- ===========================================================================

/-- Prefix sum `∑_{i < n} f i`. -/
def sumPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

theorem projected_evolution_leakage_induction
    (h θ : Nat → Int)
    (h0 : h 0 = 0)
    (hstep : ∀ i, h (i + 1) ≤ h i + θ i) :
    ∀ T : Nat, h T ≤ sumPrefix θ T := by
  intro T
  induction T with
  | zero => simp [sumPrefix, h0]
  | succ k ih =>
    simp only [sumPrefix]
    have hs := hstep k
    omega

/-- Exact telescoping recurrence of Lemma 5:
if `d_0 = 0` and `d_{i+1} ≤ d_i + α_i + 2 * η_i * h_i + ν_i` where `h_i ≤ H_i`,
then `d_T ≤ ∑_{i<T} (α_i + 2 * η_i * H_i + ν_i)`. -/
theorem projected_evolution_error_induction
    (d α η h H ν : Nat → Int)
    (hd0 : d 0 = 0)
    (hη_nonneg : ∀ i, 0 ≤ η i)
    (hh_le : ∀ i, h i ≤ H i)
    (hstep : ∀ i, d (i + 1) ≤ d i + α i + 2 * η i * h i + ν i) :
    ∀ T : Nat, d T ≤ sumPrefix (fun i => α i + 2 * η i * H i + ν i) T := by
  intro T
  induction T with
  | zero => simp [sumPrefix, hd0]
  | succ k ih =>
    simp only [sumPrefix]
    have hs := hstep k
    have hmul : η k * h k ≤ η k * H k := Int.mul_le_mul_of_nonneg_left (hh_le k) (hη_nonneg k)
    have h2mul : 2 * η k * h k ≤ 2 * η k * H k := by grind
    omega

/-- Uniform-`θ` specialization used in `G_{1.75} → G_2` (Section 6):
`2 * ∑_{i < n} i = n * (n - 1)`. -/
theorem sumPrefix_linear_identity :
    ∀ n : Nat, 2 * sumPrefix (fun i => (i : Int)) n = (n : Int) * ((n : Int) - 1) := by
  intro n
  induction n with
  | zero => simp [sumPrefix]
  | succ k ih =>
    simp only [sumPrefix]
    grind

-- ===========================================================================
-- 3. Section 6: Exact 7-Hop IND-CCA2 Triangle Inequality
-- ===========================================================================

/-- Integer absolute value `iabs x = |x|`. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- Exact integer-scaled triangle inequality for the 7-hop IND-CCA2 reduction
`G_0 → G_1 ≡ G_{1.5} → G_{1.75} → G_2 → G_2^PRF → G_3 → G_{3.5} → G_4`. -/
theorem seven_hop_cca2_triangle
    (Δ0 Δ1 Δ15 Δ175 Δ2 Δ2p Δ3 Δ35 Δ4 : Int)
    (b01 bcoll bomit DN_acc DL Adv_PRF eta_mark eta_empty : Int)
    (h01 : iabs (Δ0 - Δ1) ≤ b01)
    (h115 : Δ1 = Δ15)
    (h15175 : iabs (Δ15 - Δ175) ≤ bcoll)
    (h1752 : iabs (Δ175 - Δ2) ≤ bomit)
    (h22p : iabs (Δ2 - Δ2p) ≤ 2 * Adv_PRF)
    (h2p3 : iabs (Δ2p - Δ3) ≤ 2 * DN_acc)
    (h335 : iabs (Δ3 - Δ35) ≤ 2 * eta_mark)
    (h354 : iabs (Δ35 - Δ4) ≤ 2 * DL)
    (h4 : iabs Δ4 ≤ 2 * eta_empty) :
    iabs Δ0 ≤ 2 * DN_acc + 2 * DL + 2 * Adv_PRF + (b01 + bcoll + bomit + 2 * eta_mark + 2 * eta_empty) := by
  subst h115
  unfold iabs at *
  grind

end KemFormal
