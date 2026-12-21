/-!
# Generalized T-th-Moment Exponent Bound, Four-Lift Dominance, and Kraft List-Size Bound
# (Theorem 1, Appendix B, and Section 8 `decaps_full` Greedy-Prepend Preservation)

Machine-checked in Lean 4 with zero `sorry` and zero custom axioms.
-/

namespace KemFormal

-- ===========================================================================
-- 1. Theorem 1: Unconditional Joint T-th-Moment Quadratic Exponent Inequality
-- ===========================================================================

/-- Helper: every integer square is nonnegative. -/
theorem int_sq_nonneg (s : Int) : 0 ≤ s * s := by
  by_cases hs : 0 ≤ s
  · exact Int.mul_nonneg hs hs
  · have hneg : 0 ≤ -s := by omega
    have heq : (-s) * (-s) = s * s := by grind
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-- Denominator-cleared exact quadratic exponent inequality of Theorem 1:
for any moment order `T ≥ 1`, slope `A ≥ 0`, certified innovation slope `λ > 0` with
`λ ≥ (T + 1) * A`, sum `S = ∑_t u_t`, and quadratic energy `Q = ∑_t u_t^2`,
`A * Q - (2*A*S)^2 / (4*λ) ≥ (A / (T+1)) * ((T+1)*Q - S^2)`. -/
theorem moment_quadratic_exponent_bound
    (T A lam S Q : Int)
    (hA : 0 ≤ A)
    (h_lam : (T + 1) * A ≤ lam) :
    4 * lam * A * ((T + 1) * Q - S * S)
      ≤ (T + 1) * (4 * lam * A * Q - 4 * A * A * S * S) := by
  have h_diff :
      (T + 1) * (4 * lam * A * Q - 4 * A * A * S * S)
        - 4 * lam * A * ((T + 1) * Q - S * S)
      = 4 * A * (S * S) * (lam - (T + 1) * A) := by
    grind
  have h_nonneg1 : 0 ≤ 4 * A := by omega
  have h_nonneg2 : 0 ≤ S * S := int_sq_nonneg S
  have h_nonneg3 : 0 ≤ lam - (T + 1) * A := by omega
  have h_prod : 0 ≤ 4 * A * (S * S) * (lam - (T + 1) * A) :=
    Int.mul_nonneg (Int.mul_nonneg h_nonneg1 h_nonneg2) h_nonneg3
  omega

-- ===========================================================================
-- 2. Theorem 1: Pointwise Four-Lift Dominance over `{-3, -2, -1, 0, 1, 2, 3}`
-- ===========================================================================

/-- Sum of integer weights over a finite list of indices. -/
def sumWeights (w : Int → Int) : List Int → Int
  | [] => 0
  | x :: xs => w x + sumWeights w xs

/-- Removal helper: removing one occurrence of `a ∈ xs`. -/
def eraseFirst (a : Int) : List Int → List Int
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem sumWeights_eraseFirst (w : Int → Int) (a : Int) :
    ∀ xs : List Int, a ∈ xs → sumWeights w xs = w a + sumWeights w (eraseFirst a xs) := by
  intro xs ha
  induction xs with
  | nil => cases ha
  | cons x tl ih =>
    unfold eraseFirst
    by_cases hxa : x = a
    · subst hxa; simp [sumWeights]
    · simp only [hxa, ↓reduceIte, sumWeights]
      cases ha with
      | head => exact absurd rfl hxa
      | tail _ hmem =>
        have hrec := ih hmem
        omega

theorem mem_eraseFirst_of_ne {a b : Int} (hne : b ≠ a) :
    ∀ xs : List Int, b ∈ xs → b ∈ eraseFirst a xs := by
  intro xs hb
  induction xs with
  | nil => cases hb
  | cons x tl ih =>
    unfold eraseFirst
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      cases hb with
      | head => exact absurd hxa hne
      | tail _ hmem => exact hmem
    · simp only [hxa, ↓reduceIte]
      cases hb with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem sumWeights_nonneg (w : Int → Int) (hw : ∀ x, 0 ≤ w x) :
    ∀ xs : List Int, 0 ≤ sumWeights w xs := by
  intro xs
  induction xs with
  | nil => simp [sumWeights]
  | cons x tl ih =>
    simp only [sumWeights]
    have := hw x
    omega

/-- Pointwise four-lift dominance (Theorem 1 & Appendix B):
for any four pairwise distinct shifts `j0, j1, j2, j3 ∈ [-3, 3]` and any nonnegative
weight function `w`, `w j0 + w j1 + w j2 + w j3 ≤ ∑_{j=-3}^3 w j`. -/
theorem four_lift_dominance
    (w : Int → Int) (hw : ∀ x, 0 ≤ w x)
    (j0 j1 j2 j3 : Int)
    (h0 : j0 ∈ [-3, -2, -1, 0, 1, 2, 3])
    (h1 : j1 ∈ [-3, -2, -1, 0, 1, 2, 3])
    (h2 : j2 ∈ [-3, -2, -1, 0, 1, 2, 3])
    (h3 : j3 ∈ [-3, -2, -1, 0, 1, 2, 3])
    (h01 : j1 ≠ j0) (h02 : j2 ≠ j0) (h03 : j3 ≠ j0)
    (h12 : j2 ≠ j1) (h13 : j3 ≠ j1) (h23 : j3 ≠ j2) :
    w j0 + w j1 + w j2 + w j3 ≤ sumWeights w [-3, -2, -1, 0, 1, 2, 3] := by
  let U : List Int := [-3, -2, -1, 0, 1, 2, 3]
  have s0 : sumWeights w U = w j0 + sumWeights w (eraseFirst j0 U) :=
    sumWeights_eraseFirst w j0 U h0
  let U1 := eraseFirst j0 U
  have h1' : j1 ∈ U1 := mem_eraseFirst_of_ne h01 U h1
  have h2' : j2 ∈ U1 := mem_eraseFirst_of_ne h02 U h2
  have h3' : j3 ∈ U1 := mem_eraseFirst_of_ne h03 U h3
  have s1 : sumWeights w U1 = w j1 + sumWeights w (eraseFirst j1 U1) :=
    sumWeights_eraseFirst w j1 U1 h1'
  let U2 := eraseFirst j1 U1
  have h2'' : j2 ∈ U2 := mem_eraseFirst_of_ne h12 U1 h2'
  have h3'' : j3 ∈ U2 := mem_eraseFirst_of_ne h13 U1 h3'
  have s2 : sumWeights w U2 = w j2 + sumWeights w (eraseFirst j2 U2) :=
    sumWeights_eraseFirst w j2 U2 h2''
  let U3 := eraseFirst j2 U2
  have h3''' : j3 ∈ U3 := mem_eraseFirst_of_ne h23 U2 h3''
  have s3 : sumWeights w U3 = w j3 + sumWeights w (eraseFirst j3 U3) :=
    sumWeights_eraseFirst w j3 U3 h3'''
  have h_rem : 0 ≤ sumWeights w (eraseFirst j3 U3) := sumWeights_nonneg w hw _
  dsimp only [U, U1, U2, U3] at s0 s1 s2 s3 h_rem
  omega

-- ===========================================================================
-- 3. Kraft List-Size Bound & Greedy-Prepend Preservation (Section 8 `decaps_full`)
-- ===========================================================================

/-- Sum of integer-scaled leaf weights over a list of leaves. -/
def sumNat {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumNat w xs

theorem sumNat_ge_len_mul {α : Type} (w : α → Nat) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, K ≤ w x) → xs.length * K ≤ sumNat w xs := by
  intro xs hK
  induction xs with
  | nil => simp [sumNat]
  | cons x tl ih =>
    simp only [List.length_cons, sumNat, Nat.succ_mul]
    have hx : K ≤ w x := hK x (List.Mem.head _)
    have htl : tl.length * K ≤ sumNat w tl := ih (fun y hy => hK y (List.Mem.tail _ hy))
    omega

theorem sumNat_filter_add_compl {α : Type} (w : α → Nat) (p : α → Bool) :
    ∀ (xs : List α), sumNat w (xs.filter p) + sumNat w (xs.filter (fun x => !p x)) = sumNat w xs := by
  intro xs
  induction xs with
  | nil => simp [sumNat]
  | cons x tl ih =>
    cases hpx : p x <;> simp [List.filter, hpx, sumNat] <;> omega

theorem sumNat_pos_of_mem {α : Type} (w : α → Nat) :
    ∀ (xs : List α) (g : α), g ∈ xs → 1 ≤ w g → 1 ≤ sumNat w xs := by
  intro xs g hg hw
  induction xs with
  | nil => cases hg
  | cons x tl ih =>
    simp only [sumNat]
    cases hg with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-- Exact Kraft list-size bound (Theorem 1 & Appendix B):
with common positive scaling denominator `K ≥ 1` (representing `2^{-c(ℓ)/S} = w(ℓ) / (K * 2^B)`),
if `∑_{ℓ ∈ L} w(ℓ) ≤ K * 2^B` and every budgeted leaf `ℓ ∈ L_B` satisfies `w(ℓ) ≥ K`,
then `|L_B| ≤ 2^B`. -/
theorem kraft_list_size_bound {α : Type}
    (L : List α) (w : α → Nat) (inBudget : α → Bool) (K B : Nat)
    (hK : 1 ≤ K)
    (h_kraft : sumNat w L ≤ K * 2 ^ B)
    (h_bud : ∀ x ∈ L, inBudget x = true → K ≤ w x) :
    (L.filter inBudget).length ≤ 2 ^ B := by
  have h1 : (L.filter inBudget).length * K ≤ sumNat w (L.filter inBudget) :=
    sumNat_ge_len_mul w K (L.filter inBudget) (fun x hx => by
      have hm := List.mem_filter.mp hx
      exact h_bud x hm.1 hm.2)
  have h2 : sumNat w (L.filter inBudget) ≤ sumNat w L := by
    have := sumNat_filter_add_compl w inBudget L
    omega
  have h3 : (L.filter inBudget).length * K ≤ 2 ^ B * K := by
    rw [Nat.mul_comm (2 ^ B) K]
    omega
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-- Greedy-prepend list-size preservation (Section 8 `decaps_full`):
prepending a greedy candidate `g ∈ L` (with strictly positive tree weight `w(g) ≥ 1`)
to the `B`-budgeted enumeration `L_B = L.filter inBudget` ALWAYS preserves total distinct
candidate count `≤ 2^B`. -/
theorem greedy_prepend_preserves_list_bound {α : Type}
    (L : List α) (w : α → Nat) (inBudget : α → Bool) (K B : Nat) (g : α)
    (hK : 1 ≤ K)
    (hg_mem : g ∈ L)
    (hg_pos : 1 ≤ w g)
    (h_kraft : sumNat w L ≤ K * 2 ^ B)
    (h_bud : ∀ x ∈ L, inBudget x = true → K ≤ w x) :
    (if inBudget g then (L.filter inBudget).length else (L.filter inBudget).length + 1) ≤ 2 ^ B := by
  cases hgb : inBudget g with
  | true =>
    simp only [↓reduceIte]
    exact kraft_list_size_bound L w inBudget K B hK h_kraft h_bud
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hg_out : g ∈ L.filter (fun x => !inBudget x) :=
      List.mem_filter.mpr ⟨hg_mem, by simp [hgb]⟩
    have h_out_pos : 1 ≤ sumNat w (L.filter (fun x => !inBudget x)) :=
      sumNat_pos_of_mem w _ g hg_out hg_pos
    have h_split := sumNat_filter_add_compl w inBudget L
    have h_in_strict : sumNat w (L.filter inBudget) < K * 2 ^ B := by omega
    have h1 : (L.filter inBudget).length * K ≤ sumNat w (L.filter inBudget) :=
      sumNat_ge_len_mul w K (L.filter inBudget) (fun x hx => by
        have hm := List.mem_filter.mp hx
        exact h_bud x hm.1 hm.2)
    have h_lt : (L.filter inBudget).length * K < 2 ^ B * K := by
      rw [Nat.mul_comm (2 ^ B) K]; omega
    have h_len_lt : (L.filter inBudget).length < 2 ^ B :=
      Nat.lt_of_mul_lt_mul_right h_lt
    omega

end KemFormal
