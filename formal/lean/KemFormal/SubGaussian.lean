/-!
# Optimal Sub-Gaussian Coefficient-Dominance Proofs (Lemma 1)

Machine-checked in Lean 4 with zero `sorry` and zero custom axioms:
1. Uniform width-3 (`γ = 8/3`, KEM824 & KEM797): exact term-by-term Taylor coefficient dominance
   `2 * 3^(k-1) * k! <= (2k)!` for all `k >= 1`
   (equivalently `(2/3) * 4^k / (2k)! <= (4/3)^k / k!`).
2. Uniform width-4 (`γ = 5`, KEM875): exact factorial dominance `2^k * k! <= (2k)!` for all `k >= 0`
   (proving `cosh(x) <= exp(x^2/2)` term-by-term) plus the exact algebraic exponential identity
   `x^3 + y^3 + x + y = (x^2 + y^2) * (x + y)` when `x * y = 1` over any commutative ring `R`.
-/

namespace KemFormal

/-- Standard factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact integer equivalence of the width-3 sub-Gaussian Taylor dominance (`γ = 8/3`, Lemma 1(1)):
for all `k >= 1`, `2 * 3^(k-1) * k! <= (2k)!`, equivalently `(2/3) * 4^k / (2k)! <= (4/3)^k / k!`. -/
theorem width3_taylor_dominance : ∀ k : Nat, 1 ≤ k → 2 * 3 ^ (k - 1) * fact k ≤ fact (2 * k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have h_ih : 2 * 3 ^ r * fact (r + 1) ≤ fact (2 * (r + 1)) := ih (by omega)
      have h_sub : r + 1 + 1 - 1 = r + 1 := by omega
      have h_lhs : 2 * 3 ^ (r + 1) * fact (r + 1 + 1) = 3 * (r + 2) * (2 * 3 ^ r * fact (r + 1)) := by
        simp only [fact, Nat.pow_succ]
        grind
      have h_rhs : fact (2 * (r + 1 + 1)) = (2 * r + 4) * (2 * r + 3) * fact (2 * (r + 1)) := by
        have h1 : 2 * (r + 1 + 1) = (2 * (r + 1) + 1) + 1 := by omega
        rw [h1]
        simp only [fact]
        grind
      have h_step : 3 * (r + 2) ≤ (2 * r + 4) * (2 * r + 3) := by
        have : (2 * r + 4) * (2 * r + 3) = 2 * (r + 2) * (2 * r + 3) := by grind
        rw [this]
        have h2 : 3 ≤ 2 * (2 * r + 3) := by omega
        calc
          3 * (r + 2) ≤ (2 * (2 * r + 3)) * (r + 2) := Nat.mul_le_mul_right (r + 2) h2
          _ = 2 * (r + 2) * (2 * r + 3) := by grind
      rw [h_sub, h_lhs, h_rhs]
      exact Nat.mul_le_mul h_step h_ih

/-- Tightness at `k = 1` for width-3 (`γ = 8/3 = E[e^2]`): equality holds at `k = 1`. -/
theorem width3_taylor_tight_at_1 : 2 * 3 ^ 0 * fact 1 = fact (2 * 1) := by decide

/-- Exact factorial dominance for `cosh(x) <= exp(x^2/2)` (Lemma 1(2)):
for all `k : Nat`, `2^k * k! <= (2k)!`. -/
theorem width4_cosh_factorial_dominance : ∀ k : Nat, 2 ^ k * fact k ≤ fact (2 * k) := by
  intro k
  induction k with
  | zero => decide
  | succ m ih =>
    have h_lhs : 2 ^ (m + 1) * fact (m + 1) = (2 * m + 2) * (2 ^ m * fact m) := by
      simp only [fact, Nat.pow_succ]
      grind
    have h_rhs : fact (2 * (m + 1)) = (2 * m + 2) * (2 * m + 1) * fact (2 * m) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1]
      simp only [fact]
      grind
    have h_step : 2 * m + 2 ≤ (2 * m + 2) * (2 * m + 1) := by
      calc
        2 * m + 2 = (2 * m + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * m + 2) * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [h_lhs, h_rhs]
    exact Nat.mul_le_mul h_step ih

/-- Algebraic factorization behind `(cosh(3s) + cosh(s))/2 = cosh(2s)*cosh(s)` (Lemma 1(2)):
over any commutative ring `R`, for any `x, y : R` with `x * y = 1` (representing `e^s` and `e^{-s}`),
`x^3 + y^3 + x + y = (x^2 + y^2) * (x + y)`. -/
theorem width4_cosh_product_identity {R : Type u} [Lean.Grind.CommRing R]
    (x y : R) (hxy : x * y = 1) :
    x * x * x + y * y * y + x + y = (x * x + y * y) * (x + y) := by
  grind

end KemFormal
