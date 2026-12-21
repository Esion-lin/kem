/-!
# Algebraic Decoder-State Congruences, Exact Reconstruction, Lagrange Spectral Identity,
# and Dihedral Negacyclic Orientation Inverse (Theorem 2 & Appendices A–B)

Machine-checked in Lean 4 with zero `sorry` and zero custom axioms.
Works over ANY commutative ring `R` (`[Lean.Grind.CommRing R]`), instantiating in
particular to `R = Z[X]/(X^512 + 1)` and to spectral evaluations at `ζ^512 = -1`.
-/

namespace KemFormal

section CommRingTheorems

variable {R : Type u} [Lean.Grind.CommRing R]

/-- Exact congruence modulo `m` in any commutative ring `R`. -/
def CongMod (m a b : R) : Prop := ∃ k : R, a - b = m * k

/-- From `f * h ≡ g (mod q)`, `g * F' - f * G' = q`, and `f ∈ R_q^×` (`f * finv ≡ 1 (mod q)`),
we obtain `F' * h ≡ G' (mod q)` and hence `F * h ≡ G (mod 2q)` where `F = 2F', G = 2G'`. -/
theorem ntru_completion_mod_D
    (q f g h finv F' G' : R)
    (h_fh : CongMod q (f * h) g)
    (h_inv : CongMod q (f * finv) 1)
    (h_comp : g * F' - f * G' = q) :
    CongMod (2 * q) ((2 * F') * h) (2 * G') := by
  rcases h_fh with ⟨k1, hk1⟩
  rcases h_inv with ⟨k2, hk2⟩
  refine ⟨finv * (F' * k1 + 1) - k2 * (F' * h - G'), ?_⟩
  grind

/-- Layer-1 integer state congruence (Theorem 2):
for `D = 2q`, `Y = 2S - J`, `f*h ≡ g (mod q)`, and `Z ≡ 2*h*S + e (mod D)`,
we have `f*Z - g*J ≡ g*Y + f*e (mod D)`. -/
theorem layer1_congruence
    (q f g h S J e Z : R)
    (h_fh : CongMod q (f * h) g)
    (h_Z : CongMod (2 * q) Z (2 * (h * S) + e)) :
    CongMod (2 * q) (f * Z - g * J) (g * (2 * S - J) + f * e) := by
  rcases h_fh with ⟨k1, hk1⟩
  rcases h_Z with ⟨k2, hk2⟩
  refine ⟨f * k2 + S * k1, ?_⟩
  grind

/-- Layer-2 integer state congruence (Theorem 2):
for `D = 2q`, `2D = 4q`, `F = 2F'`, `G = 2G'`, `F*h ≡ G (mod D)`, and `Z ≡ 2*h*S + e (mod D)`,
we have `F*Z - G*J ≡ G*(2S - J) + F*e (mod 2D)`. -/
theorem layer2_congruence
    (q F' G' h S J e Z : R)
    (h_Fh : CongMod (2 * q) ((2 * F') * h) (2 * G'))
    (h_Z : CongMod (2 * q) Z (2 * (h * S) + e)) :
    let D := 2 * q
    let F := 2 * F'
    let G := 2 * G'
    CongMod (2 * D) (F * Z - G * J) (G * (2 * S - J) + F * e) := by
  intro D F G
  rcases h_Fh with ⟨k1, hk1⟩
  rcases h_Z with ⟨k2, hk2⟩
  refine ⟨F' * k2 + S * k1, ?_⟩
  grind

/-- Layer-2 projected integer state `t = Q0*v - w*u = A_L2*Y + B_L2*e` congruence mod `2*D*Q0` (Theorem 2). -/
theorem layer2_projected_congruence
    (D Q0 f g F G w Y e v0 : R)
    (h_v0 : CongMod (2 * D) v0 (G * Y + F * e)) :
    let u := g * Y + f * e
    let A_L2 := Q0 * G - w * g
    let B_L2 := Q0 * F - w * f
    CongMod (Q0 * (2 * D)) (Q0 * v0 - w * u) (A_L2 * Y + B_L2 * e) := by
  intro u A_L2 B_L2
  rcases h_v0 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  grind

/-- Exact reconstruction identity (Theorem 2):
given `g*F - f*G = D`, `u = g*Y + f*e`, `v = G*Y + F*e`, we have `F*u - f*v = D*Y`. -/
theorem exact_reconstruction (D f g F G Y e : R) (h_comp : g * F - f * G = D) :
    F * (g * Y + f * e) - f * (G * Y + F * e) = D * Y := by
  grind

/-- Exact projection determinant cancellation (Theorem 2 & Appendix B):
for `A_L2 = Q0*G - w*g` and `B_L2 = Q0*F - w*f`, `g*B_L2 - f*A_L2 = Q0*(g*F - f*G)`. -/
theorem ntru_projection_determinant (Q0 f g F G w : R) :
    g * (Q0 * F - w * f) - f * (Q0 * G - w * g) = Q0 * (g * F - f * G) := by
  grind

/-- Weighted complex Lagrange spectral identity over ANY commutative ring `R` (Appendix B):
`(|g|^2 + γ|f|^2)(|A|^2 + γ|B|^2) - |g*conj(A) + γ*f*conj(B)|^2 = γ * |g*B - f*A|^2`. -/
theorem lagrange_spectral_identity (γ gr gi fr fi ar ai br bi : R) :
    let ng := gr * gr + gi * gi
    let nf := fr * fr + fi * fi
    let na := ar * ar + ai * ai
    let nb := br * br + bi * bi
    let cr := (gr * ar + gi * ai) + γ * (fr * br + fi * bi)
    let ci := (gi * ar - gr * ai) + γ * (fi * br - fr * bi)
    let dr := (gr * br - gi * bi) - (fr * ar - fi * ai)
    let di := (gr * bi + gi * br) - (fr * ai + fi * ar)
    (ng + γ * nf) * (na + γ * nb) - (cr * cr + ci * ci) = γ * (dr * dr + di * di) := by
  grind

/-- Denominator-cleared rational Lagrange spectral identity for `γ = γ_n / γ_d` over ANY `R`. -/
theorem lagrange_spectral_identity_rational (γd γn gr gi fr fi ar ai br bi : R) :
    let ng := gr * gr + gi * gi
    let nf := fr * fr + fi * fi
    let na := ar * ar + ai * ai
    let nb := br * br + bi * bi
    let cr := γd * (gr * ar + gi * ai) + γn * (fr * br + fi * bi)
    let ci := γd * (gi * ar - gr * ai) + γn * (fi * br - fr * bi)
    let dr := (gr * br - gi * bi) - (fr * ar - fi * ai)
    let di := (gr * bi + gi * br) - (fr * ai + fi * ar)
    (γd * ng + γn * nf) * (γd * na + γn * nb) - (cr * cr + ci * ci)
      = γd * γn * (dr * dr + di * di) := by
  grind

end CommRingTheorems

-- ===========================================================================
-- 3. Dihedral Negacyclic Orientation Action & Exact Inverse (Appendix A)
-- ===========================================================================

/-- Antiperiodic index evaluation `antiEval v r`: wraps `r mod 1024`, negating if `r mod 1024 >= 512`. -/
def antiEval (v : Nat → Int) (r : Int) : Int :=
  let m := (r % 1024 + 1024) % 1024
  if m < 512 then v m.toNat else -v (m - 512).toNat

/-- Forward orientation signed permutation `T_{a, eNeg, sNeg}` from Appendix A. -/
def orientT (a : Nat) (eNeg sNeg : Bool) (v : Nat → Int) (i : Nat) : Int :=
  let sgn : Int := if sNeg then -1 else 1
  let raw : Int := if eNeg then (a : Int) + 511 - (i : Int) else (a : Int) + (i : Int)
  sgn * antiEval v raw

/-- Inverse orientation signed permutation `T_{a, eNeg, sNeg}^{-1}` from Appendix A. -/
def orientTInv (a : Nat) (eNeg sNeg : Bool) (d : Nat → Int) (i : Nat) : Int :=
  let sgn : Int := if sNeg then -1 else 1
  let raw : Int := if eNeg then (a : Int) + 511 - (i : Int) else (i : Int) - (a : Int)
  sgn * antiEval d raw

/-- Exact left-inverse theorem for the dihedral negacyclic orientation map `T_dir` (Appendix A):
for every `a < 512`, `e ∈ {±1}`, `σ ∈ {±1}`, `v : Nat → Int`, and `i < 512`,
`T_dir^{-1}(T_dir(v))_i = v_i`. -/
theorem orientation_inverse_exact (a : Nat) (ha : a < 512) (eNeg sNeg : Bool)
    (v : Nat → Int) (i : Nat) (hi : i < 512) :
    orientTInv a eNeg sNeg (orientT a eNeg sNeg v) i = v i := by
  unfold orientTInv orientT antiEval
  cases eNeg <;> cases sNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

end KemFormal
