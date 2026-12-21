/-!
# Kernel-Checked Exact Parameter, Wire-Size, Unit-Density, Predicate-Agreement,
# Directed Rational DFR (< 2^-200), and 128-Bit Overflow Certificates
# (Proposition 1, Lemma 3, and Theorem 2)

Every numerical certificate below is proved directly in Lean 4's trusted kernel using
exact unbounded integer arithmetic (zero floating point, zero `sorry`, zero custom axioms).
-/

set_option exponentiation.threshold 10000

namespace KemFormal

-- ===========================================================================
-- 1. Exact Ciphertext Body Byte Minimality (Theorem 2)
-- ===========================================================================

/-- KEM824 (`A = 43`): `2^(8*347) ≤ 43^512 < 2^(8*348)` => exact minimum 348 B body (+ 28 B `r` = 376 B). -/
theorem kem824_body_exact : 2 ^ (8 * 347) ≤ 43 ^ 512 ∧ 43 ^ 512 < 2 ^ (8 * 348) := by decide

/-- KEM875 (`A = 48`): `2^(8*357) ≤ 48^512 < 2^(8*358)` => exact minimum 358 B body (+ 32 B `r` = 390 B). -/
theorem kem875_body_exact : 2 ^ (8 * 357) ≤ 48 ^ 512 ∧ 48 ^ 512 < 2 ^ (8 * 358) := by decide

/-- KEM797 (`A = 37`): `2^(8*333) ≤ 37^512 < 2^(8*334)` => exact minimum 334 B body (+ 29 B `r` = 363 B). -/
theorem kem797_body_exact : 2 ^ (8 * 333) ≤ 37 ^ 512 ∧ 37 ^ 512 < 2 ^ (8 * 334) := by decide

-- ===========================================================================
-- 2. Proposition 1: Ring Splitting & Directed Non-Unit Density Bounds
-- ===========================================================================

/-- `q = 129 = 3 * 43`: `2*3^{-256} + 2*43^{-256} < 1439 * 10^{-125}`. -/
theorem prop1_nonunit_129 :
    (2 * 43 ^ 256 + 2 * 3 ^ 256) * 10 ^ 125 < 1439 * (3 ^ 256 * 43 ^ 256) := by decide

/-- `q = 193`: `32 * 193^{-16} < 8635 * 10^{-39}`. -/
theorem prop1_nonunit_193 :
    32 * 10 ^ 39 < 8635 * 193 ^ 16 := by decide

/-- `q = 111 = 3 * 37`: `2*3^{-256} + 2*37^{-256} < 1439 * 10^{-125}`. -/
theorem prop1_nonunit_111 :
    (2 * 37 ^ 256 + 2 * 3 ^ 256) * 10 ^ 125 < 1439 * (3 ^ 256 * 37 ^ 256) := by decide

-- ===========================================================================
-- 3. Lemma 3: Simultaneous Predicate Agreement (`eta_mark` & `eta_empty`)
-- ===========================================================================

/-- KEM824 (`p = 43`, `1 - eps_nu > 999/1000`): `eta_mark < 2^{-471}` and `eta_empty < 2^{-2266}`. -/
theorem lemma3_kem824 :
    (2 ^ 512 * 3 ^ 256 * 1000 * 2 ^ 471 < 999 * 43 ^ 256) ∧
    (2 ^ 512 * 3 ^ 512 * 2 ^ 2266 < 129 ^ 512) := by decide

/-- KEM875 (`q = 193`, `1 - eps_nu > 999/1000`): `eta_mark < 2^{-740}` and `eta_empty < 2^{-2351}`. -/
theorem lemma3_kem875 :
    (2 ^ 512 * 4 ^ 224 * 1000 * 2 ^ 740 < 999 * 193 ^ 224) ∧
    (2 ^ 512 * 4 ^ 512 * 2 ^ 2351 < 193 ^ 512) := by decide

/-- KEM797 (`p = 37`, `1 - eps_nu > 999/1000`): `eta_mark < 2^{-415}` and `eta_empty < 2^{-2155}`. -/
theorem lemma3_kem797 :
    (2 ^ 512 * 3 ^ 256 * 1000 * 2 ^ 415 < 999 * 37 ^ 256) ∧
    (2 ^ 512 * 3 ^ 512 * 2 ^ 2155 < 111 ^ 512) := by decide

-- ===========================================================================
-- 4. Theorem 2: Exact 100th-Power Integer DFR < 2^-200 Certificates
-- ===========================================================================

/-- Exact conservative rational bound on `2^{1024 * 11 * 9 / 262144} = 2^{99 / 256}`:
`2^{99/256} < 1307434 / 1000000` (and hence also `< 1308 / 1000`). -/
theorem path_rounding_factor_bound :
    (2 ^ 99 * 1000000 ^ 256 < 1307434 ^ 256) ∧ (2 ^ 99 * 1000 ^ 256 < 1308 ^ 256) := by
  constructor <;> decide

/-- Exact offset-tape exhaustion coupling bound `2^{1024} * ((65536 % q) / 65536)^{513} < 2^{-3700}`
for all three moduli `q ∈ {129, 193, 111}`. -/
theorem tape_exhaustion_bounds :
    (2 ^ 1024 * (65536 % 129) ^ 513 * 2 ^ 3700 < 65536 ^ 513) ∧
    (2 ^ 1024 * (65536 % 193) ^ 513 * 2 ^ 3700 < 65536 ^ 513) ∧
    (2 ^ 1024 * (65536 % 111) ^ 513 * 2 ^ 3700 < 65536 ^ 513) := by decide

/-- Exact 100th-power integer DFR certificate for `KEM824` (`< 2^{-200.27}`). -/
theorem dfr_kem824_lt_2_neg_200_27 :
    let num_c := 1308 * 2 ^ 86
               + 1000 * 2 ^ 78
               + 1000 * 4096
               + 1000 * (2 ^ 23 - 1) * 2 ^ 64
               + 1000
    num_c ^ 100 < 1000 ^ 100 * 2 ^ 8773 := by decide

/-- Exact 100th-power integer DFR certificate for `KEM797` (`< 2^{-200.57}`). -/
theorem dfr_kem797_lt_2_neg_200_57 :
    let num_c := 1308 * 2 ^ 87
               + 1000 * 2 ^ 78
               + 1000 * 4096
               + 1000 * (2 ^ 26 - 1) * 2 ^ 56
               + 1000
    num_c ^ 100 < 1000 ^ 100 * 2 ^ 8743 := by decide

/-- Exact `KEM875` single-attempt acceptance lower bound `p = (192/193)^512 > 699/10000`. -/
theorem kem875_p_acc_lower :
    699 * 193 ^ 512 < 10000 * 192 ^ 512 := by decide

/-- Exact `KEM875` retry-exhaustion upper bound `(931/1000)^2048 < (9/10) * 2^{-211}`. -/
theorem kem875_retry_exhaustion_bound :
    (931 : Nat) ^ 2048 * 10 * 2 ^ 211 < 9 * 1000 ^ 2048 := by decide

/-- Exact 100th-power integer DFR certificate for `KEM875` (`< 2^{-200.61}`):
using `2^{99/256} < 1307434/10^6`, `p/(p - η) < 1000001/10^6`, and `(931/1000)^2048 < (9/10)*2^{-211}`. -/
theorem dfr_kem875_lt_2_neg_200_61 :
    let delta_num := 1307434 * 2 ^ 87
                   + 1000000 * 2 ^ 78
                   + 1000000 * 4096
                   + 1000000 * (2 ^ 25 - 1) * 2 ^ 32
    let num_c := 1000001 * delta_num
               + 1000000 * 900000 * 2 ^ 77
               + 1000000 * 2000000
    num_c ^ 100 < (1000000000000 : Nat) ^ 100 * 2 ^ 8739 := by decide

-- ===========================================================================
-- 5. Exact 128-Bit Signed Integer Non-Overflow Bounds (Theorem 2)
-- ===========================================================================

/-- Conservative upper bound on the cross-covariance `l1` squared test `γ_d * γ_n * Q0^2 * D^2 < 2^127`
for all three profiles (`Q0 = 2^17`). -/
theorem cross_cov_128bit_no_overflow :
    let Q0 : Nat := 131072
    (3 * 8 * Q0 ^ 2 * (2 * 129) ^ 2 < 2 ^ 127) ∧
    (1 * 5 * Q0 ^ 2 * (2 * 193) ^ 2 < 2 ^ 127) ∧
    (3 * 8 * Q0 ^ 2 * (2 * 111) ^ 2 < 2 ^ 127) := by decide

end KemFormal
