/-
The appendix polynomial is irreducible over the rationals, so `rate 4` has degree 24.
-/
import Insider.Four.Murty
import Insider.Four.BigPrime
import Insider.Four.Poly
import Insider.Four.Lower
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.ComputeDegree

open Polynomial

namespace Insider.Four

/-- The polynomial printed in the paper's appendix. -/
noncomputable def P24 : ℤ[X] :=
  2208 * X ^ 24 - 6624 * X ^ 23 - 39376 * X ^ 22 + 27232 * X ^ 21 + 241336 * X ^ 20 + 307240 * X
    ^ 19 + 48820 * X ^ 18 - 546456 * X ^ 17 - 804788 * X ^ 16 + 187720 * X ^ 15 + 977914 * X ^
    14 + 216088 * X ^ 13 - 540240 * X ^ 12 - 226508 * X ^ 11 + 156565 * X ^ 10 + 75280 * X ^ 9
    - 6393 * X ^ 8 - 17292 * X ^ 7 - 5084 * X ^ 6 + 3204 * X ^ 5 + 662 * X ^ 4 - 312 * X ^ 3 -
    7 * X ^ 2 + 12 * X - 1

theorem P24_aeval (x : ℝ) : aeval x P24 = p24 x := by
  simp only [P24, p24, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]

theorem P24_natDegree : P24.natDegree = 24 := by
  unfold P24; compute_degree!

theorem P24_ne : P24 ≠ 0 := by
  intro h
  have := P24_natDegree
  rw [h] at this
  simp at this

/-- The coefficients below the top one, lowest first. -/
def c23 : List ℤ := [-1, 12, -7, -312, 662, 3204, -5084, -17292, -6393, 75280, 156565, -226508, -540240, 216088,
    977914, 187720, -804788, -546456, 48820, 307240, 241336, 27232, -39376, -6624]

theorem P24_eval (z : ℂ) : (P24.map (Int.castRingHom ℂ)).eval z
    = hor z c23 + (2208 : ℤ) * z ^ c23.length := by
  have e : c23.length = 24 := rfl
  rw [e]
  simp only [P24, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_one, map_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, eval_pow, eval_X,
    eval_ofNat, eval_one, c23, hor]
  push_cast
  ring

/-- All complex roots have size below `7`. -/
theorem P24_roots (z : ℂ) (hz : (P24.map (Int.castRingHom ℂ)).eval z = 0) : ‖z‖ < 7 := by
  rw [P24_eval] at hz
  refine root_bound (l := c23) (a := 2208) (by norm_num) (by norm_num) ?_ hz
  have h : hor (7 : ℚ) (c23.map fun c => |c|) < 2208 * 7 ^ c23.length := by decide +kernel
  have h' : ((hor (7 : ℚ) (c23.map fun c => |c|) : ℚ) : ℝ) < ((2208 * 7 ^ c23.length : ℚ) : ℝ) := by
    exact_mod_cast h
  rw [hor_cast] at h'
  push_cast at h' ⊢
  exact h'

theorem P24_primitive : P24.IsPrimitive := by
  intro a ha
  have h1 : a ∣ P24.coeff 0 := (C_dvd_iff_dvd_coeff a P24).1 ha 0
  have h2 : P24.coeff 0 = -1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [P24]
  rw [h2] at h1
  exact isUnit_of_dvd_unit h1 (by norm_num)

theorem P24_value : P24.eval (-110) = 22309104119383203755049606013116317276126836494205979 := by
  simp only [P24, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  norm_num

/-- The appendix polynomial cannot be factorised over the integers. -/
theorem P24_irreducible_int : Irreducible P24 := by
  refine irreducible_of_prime_value P24_primitive P24_roots (n := -110) (by norm_num) ?_
  rw [P24_value]
  exact_mod_cast Nat.prime_iff_prime_int.1 prime9

/-- **The appendix polynomial is irreducible over the rationals.** -/
theorem P24_irreducible : Irreducible (P24.map (Int.castRingHom ℚ)) :=
  irreducible_map P24_primitive P24_irreducible_int

/-- `rate 4` is a root of the appendix polynomial. -/
theorem rate_four_root : aeval (rate 4) P24 = 0 := by
  rw [rate_four, P24_aeval, p24_r]

/-- It is the only root between `0.65` and `0.67`. -/
theorem rate_four_unique {x : ℝ} (hx : x ∈ Set.Ioo (0.65 : ℝ) 0.67) (h : aeval x P24 = 0) :
    x = rate 4 := by
  rw [rate_four]
  exact p24_unique hx.1 hx.2 (by rwa [P24_aeval] at h)

/-- The 30 decimals printed in Theorem 17. -/
theorem rate_four_decimals : 0.659837372717374561778298924501 < rate 4 ∧
    rate 4 < 0.659837372717374561778298924502 := by
  rw [rate_four]; exact r_decimals

theorem aeval_map (x : ℝ) : aeval x (P24.map (Int.castRingHom ℚ)) = aeval x P24 := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]

/-- The minimal polynomial of `rate 4` over the rationals is the appendix polynomial, divided by
its leading coefficient. -/
theorem minpoly_rate_four :
    minpoly ℚ (rate 4) = P24.map (Int.castRingHom ℚ) * C (2208 : ℚ)⁻¹ := by
  have h := minpoly_eq P24_irreducible
    (by rw [aeval_map, rate_four_root] : aeval (rate 4) (P24.map (Int.castRingHom ℚ)) = 0)
  have lc : (P24.map (Int.castRingHom ℚ)).leadingCoeff = 2208 := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), leadingCoeff, P24_natDegree]
    have : P24.coeff 24 = 2208 := by unfold P24; compute_degree!
    rw [this]; norm_num
  rw [h, lc]

/-- **`rate 4` has degree 24 over the rationals.** -/
theorem rate_four_degree : (minpoly ℚ (rate 4)).natDegree = 24 := by
  rw [minpoly_rate_four, natDegree_mul_C (by norm_num : ((2208 : ℚ))⁻¹ ≠ 0),
    natDegree_map_eq_of_injective (RingHom.injective_int _), P24_natDegree]

end Insider.Four
