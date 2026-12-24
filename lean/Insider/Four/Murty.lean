/-
Murty's criterion: a primitive integer polynomial is irreducible if all its complex roots have
size below `R` and it takes a prime value at some whole number `n` with `|n| ≥ R + 1`. For a proper
factor would take the value `1` or `-1` at `n`, which its roots do not allow.
-/
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.FieldTheory.Minpoly.Basic
import Insider.Four.Horner

open Polynomial

namespace Insider.Four

/-! ### A root of a complex polynomial

Mathlib has this as `Complex.exists_root`, but through several hundred modules that nothing else
here needs, so here is a short proof: the size of the polynomial has a least value, and if that
were not zero, a small step in the right direction would make it smaller. -/

theorem exists_root_of_degree_pos {p : ℂ[X]} (hp : 0 < p.natDegree) : ∃ z, p.eval z = 0 := by
  obtain ⟨z₀, hz⟩ := p.exists_forall_norm_le
  refine ⟨z₀, ?_⟩
  by_contra c0
  set c := p.eval z₀ with hc
  have hq : p - C c ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h, natDegree_C] at hp
    exact lt_irrefl _ hp
  obtain ⟨s, hs, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (p - C c) hq z₀
  set m := (p - C c).rootMultiplicity z₀ with hm
  have s0 : s.eval z₀ ≠ 0 := fun h => hd (dvd_iff_isRoot.2 h)
  have ev : ∀ z, p.eval z = c + (z - z₀) ^ m * s.eval z := by
    intro z
    have h1 := congrArg (eval z) hs
    simp only [Polynomial.eval_sub, eval_C, Polynomial.eval_mul, eval_pow, eval_X] at h1
    linear_combination h1
  have m0 : m ≠ 0 := by
    intro h
    have h1 := ev z₀
    rw [h, pow_zero, one_mul, ← hc] at h1
    exact s0 (by linear_combination -h1)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ m = -c / s.eval z₀ :=
    ⟨_, Complex.cpow_nat_inv_pow _ m0⟩
  -- along the direction `ω`
  let u : ℝ → ℂ := fun t => s.eval (z₀ + t * ω) / s.eval z₀
  have hu : Continuous u := by
    have h1 : Continuous fun t : ℝ => z₀ + (t : ℂ) * ω := by fun_prop
    exact (s.continuous.comp h1).div_const _
  have hu0 : u 0 = 1 := by simp [u, s0]
  have hnear := Metric.continuousAt_iff.1 (hu.continuousAt (x := 0)) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, near⟩ := hnear
  set t : ℝ := min (δ / 2) 1 with ht
  have t0 : 0 < t := lt_min (by linarith) one_pos
  have t1 : t ≤ 1 := min_le_right _ _
  have tδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2 : ‖u t - 1‖ < 1 / 2 := by
    have := near (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos t0]; exact tδ)
    rwa [hu0, dist_eq_norm] at this
  have h3 : p.eval (z₀ + t * ω) = c * (((1 - t ^ m : ℝ) : ℂ) - ((t ^ m : ℝ) : ℂ) * (u t - 1)) := by
    have h4 : s.eval (z₀ + t * ω) = u t * s.eval z₀ := by simp only [u]; field_simp
    have h5 : ω ^ m * s.eval z₀ = -c := by rw [hω]; field_simp
    rw [ev, h4]
    push_cast
    have : (z₀ + (t : ℂ) * ω - z₀) ^ m = (t : ℂ) ^ m * ω ^ m := by rw [← mul_pow]; congr 1; ring
    rw [this]
    linear_combination ((t : ℂ) ^ m * u t) * h5
  have tm0 : 0 < t ^ m := pow_pos t0 m
  have tm1 : t ^ m ≤ 1 := pow_le_one₀ t0.le t1
  have h6 : ‖((1 - t ^ m : ℝ) : ℂ) - ((t ^ m : ℝ) : ℂ) * (u t - 1)‖ < 1 := by
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t ^ m), abs_of_pos tm0]
    nlinarith [mul_lt_mul_of_pos_left h2 tm0]
  have h7 := hz (z₀ + t * ω)
  rw [h3, norm_mul] at h7
  have h8 : 0 < ‖c‖ := norm_pos_iff.2 c0
  nlinarith [mul_lt_mul_of_pos_left h6 h8]

/-- If all roots of `g` are further than `1` from `x`, then `g x` is larger than the leading
coefficient, unless `g` is constant. -/
theorem leadingCoeff_le_eval (x : ℂ) : ∀ (d : ℕ) (g : ℂ[X]), g.natDegree = d →
    (∀ z, g.eval z = 0 → 1 < ‖x - z‖) → g ≠ 0 →
    ‖g.leadingCoeff‖ ≤ ‖g.eval x‖ ∧ (0 < d → ‖g.leadingCoeff‖ < ‖g.eval x‖)
  | 0, g, hd, _, _ => by
    obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
    simp
  | d + 1, g, hd, far, g0 => by
    obtain ⟨z, hz⟩ := exists_root_of_degree_pos (p := g) (by omega)
    obtain ⟨h, hh⟩ : ∃ h, (X - C z) * h = g := ⟨_, mul_divByMonic_eq_iff_isRoot.2 hz⟩
    have h0 : h ≠ 0 := by rintro rfl; exact g0 (by rw [← hh, mul_zero])
    have hd' : h.natDegree = d := by
      rw [← hh, natDegree_mul (X_sub_C_ne_zero z) h0, natDegree_X_sub_C] at hd
      omega
    have ih := (leadingCoeff_le_eval x d h hd'
      (fun y hy => far y (by rw [← hh, Polynomial.eval_mul, hy, mul_zero])) h0).1
    have lc : g.leadingCoeff = h.leadingCoeff := by
      rw [← hh, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]
    have ex : g.eval x = (x - z) * h.eval x := by
      rw [← hh, Polynomial.eval_mul, Polynomial.eval_sub, eval_X, eval_C]
    have h1 := far z hz
    have h2 : 0 < ‖h.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 h0)
    have h3 : ‖g.leadingCoeff‖ < ‖g.eval x‖ := by
      rw [lc, ex, norm_mul]; nlinarith
    exact ⟨h3.le, fun _ => h3⟩

theorem norm_intCast' (n : ℤ) : ‖(n : ℂ)‖ = |(n : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

/-- An integer polynomial that is not constant, with all roots of size below `R`, is larger than
`1` in size at every whole number `n` with `|n| ≥ R + 1`. -/
theorem one_lt_eval {g : ℤ[X]} (hg : 0 < g.natDegree) {R : ℝ}
    (hr : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < R) {n : ℤ}
    (hn : R + 1 ≤ |(n : ℝ)|) : 1 < |g.eval n| := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have g0 : g ≠ 0 := by rintro rfl; simp at hg
  have G0 : g.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 g0
  have hdeg : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective inj g
  have e1 : (g.map (Int.castRingHom ℂ)).eval (n : ℂ) = ((g.eval n : ℤ) : ℂ) :=
    eval_intCast_map (Int.castRingHom ℂ) g n
  have h1 := (leadingCoeff_le_eval (n : ℂ) _ _ hdeg (fun a ha => by
    have h1 := hr a ha
    have h2 := norm_intCast' n
    have h3 := norm_sub_norm_le (n : ℂ) a
    linarith) G0).2 hg
  have h2 : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 g0
  have h3 : (1 : ℤ) ≤ |g.leadingCoeff| := Int.one_le_abs h2
  rw [e1, leadingCoeff_map_of_injective inj, eq_intCast, norm_intCast', norm_intCast'] at h1
  have h4 : |g.leadingCoeff| < |g.eval n| := by exact_mod_cast h1
  omega

/-- **Murty's criterion.** -/
theorem irreducible_of_prime_value {f : ℤ[X]} (hf : f.IsPrimitive) {R : ℝ}
    (hr : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < R) {n : ℤ}
    (hn : R + 1 ≤ |(n : ℝ)|) (hp : Prime (f.eval n)) : Irreducible f := by
  have key : ∀ g h : ℤ[X], f = g * h → IsUnit (g.eval n) → IsUnit g := by
    intro g h e hu
    have hd : g.natDegree = 0 := by
      by_contra hd
      have h1 := one_lt_eval (Nat.pos_of_ne_zero hd) (R := R) (fun z hz => hr z (by
        rw [e, Polynomial.map_mul, Polynomial.eval_mul, hz, zero_mul])) hn
      rw [Int.isUnit_iff_abs_eq.1 hu] at h1
      exact lt_irrefl _ h1
    obtain ⟨c, hc⟩ : ∃ c, g = C c := ⟨g.coeff 0, eq_C_of_natDegree_eq_zero hd⟩
    rw [hc]
    exact (hf c ⟨h, by rw [← hc]; exact e⟩).map C
  refine ⟨fun hu => hp.not_isUnit (hu.map (evalRingHom n)), fun g h e => ?_⟩
  have e1 : f.eval n = g.eval n * h.eval n := by rw [e, Polynomial.eval_mul]
  rcases hp.irreducible.isUnit_or_isUnit e1 with h1 | h1
  · exact Or.inl (key g h e h1)
  · exact Or.inr (key h g (by rw [e, mul_comm]) h1)

/-! ### From the integers to the rationals (Gauss's lemma) -/

theorem clear_denominators (p : ℚ[X]) :
    ∃ (D : ℤ) (P : ℤ[X]), D ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D, P, hD, hP⟩ := hp
    obtain ⟨E, Q, hE, hQ⟩ := hq
    refine ⟨D * E, C E * P + C D * Q, mul_ne_zero hD hE, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, hP, hQ,
      eq_intCast, eq_intCast, Int.cast_mul, C_mul]
    ring
  | monomial n a =>
    refine ⟨a.den, monomial n a.num, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]

/-- A rational polynomial is a rational multiple of a primitive integer polynomial. -/
theorem exists_primitive (p : ℚ[X]) : ∃ (D v : ℤ) (P : ℤ[X]), D ≠ 0 ∧
    P.IsPrimitive ∧ P.natDegree = p.natDegree ∧
    (C v * P).map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  obtain ⟨D, P, hD, hP⟩ := clear_denominators p
  refine ⟨D, P.content, P.primPart, hD, P.isPrimitive_primPart, ?_, ?_⟩
  · have h1 : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
      natDegree_map_eq_of_injective Int.cast_injective P
    rw [natDegree_primPart, ← h1, hP, natDegree_C_mul (by exact_mod_cast hD)]
  · rw [← eq_C_content_mul_primPart]; exact hP

/-- **Gauss's lemma**, in the direction used here. -/
theorem irreducible_map {f : ℤ[X]} (hf : f.IsPrimitive) (h : Irreducible f) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have f0 : f.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 h.ne_zero
  have unit_of : ∀ p : ℚ[X], p ≠ 0 → p.natDegree = 0 → IsUnit p := by
    intro p p0 hd
    rw [eq_C_of_natDegree_eq_zero hd] at p0 ⊢
    exact (isUnit_iff_ne_zero.2 fun h => p0 (by rw [h, C_0])).map C
  refine ⟨fun hu => ?_, fun a b e => ?_⟩
  · have hd : f.natDegree = 0 := by
      rw [← natDegree_map_eq_of_injective inj f]; exact natDegree_eq_zero_of_isUnit hu
    apply h.not_isUnit
    rw [eq_C_of_natDegree_eq_zero hd]
    exact (hf _ (by rw [← eq_C_of_natDegree_eq_zero hd])).map C
  · have a0 : a ≠ 0 := by rintro rfl; exact f0 (by rw [e, zero_mul])
    have b0 : b ≠ 0 := by rintro rfl; exact f0 (by rw [e, mul_zero])
    obtain ⟨D, v, A, hD, hA, dA, eA⟩ := exists_primitive a
    obtain ⟨E, u, B, hE, hB, dB, eB⟩ := exists_primitive b
    have e1 : C (D * E) * f = C (v * u) * (A * B) := by
      apply Polynomial.map_injective _ inj
      have e2 : (C (v * u) * (A * B) : ℤ[X]) = (C v * A) * (C u * B) := by rw [C_mul]; ring
      rw [e2, Polynomial.map_mul (p := C v * A), eA, eB, Polynomial.map_mul, map_C, e, eq_intCast,
        Int.cast_mul, C_mul]
      ring
    have hDE : D * E ≠ 0 := mul_ne_zero hD hE
    obtain ⟨w, hw⟩ : D * E ∣ v * u := by
      have h1 : D * E ∣ (C (v * u) * (A * B)).content :=
        dvd_content_iff_C_dvd.2 ⟨f, e1.symm⟩
      rwa [content_C_mul, (hA.mul hB).content_eq_one, mul_one, dvd_normalize_iff] at h1
    have e3 : f = C w * A * B := by
      apply mul_left_cancel₀ (C_ne_zero.2 hDE)
      rw [e1, hw, C_mul]; ring
    rcases h.isUnit_or_isUnit e3 with h1 | h1
    · refine Or.inl (unit_of a a0 ?_)
      rw [← dA]
      exact natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right h1)
    · refine Or.inr (unit_of b b0 ?_)
      rw [← dB]
      exact natDegree_eq_zero_of_isUnit h1

/-- The minimal polynomial of a root of an irreducible polynomial. -/
theorem minpoly_eq {f : ℚ[X]} (hf : Irreducible f) {x : ℝ} (hx : aeval x f = 0) :
    minpoly ℚ x = f * C f.leadingCoeff⁻¹ := by
  have f0 := hf.ne_zero
  have mon := monic_mul_leadingCoeff_inv f0
  have hint : IsIntegral ℚ x := ⟨_, mon, by
    rw [← aeval_def, map_mul, hx, zero_mul]⟩
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ x ∣ f := by
    rw [← modByMonic_eq_zero_iff_dvd hm]
    by_contra g0
    have h1 := minpoly.min ℚ x (monic_mul_leadingCoeff_inv g0) (by
      rw [map_mul, minpoly.aeval_modByMonic_minpoly, hx, zero_mul])
    rw [degree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 g0))] at h1
    exact absurd (degree_modByMonic_lt f hm) (not_lt.2 h1)
  obtain ⟨q, hq⟩ := hdvd
  have hu : IsUnit q := (hf.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit ℚ x)
  have hqC := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
  have lc : f.leadingCoeff = q.coeff 0 := by
    conv_lhs => rw [hq, hqC]
    rw [leadingCoeff_mul, hm.leadingCoeff, one_mul, leadingCoeff_C]
  have q0 : q.coeff 0 ≠ 0 := by rw [← lc]; exact leadingCoeff_ne_zero.2 f0
  rw [lc]
  conv_rhs => rw [hq, hqC]
  rw [coeff_C_zero, mul_assoc, ← C_mul, mul_inv_cancel₀ q0, C_1, mul_one]

/-! ### A bound for the roots -/

theorem norm_hor_le (z : ℂ) : ∀ l : List ℤ, ‖hor z l‖ ≤ hor ‖z‖ (l.map fun c => |c|)
  | [] => by simp [hor]
  | c :: l => by
    have h1 := norm_hor_le z l
    have h2 : ‖(c : ℂ)‖ = ((|c| : ℤ) : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Int.cast_abs]
    simp only [hor, List.map_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h2]
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
    linarith

theorem hor_nonneg {t : ℝ} (ht : 0 ≤ t) : ∀ l : List ℤ, (∀ c ∈ l, 0 ≤ c) → 0 ≤ hor t l
  | [], _ => le_rfl
  | c :: l, h => by
    have h1 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h c List.mem_cons_self
    exact add_nonneg h1 (mul_nonneg ht (hor_nonneg ht l fun d hd => h d (List.mem_cons_of_mem c hd)))

/-- A polynomial of degree below `d` with coefficients at least `0`, divided by `t^d`, falls. -/
theorem hor_scale {R t : ℝ} (hR : 0 ≤ R) (ht : R ≤ t) : ∀ (l : List ℤ) (d : ℕ), l.length ≤ d →
    (∀ c ∈ l, 0 ≤ c) → hor t l * R ^ d ≤ hor R l * t ^ d
  | [], d, _, _ => by simp [hor]
  | c :: l, 0, h, _ => by simp at h
  | c :: l, d + 1, h, hc => by
    have h1 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc c List.mem_cons_self
    have ih := hor_scale hR ht l d (by simpa using h) fun e he => hc e (List.mem_cons_of_mem c he)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR ht (d + 1)) h1
    have h3 := mul_le_mul_of_nonneg_left ih (mul_nonneg (hR.trans ht) hR)
    simp only [hor]
    have e1 : ((c : ℝ) + t * hor t l) * R ^ (d + 1)
        = c * R ^ (d + 1) + t * R * (hor t l * R ^ d) := by ring
    have e2 : ((c : ℝ) + R * hor R l) * t ^ (d + 1)
        = c * t ^ (d + 1) + t * R * (hor R l * t ^ d) := by ring
    rw [e1, e2]
    exact add_le_add h2 h3

/-- All roots of `l + a z^d` have size below `R` if `∑ |l_i| R^i < a R^d`. -/
theorem root_bound {l : List ℤ} {a : ℤ} (ha : 0 < a) {R : ℝ} (hR : 0 < R)
    (h : hor R (l.map fun c => |c|) < a * R ^ l.length) {z : ℂ}
    (hz : hor z l + a * z ^ l.length = 0) : ‖z‖ < R := by
  by_contra hcon
  push Not at hcon
  have h1 := norm_hor_le z l
  have e : hor z l = -(a * z ^ l.length) := by linear_combination hz
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h2 : ‖(a : ℂ)‖ = (a : ℝ) := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha']
  rw [e, norm_neg, norm_mul, norm_pow, h2] at h1
  have h3 := hor_scale hR.le hcon (l.map fun c => |c|) l.length (by simp)
    (by intro c hc; obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc; exact abs_nonneg d)
  have hp : 0 < R ^ l.length := pow_pos hR _
  have hq : 0 < ‖z‖ ^ l.length := pow_pos (hR.trans_le hcon) _
  have h4 := mul_le_mul_of_nonneg_right h1 hp.le
  have h5 := mul_lt_mul_of_pos_right h hq
  have h6 : (a : ℝ) * ‖z‖ ^ l.length * R ^ l.length = a * R ^ l.length * ‖z‖ ^ l.length := by ring
  linarith

end Insider.Four
