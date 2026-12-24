/-
Small claims of the paper that the other files leave out: the errors `W - V_n` belong to `𝒦`, the
values increase, one round is enough for `m = 2`, Lemma 11 for the paper's own function `e`, the
example of a plan that is not "lossless" but loses nothing, and the last two columns of Table 1.
-/
import Insider.Table
import Insider.Concave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Finset Filter Topology

namespace Insider

variable {m : ℕ}

/-! ### The errors belong to `𝒦` (Section 3), and the values increase -/

theorem W_lip : LipOn m ((m - 1 : ℝ) / 2) (W m) := by
  have key : ∀ x ∈ Set.Icc (0 : ℝ) m, ∀ y ∈ Set.Icc (0 : ℝ) m,
      W m y - W m x ≤ (m - 1 : ℝ) / 2 * |x - y| := by
    intro x hx y hy
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
      have h2 : y = 0 := le_antisymm (by simpa using hy.2) hy.1
      simp [h1, h2]
    · obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
      have e1 := W_eq_wline m k (x := x) (by exact_mod_cast h1) (by exact_mod_cast h2)
      have e2 := W_le_wline m k y
      have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e3 : wline m k y - wline m k x = (m - 2 * k - 1 : ℝ) / 2 * (y - x) := by
        unfold wline; push_cast; ring
      have e4 : (m - 2 * k - 1 : ℝ) / 2 * (y - x) ≤ |(m - 2 * k - 1 : ℝ) / 2| * |x - y| := by
        rw [abs_sub_comm x y, ← abs_mul]; exact le_abs_self _
      have e5 : |(m - 2 * k - 1 : ℝ) / 2| ≤ (m - 1 : ℝ) / 2 := by
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul_of_nonneg_right e5 (abs_nonneg (x - y))
      linarith
  intro x hx y hy
  rw [abs_le]
  have h1 := key x hx y hy
  have h2 := key y hy x hx
  rw [abs_sub_comm y x] at h2
  constructor <;> linarith

/-- The errors `W - V_n` belong to `𝒦`. -/
theorem error_inK (hm : 0 < m) (n : ℕ) : InK m fun x => W m x - V m n x where
  cont := (LipOn.continuousOn W_lip).sub (LipOn.continuousOn (V_lip hm n))
  nonneg x hx := sub_nonneg.2 (V_le_W hm n x hx)
  zero := by
    have := W_int m 0
    simp only [Int.cast_zero, zero_mul, zero_div] at this
    simp only [this, V_zero hm, sub_zero]
  top := by
    have := W_int m m
    simp only [Int.cast_natCast, sub_self, mul_zero, zero_div] at this
    simp only [this, V_top hm, sub_zero]
  convex k hk := by
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsub : Set.Icc (k : ℝ) (k + 1) ⊆ Set.Icc 0 (m : ℝ) :=
      Set.Icc_subset_Icc hk0 hkm
    have hV := (V_concave hm n).subset hsub (convex_Icc _ _)
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := (convex_Icc (k : ℝ) (k + 1)) hx hy ha hb hab
    have h1 := hV.2 hx hy ha hb hab
    have ex := W_eq_wline m k (x := x) (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)
    have ey := W_eq_wline m k (x := y) (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)
    have ez := W_eq_wline m k (x := a • x + b • y) (by exact_mod_cast hz.1)
      (by exact_mod_cast hz.2)
    have e : wline m k (a • x + b • y) = a * wline m k x + b * wline m k y := by
      rw [wline_affine m k (a • x + b • y), wline_affine m k x, wline_affine m k y]
      simp only [smul_eq_mul]
      linear_combination (-(wline m k 0)) * hab
    simp only [smul_eq_mul] at h1 e ez ⊢
    rw [ez, ex, ey, e]
    linarith

/-- The values increase with the number of rounds. -/
theorem V_mono_succ (hm : 0 < m) (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) m, V m n x ≤ V m (n + 1) x := by
  induction n with
  | zero => exact fun x hx => V_nonneg hm 1 x hx
  | succ n ih => exact fun x hx => T_mono (V_bdd hm (n + 1)) ih hm hx

/-- For `m = 2` one round is enough: `V_n = W` for every `n ≥ 1`. -/
theorem two_bids {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 : ℕ)) :
    V 2 n x = W 2 x := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  refine le_antisymm (V_le_W h2 n x hx) ?_
  have step : V 2 1 x ≤ V 2 n x := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (V_mono_succ h2 n x hx)
  refine le_trans ?_ step
  -- the insider earns `1/2` at belief `1`, and `V_1` is concave
  have h1 : (1 / 2 : ℝ) ≤ V 2 1 1 := by
    let P : Plan 2 1 :=
      { w := ![1 / 2, 1 / 2]
        X := ![0, 2]
        w_nonneg := fun i => by fin_cases i <;> norm_num
        X_mem := fun i => by fin_cases i <;> norm_num
        w_sum := by norm_num [Fin.sum_univ_two]
        mean := by norm_num [Fin.sum_univ_two] }
    refine le_trans ?_ (P.value_le_T (f := V 2 0) (B := 0) fun X _ => le_rfl)
    have e : ∑ i, P.w i * V 2 0 (P.X i) = 0 := by simp [V]
    unfold Plan.value
    rw [e, add_zero]
    refine P.le_iInf_g fun j => ?_
    rw [Plan.g_eq]
    fin_cases j <;> norm_num [P, Fin.sum_univ_two, pay]
  have hc := V_concave h2 1
  have hx0 := hx.1
  have hx2 : x ≤ 2 := by simpa using hx.2
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 : ℕ) := by norm_num
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (2 : ℕ) := by norm_num
  have m2 : ((2 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (2 : ℕ) := by norm_num
  have z0 := V_zero h2 1
  have z2 := V_top h2 1
  rcases le_total x 1 with h | h
  · have hW : W 2 x = x / 2 := by
      have := W_eq_wline 2 0 (x := x) (by simpa using hx0) (by simpa using h)
      rw [this]; unfold wline; push_cast; ring
    have := hc.2 m0 m1 (show 0 ≤ 1 - x by linarith) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, z0] at this
    rw [hW]
    nlinarith
  · have hW : W 2 x = (2 - x) / 2 := by
      have := W_eq_wline 2 1 (x := x) (by simpa using h) (by push_cast; linarith)
      rw [this]; unfold wline; push_cast; ring
    have := hc.2 m1 m2 (show 0 ≤ 2 - x by linarith) (show 0 ≤ x - 1 by linarith)
      (by ring)
    rw [z2] at this
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at this
    rw [show 2 - x + (x - 1) * ((2 : ℕ) : ℝ) = x by push_cast; ring] at this
    rw [hW]
    nlinarith

/-! ### Lemma 11 for the paper's function `e` -/

/-- The paper's `e`: equal to `min(j, m-j)` at whole numbers `j` and linear in between
(`tent_int`, `tent_mid`, `tent_low`, `tent_high`). -/
noncomputable def tent (m : ℕ) (x : ℝ) : ℝ := min (min x (m - x)) ((m / 2 : ℕ) : ℝ)

theorem tent_int {j : ℕ} : tent m j = min (j : ℝ) (m - j) := by
  unfold tent
  refine min_eq_left ?_
  rcases le_or_gt j (m / 2) with h | h
  · exact (min_le_left _ _).trans (by exact_mod_cast h)
  · refine (min_le_right _ _).trans ?_
    have : m ≤ m / 2 + j := by omega
    have : (m : ℝ) ≤ ((m / 2 : ℕ) : ℝ) + j := by exact_mod_cast this
    linarith

/-- On `[0, m/2]`, rounded down to a whole number, `e(x) = x`. -/
theorem tent_low {x : ℝ} (h : x ≤ ((m / 2 : ℕ) : ℝ)) : tent m x = x := by
  have h2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  unfold tent
  rw [min_eq_left (by linarith : x ≤ m - x), min_eq_left h]

/-- On `[m - m/2, m]`, with `m/2` rounded down, `e(x) = m - x`. -/
theorem tent_high {x : ℝ} (h : m - ((m / 2 : ℕ) : ℝ) ≤ x) : tent m x = m - x := by
  have h2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  unfold tent
  rw [min_eq_right (by linarith : m - x ≤ x), min_eq_left (by linarith)]

/-- In the middle `e` is constant. For even `m` this is one point, and for odd `m` it is the middle
unit interval. -/
theorem tent_mid {x : ℝ} (h1 : ((m / 2 : ℕ) : ℝ) ≤ x) (h2 : x ≤ m - ((m / 2 : ℕ) : ℝ)) :
    tent m x = ((m / 2 : ℕ) : ℝ) :=
  min_eq_right (le_min h1 (by linarith))

/-- **Lemma 11, first half**, as printed: `L e ≥ e / (2m)`. -/
theorem lemma11_first (hm : 3 ≤ m) {k : ℕ} (hk : k < m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    1 / (2 * m) * tent m (k + z) ≤ LAt m k (tent m) z := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega : 1 * 2 ≤ m)
  have h2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hx : (k : ℝ) + z ∈ Set.Icc (0 : ℝ) m :=
    ⟨by have := hz.1; positivity, by linarith [hz.2]⟩
  have hle : ∀ X ∈ Set.Icc (0 : ℝ) m, trap m X ≤ tent m X := fun X _ =>
    le_min (le_min (trap_le_left X) (trap_le_right X)) ((trap_le_one X).trans hq)
  have hge : tent m (k + z) ≤ m / 2 * trap m (k + z) := by
    have a1 : tent m (k + z) ≤ k + z := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : tent m (k + z) ≤ m - (k + z) := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : tent m (k + z) ≤ m / 2 := (min_le_right _ _).trans (by linarith)
    unfold trap
    rcases min_choice (1 : ℝ) (min (k + z) (m - (k + z))) with h | h
    · rw [h]; linarith
    · rw [h]
      rcases min_choice ((k : ℝ) + z) (m - (k + z)) with h' | h' <;> rw [h']
      · nlinarith [hx.1]
      · nlinarith [hx.2]
  have h1 := trap_super hm hk hz
  have h3 := LAt_mono (φ := trap m) (ψ := tent m) hk (fun X hX => trap_nonneg hX) hle hz
  refine le_trans ?_ (h1.trans h3)
  calc 1 / (2 * m) * tent m (k + z) ≤ 1 / (2 * m) * (m / 2 * trap m (k + z)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
    _ = trap m (k + z) / 4 := by field_simp; ring

/-! ### The example after Definition 4 -/

/-- A plan that bids `k - 2` can also lose nothing against `W`. Here `m = 4`, the belief is `5/2`
(so `k = 2`), and bid `0` has chance `1/10`. -/
theorem other_plan : ∃ P : Plan 4 (5 / 2), 0 < P.w 0 ∧ P.value (W 4) = W 4 (5 / 2) := by
  let P : Plan 4 (5 / 2) :=
    { w := ![1 / 10, 0, 9 / 10, 0]
      X := ![19 / 10, 0, 77 / 30, 0]
      w_nonneg := fun i => by fin_cases i <;> norm_num
      X_mem := fun i => by fin_cases i <;> norm_num
      w_sum := by norm_num [Fin.sum_univ_four]
      mean := by norm_num [Fin.sum_univ_four] }
  refine ⟨P, by norm_num [P], le_antisymm ?_ ?_⟩
  · exact (P.value_le_T (W_le_bound 4)).trans
      (T_le_W (by norm_num) (fun X _ => le_rfl) (by norm_num))
  · have w1 : W 4 (19 / 10) = 39 / 20 := by
      have := W_eq_wline 4 1 (x := 19 / 10) (by norm_num) (by norm_num)
      rw [this]; unfold wline; norm_num
    have w2 : W 4 (77 / 30) = 2 - 17 / 60 := by
      have := W_eq_wline 4 2 (x := 77 / 30) (by norm_num) (by norm_num)
      rw [this]; unfold wline; norm_num
    have w3 : W 4 (5 / 2) = 7 / 4 := by
      have := W_eq_wline 4 2 (x := 5 / 2) (by norm_num) (by norm_num)
      rw [this]; unfold wline; norm_num
    have e : ∑ i, P.w i * W 4 (P.X i) = 1 / 10 * (39 / 20) + 9 / 10 * (2 - 17 / 60) := by
      rw [Fin.sum_univ_four]
      change 1 / 10 * W 4 (19 / 10) + 0 * W 4 0 + 9 / 10 * W 4 (77 / 30) + 0 * W 4 0 = _
      rw [w1, w2]; ring
    unfold Plan.value
    rw [e, w3]
    have : (1 / 100 : ℝ) ≤ ⨅ j, P.g j := P.le_iInf_g fun j => by
      rw [Plan.g_eq]
      fin_cases j <;> norm_num [P, Fin.sum_univ_four, pay]
    linarith

/-! ### The last two columns of Table 1 -/

theorem cos_pi_div_seven : |Real.cos (Real.pi / 7) - 0.9010| ≤ 0.00005 := by
  set c := Real.cos (Real.pi / 7) with hc
  have hpi := Real.pi_pos
  have h4 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  have e4 : Real.cos (4 * (Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  rw [e4, Real.cos_three_mul] at h4
  have h0 : √3 / 2 < c := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hs : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc1 : (0.85 : ℝ) < c := by linarith
  have hp : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by linear_combination h4
  have hp' : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.1 hp).resolve_left (by linarith)
  have hcle : c ≤ 1 := Real.cos_le_one _
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    have : c < 0.90095 := by linarith
    nlinarith [mul_pos (sub_pos.2 this) (sub_pos.2 hc1), sq_nonneg (c - 0.9)]
  · by_contra h
    push Not at h
    have : 0.90105 < c := by linarith
    nlinarith [mul_nonneg (sub_pos.2 this).le (sub_nonneg.2 hcle), sq_nonneg (c - 0.9)]

/-- The column `cos(π/m)` of Table 1, to four decimals. -/
theorem table1_cos :
    Real.cos (Real.pi / 3) = 0.5 ∧ |Real.cos (Real.pi / 4) - 0.7071| ≤ 0.00005 ∧
    |Real.cos (Real.pi / 5) - 0.8090| ≤ 0.00005 ∧ |Real.cos (Real.pi / 6) - 0.8660| ≤ 0.00005 ∧
    |Real.cos (Real.pi / 7) - 0.9010| ≤ 0.00005 := by
  refine ⟨by rw [Real.cos_pi_div_three]; norm_num, ?_, ?_, ?_, cos_pi_div_seven⟩
  · have h1 : (1.4141 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Real.cos_pi_div_four, abs_le]; constructor <;> linarith
  · have h1 : (2.2360 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Real.cos_pi_div_five, abs_le]; constructor <;> linarith
  · have h1 : (1.7320 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Real.cos_pi_div_six, abs_le]; constructor <;> linarith

/-- The column `(1 - r_m) m²` of Table 1, to three decimals. -/
theorem table1_last :
    |(1 - rate 3) * 3 ^ 2 - 5.706| ≤ 0.0005 ∧ |(1 - rate 4) * 4 ^ 2 - 5.443| ≤ 0.0005 ∧
    |(1 - rate 5) * 5 ^ 2 - 5.435| ≤ 0.0005 ∧ |(1 - rate 6) * 6 ^ 2 - 5.427| ≤ 0.0005 ∧
    |(1 - rate 7) * 7 ^ 2 - 5.423| ≤ 0.0005 := by
  obtain ⟨a3, b3⟩ := table3
  obtain ⟨a4, b4⟩ := table4
  obtain ⟨a5, b5⟩ := table5
  obtain ⟨a6, b6⟩ := table6
  obtain ⟨a7, b7⟩ := table7
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The comparison below Question 2: `(1 - cos(π/m)) m² → π²/2`. -/
theorem cos_limit :
    Tendsto (fun m : ℕ => (1 - Real.cos (Real.pi / m)) * (m : ℝ) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 2)) := by
  have h1 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h1
  have h2 : Tendsto (fun m : ℕ => Real.pi / 2 / (m : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have := Real.pi_pos
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have h3 := ((h1.comp h2).pow 2).mul_const (Real.pi ^ 2 / 2)
  rw [one_pow, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  have e : Real.cos (Real.pi / m) = 1 - 2 * Real.sin (Real.pi / 2 / m) ^ 2 := by
    rw [show Real.pi / m = 2 * (Real.pi / 2 / m) by field_simp, Real.cos_two_mul, Real.cos_sq']
    ring
  simp only [Function.comp_apply]
  rw [e]
  field_simp
  ring

end Insider
