/-
The rates of Table 1, the exact value of `r_3`, and two consequences of Theorem 1:
`V_n → W`, and `(W - V_n)(x)^(1/n) → r_m`.
-/
import Insider.Main
import Insider.ThreeBidsLower
import Insider.Cert3
import Insider.Cert4
import Insider.Cert5
import Insider.Cert6
import Insider.Cert7
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Topology

namespace Insider

/-- **Table 1**, `m = 3`. -/
theorem table3 : rate 3 ∈ Set.Icc (0.3660254037842 : ℝ) 0.3660254038479 :=
  rate3.rate_mem (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1**, `m = 4`. -/
theorem table4 : rate 4 ∈ Set.Icc (0.6598373727172 : ℝ) 0.6598373727515 :=
  rate4.rate_mem (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1**, `m = 5`. -/
theorem table5 : rate 5 ∈ Set.Icc (0.7825922199764 : ℝ) 0.7825922199984 :=
  rate5.rate_mem (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1**, `m = 6`. -/
theorem table6 : rate 6 ∈ Set.Icc (0.8492569180557 : ℝ) 0.8492569193135 :=
  rate6.rate_mem (by norm_num) (by norm_num) (by norm_num)

/-- **Table 1**, `m = 7`. -/
theorem table7 : rate 7 ∈ Set.Icc (0.8893261960192 : ℝ) 0.8893261972537 :=
  rate7.rate_mem (by norm_num) (by norm_num) (by norm_num)

/-- `V_n` converges to `W`, uniformly on `[0,m]`. -/
theorem V_tendsto_W {m : ℕ} (hm : 3 ≤ m) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) m, |W m x - V m n x| ≤ ε := by
  intro ε hε
  obtain ⟨r, φ, r0, r1, -, hK, -, -, -, c, C, -, hC, H⟩ := theorem1 hm
  obtain ⟨M, hM⟩ := hK.exists_bound
  have hM0 := hK.bound_nonneg hM
  have h1 : Tendsto (fun n : ℕ => C * r ^ n * M) atTop (𝓝 (C * 0 * M)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul C).mul_const M
  rw [mul_zero, zero_mul] at h1
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max N 1, fun n hn x hx => ?_⟩
  have h2 := H n ((le_max_right _ _).trans hn) x hx
  have h3 := V_le_W (by omega) n x hx
  rw [abs_of_nonneg (by linarith)]
  have h4 := mul_le_mul_of_nonneg_left (hM x hx) (mul_nonneg hC.le (pow_nonneg r0.le n))
  exact h2.2.trans (h4.trans (hN n ((le_max_left _ _).trans hn)).le)

/-- The remark after Theorem 1: `(W - V_n)(x)^(1/n) → r_m` at every belief strictly between `0`
and `m`. -/
theorem root_limit {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (x0 : 0 < x) (xm : x < m) :
    Tendsto (fun n : ℕ => (W m x - V m n x) ^ (1 / (n : ℝ))) atTop (𝓝 (rate m)) := by
  obtain ⟨ψ, hψ, a, b, ha, hb, H⟩ := rate_spec hm
  have hr : 0 < rate m := by linarith [(rate_bounds hm).1]
  have hp := hψ x x0 xm
  have key : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => (c * rate m ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 (rate m)) := by
    intro c hc
    have h1 : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
    rw [Real.rpow_zero] at h1
    have h2 := h1.mul_const (rate m)
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.mul_rpow hc.le (pow_nonneg hr.le n), one_div,
      Real.pow_rpow_inv_natCast hr.le (by omega)]
  have hx : x ∈ Set.Icc (0 : ℝ) m := ⟨x0.le, xm.le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (key (a * ψ x) (mul_pos ha hp))
    (key (b * ψ x) (mul_pos hb hp)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Real.rpow_le_rpow (mul_nonneg (mul_pos ha hp).le (pow_nonneg hr.le n)) ?_
      (by positivity)
    linarith [(H n hn x hx).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Real.rpow_le_rpow (sub_nonneg.2 (V_le_W (by omega) n x hx)) ?_ (by positivity)
    linarith [(H n hn x hx).2]

/-- `φ` for `m = 3` is positive inside `(0,3)`. -/
theorem phi3_pos {x : ℝ} (x0 : 0 < x) (x3 : x < 3) : 0 < phi3 x := by
  have h := lemma10 (m := 3) le_rfl (x := x) ⟨x0.le, by push_cast; linarith⟩
  have h2 := proposition16_upper 1 x ⟨x0.le, x3.le⟩
  have h3 : 0 < min x (((3 : ℕ) : ℝ) - x) := lt_min x0 (by push_cast; linarith)
  have h4 : 0 < min x (((3 : ℕ) : ℝ) - x) / (2 * ((3 : ℕ) : ℝ)) := by positivity
  have h5 : 0 < ((√3 - 1) / 2 : ℝ) := by
    have : (1 : ℝ) < √3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  rw [pow_one, rho3] at h2
  push_cast at h h2
  push_cast at h4
  by_contra hcon
  push Not at hcon
  have := mul_nonpos_of_nonneg_of_nonpos h5.le hcon
  linarith

/-- **Proposition 16**: `r_3 = (√3 - 1)/2`. -/
theorem rate_three : rate 3 = (√3 - 1) / 2 := by
  have h1 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h2 : 1 / √3 < 1 := by rw [div_lt_one (by linarith)]; exact h1
  refine (rate_unique (by norm_num) (by linarith) ?_).symm
  refine ⟨phi3, fun x x0 x3 => phi3_pos x0 (by exact_mod_cast x3), 1 - 1 / √3, 1, by linarith,
    one_pos, fun n hn x hx => ?_⟩
  have := proposition16 hn (x := x) (by simpa using hx)
  rwa [one_mul]

end Insider
