/-
Section 6 of the paper: Proposition 16, the case `m = 3`, with explicit constants.
-/
import Insider.Rates
import Insider.Mix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open Finset

namespace Insider

/-- The rate for three bids, `ρ = (√3 - 1)/2`. -/
noncomputable def rho3 : ℝ := (√3 - 1) / 2

/-- The function `φ` of Section 6: linear between `0, 1, √3, 2, 3`. The values at these points
are in `phi3_values`. -/
noncomputable def phi3 (x : ℝ) : ℝ :=
  if x ≤ 1 then (1 + √3 / 3) * x
  else if x ≤ √3 then 1 + (3 + √3) / 6 * (√3 - x)
  else if x ≤ 2 then 1 + (2 + 4 * √3 / 3) * (x - √3)
  else (1 + 2 * √3 / 3) * (3 - x)

theorem sq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem s3_lo : (1.7320508 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem s3_hi : √3 < (1.7320509 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem inv_s3 : 1 / √3 = √3 / 3 := by
  have := sq3
  have h : √3 ≠ 0 := by have := s3_lo; linarith
  field_simp; linarith

theorem phi3_eq1 {x : ℝ} (h : x ≤ 1) : phi3 x = (1 + √3 / 3) * x := by simp [phi3, h]

theorem phi3_eq2 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ √3) :
    phi3 x = 1 + (3 + √3) / 6 * (√3 - x) := by
  rcases h1.eq_or_lt with h | h
  · subst h; rw [phi3_eq1 le_rfl]; linear_combination (-1 / 6 : ℝ) * sq3
  · simp [phi3, h.not_ge, h2]

theorem phi3_eq3 {x : ℝ} (h1 : √3 ≤ x) (h2 : x ≤ 2) :
    phi3 x = 1 + (2 + 4 * √3 / 3) * (x - √3) := by
  have h3 := s3_lo
  rcases h1.eq_or_lt with h | h
  · subst h; rw [phi3_eq2 (by linarith) le_rfl]; ring
  · simp [phi3, h.not_ge, h2, show ¬ x ≤ 1 by linarith]

theorem phi3_eq4 {x : ℝ} (h1 : 2 ≤ x) : phi3 x = (1 + 2 * √3 / 3) * (3 - x) := by
  have h3 := s3_hi
  rcases h1.eq_or_lt with h | h
  · subst h; rw [phi3_eq3 (by linarith) le_rfl]; linear_combination (-4 / 3 : ℝ) * sq3
  · simp [phi3, h.not_ge, show ¬ x ≤ 1 by linarith, show ¬ x ≤ √3 by linarith]

/-- The table of values in Section 6. -/
theorem phi3_values : phi3 0 = 0 ∧ phi3 1 = 1 + 1 / √3 ∧ phi3 √3 = 1 ∧ phi3 2 = 1 + 2 / √3 ∧
    phi3 3 = 0 := by
  have h3 := s3_lo
  have h4 := s3_hi
  have h5 : 2 / √3 = 2 * √3 / 3 := by rw [div_eq_mul_one_div, inv_s3]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [phi3_eq1 (by norm_num)]; ring
  · rw [phi3_eq1 le_rfl, inv_s3]; ring
  · rw [phi3_eq3 le_rfl (by linarith)]; ring
  · rw [phi3_eq4 le_rfl, h5]; ring
  · rw [phi3_eq4 (by norm_num)]; ring

theorem phi3_continuous : Continuous phi3 := by
  have h3 := s3_lo
  have h4 := s3_hi
  unfold phi3
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_) continuous_id continuous_const ?_
  · intro x hx; subst hx; linear_combination (-4 / 3 : ℝ) * sq3
  · intro x hx; subst hx; simp [show √3 ≤ 2 by linarith]
  · intro x hx; subst hx
    rw [ite_eq_left (by linarith)]; linear_combination (-1 / 6 : ℝ) * sq3

theorem phi3_nonneg {x : ℝ} (h0 : 0 ≤ x) (h3 : x ≤ 3) : 0 ≤ phi3 x := by
  have h5 := s3_lo
  rcases le_total x 1 with h | h
  · rw [phi3_eq1 h]; positivity
  rcases le_total x √3 with h' | h'
  · rw [phi3_eq2 h h']; have := mul_nonneg (by linarith : 0 ≤ (3 + √3) / 6) (sub_nonneg.2 h')
    linarith
  rcases le_total x 2 with h'' | h''
  · rw [phi3_eq3 h' h'']
    have := mul_nonneg (by linarith : 0 ≤ 2 + 4 * √3 / 3) (sub_nonneg.2 h')
    linarith
  · rw [phi3_eq4 h'']; exact mul_nonneg (by linarith) (by linarith)

/-- `φ` is in the class `𝒦`. -/
theorem phi3_inK : InK 3 phi3 where
  cont := phi3_continuous.continuousOn
  nonneg x hx := phi3_nonneg hx.1 (by simpa using hx.2)
  zero := phi3_values.1
  top := by simpa using phi3_values.2.2.2.2
  convex k hk := by
    have h3 := s3_lo
    have h4 := s3_hi
    have aff : ∀ c d : ℝ, ConvexOn ℝ Set.univ fun x : ℝ => c + d * x := fun c d =>
      ⟨convex_univ, fun x _ y _ a b _ _ hab => by
        simp only [smul_eq_mul]
        exact le_of_eq (by linear_combination (-c) * hab)⟩
    interval_cases k
    · refine ((aff 0 (1 + √3 / 3)).subset (Set.subset_univ _) (convex_Icc _ _)).congr ?_
      intro x hx
      rw [phi3_eq1 (by simpa using hx.2)]; ring
    · refine (((aff (1 + (3 + √3) / 6 * √3) (-((3 + √3) / 6))).sup
        (aff (1 - (2 + 4 * √3 / 3) * √3) (2 + 4 * √3 / 3))).subset (Set.subset_univ _)
        (convex_Icc _ _)).congr ?_
      intro x hx
      have hx1 : 1 ≤ x := by simpa using hx.1
      have hx2 : x ≤ 2 := by have := hx.2; push_cast at this; linarith
      have p1 : 0 ≤ (3 + √3) / 6 := by linarith
      have p2 : 0 ≤ 2 + 4 * √3 / 3 := by linarith
      simp only [Pi.sup_apply]
      rcases le_total x √3 with h | h
      · rw [phi3_eq2 hx1 h, sup_eq_left.2]
        · ring
        · nlinarith [mul_nonneg p1 (sub_nonneg.2 h), mul_nonneg p2 (sub_nonneg.2 h)]
      · rw [phi3_eq3 h hx2, sup_eq_right.2]
        · ring
        · nlinarith [mul_nonneg p1 (sub_nonneg.2 h), mul_nonneg p2 (sub_nonneg.2 h)]
    · refine ((aff ((1 + 2 * √3 / 3) * 3) (-(1 + 2 * √3 / 3))).subset (Set.subset_univ _)
        (convex_Icc _ _)).congr ?_
      intro x hx
      rw [phi3_eq4 (by simpa using hx.1)]; ring

/-! ### The insider's side: `L φ ≤ ρ φ` -/

variable {m k : ℕ}

/-- If two lossless plans at `z₁ < z₂` cost at most the height of a line, so does the best
lossless plan at every `z` between them. -/
theorem LAt_le_line {φ : ℝ → ℝ} (hφ : InK m φ) (hk : k < m) {z₁ z₂ z c₀ c₁ : ℝ}
    (Q₁ : LPlan m k z₁) (Q₂ : LPlan m k z₂) (h₁ : Q₁.cost φ ≤ c₀ + c₁ * z₁)
    (h₂ : Q₂.cost φ ≤ c₀ + c₁ * z₂) (h12 : z₁ < z₂) (hz : z ∈ Set.Icc z₁ z₂) :
    LAt m k φ z ≤ c₀ + c₁ * z := by
  have hd : 0 < z₂ - z₁ := sub_pos.2 h12
  have hp : 0 ≤ (z₂ - z) / (z₂ - z₁) := div_nonneg (sub_nonneg.2 hz.2) hd.le
  have hq : 0 ≤ (z - z₁) / (z₂ - z₁) := div_nonneg (sub_nonneg.2 hz.1) hd.le
  have hpq : (z₂ - z) / (z₂ - z₁) + (z - z₁) / (z₂ - z₁) = 1 := by field_simp; ring
  have he : (z₂ - z) / (z₂ - z₁) * z₁ + (z - z₁) / (z₂ - z₁) * z₂ = z := by field_simp; ring
  obtain ⟨Q, hQ⟩ := LPlan.mix hφ hk hp hq hpq Q₁ Q₂
  have h3 := (LAt_le_cost hk hφ.nonneg Q).trans hQ
  rw [he] at h3
  have h4 := mul_le_mul_of_nonneg_left h₁ hp
  have h5 := mul_le_mul_of_nonneg_left h₂ hq
  refine h3.trans ((add_le_add h4 h5).trans (le_of_eq ?_))
  linear_combination c₀ * hpq + c₁ * he

theorem L_phi3_le : ∀ k < 3, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt 3 k phi3 z ≤ rho3 * phi3 (k + z) := by
  have hs := sq3
  have h3 := s3_lo
  have h4 := s3_hi
  obtain ⟨v0, v1, v2, v3, v4⟩ := phi3_values
  have v1' : phi3 1 = 1 + √3 / 3 := by rw [v1, inv_s3]
  intro k hk z hz
  interval_cases k
  · -- `[0,1]`: from `0` stay, from `1` go to `0` or `√3`
    let Q₁ : LPlan 3 0 0 := LPlan.stay ⟨le_rfl, zero_le_one⟩
    let Q₂ : LPlan 3 0 1 :=
      { A := 0, B := 1 - √3 / 3, C := √3 / 3, u := 0, s := 0, v := √3 - 1
        A_nonneg := le_rfl, B_nonneg := by linarith, C_nonneg := by linarith
        u_mem := by simp, s_mem := by simp, v_mem := ⟨by linarith, by linarith⟩
        sum := by ring, mean := by linear_combination (1 / 3 : ℝ) * hs
        P1 := by linarith, P2 := by simp, low := fun _ => rfl, high := by simp }
    have c1 : Q₁.cost phi3 = 0 := by simp [Q₁, LPlan.stay, LPlan.cost, v0]
    have c2 : Q₂.cost phi3 = √3 / 3 := by simp [Q₂, LPlan.cost, v0, v2]
    have := LAt_le_line phi3_inK hk (c₀ := 0) (c₁ := √3 / 3) Q₁ Q₂ (by rw [c1]; simp)
      (by rw [c2]; simp) zero_lt_one hz
    refine this.trans (le_of_eq ?_)
    rw [phi3_eq1 (by simpa using hz.2)]
    unfold rho3; push_cast
    linear_combination (-z / 6) * hs
  · let Q₁ : LPlan 3 1 0 :=
      { A := 1 - √3 / 3, B := √3 / 3, C := 0, u := 1, s := √3 - 1, v := 0
        A_nonneg := by linarith, B_nonneg := by linarith, C_nonneg := le_rfl
        u_mem := by simp, s_mem := ⟨by linarith, by linarith⟩, v_mem := by simp
        sum := by ring, mean := by linear_combination (1 / 3 : ℝ) * hs
        P1 := by simp, P2 := by linarith, low := by simp, high := by simp }
    let Q₂ : LPlan 3 1 (√3 - 1) :=
      { A := 2 - √3, B := (√3 - 1) / 2, C := (√3 - 1) / 2, u := 1, s := √3 - 1, v := 1
        A_nonneg := by linarith, B_nonneg := by linarith, C_nonneg := by linarith
        u_mem := by simp, s_mem := ⟨by linarith, by linarith⟩, v_mem := by simp
        sum := by ring, mean := by linear_combination (1 / 2 : ℝ) * hs
        P1 := by linarith, P2 := by linarith, low := by simp, high := by simp }
    let Q₃ : LPlan 3 1 1 :=
      { A := 0, B := (3 + √3) / 6, C := (3 - √3) / 6, u := 0, s := √3 - 1, v := 1
        A_nonneg := le_rfl, B_nonneg := by linarith, C_nonneg := by linarith
        u_mem := by simp, s_mem := ⟨by linarith, by linarith⟩, v_mem := by simp
        sum := by ring, mean := by linear_combination (1 / 6 : ℝ) * hs
        P1 := by linarith, P2 := by simp, low := by simp, high := by simp }
    have n3 : phi3 (1 + 1 + 1) = 0 := by norm_num [v4]
    have c1 : Q₁.cost phi3 = √3 / 3 := by simp [Q₁, LPlan.cost, v0, v2]
    have c2 : Q₂.cost phi3 = (√3 - 1) / 2 := by simp [Q₂, LPlan.cost, v0, v2, n3]
    have c3 : Q₃.cost phi3 = (3 + √3) / 6 := by simp [Q₃, LPlan.cost, v2, n3]
    rcases le_total z (√3 - 1) with h | h
    · -- `[1, √3]`
      have := LAt_le_line phi3_inK hk (c₀ := √3 / 3)
        (c₁ := -(√3 / 6)) Q₁ Q₂ (by rw [c1]; simp)
        (by rw [c2]; linarith) (by linarith) ⟨hz.1, h⟩
      refine this.trans (le_of_eq ?_)
      rw [phi3_eq2 (by push_cast; linarith [hz.1]) (by push_cast; linarith)]
      unfold rho3; push_cast
      linear_combination (-(√3 + 2 - (1 + z)) / 12) * hs
    · -- `[√3, 2]`
      have := LAt_le_line phi3_inK hk (c₀ := (√3 - 1) / 2 - (1 + √3 / 3) * (√3 - 1))
        (c₁ := 1 + √3 / 3) Q₂ Q₃ (by rw [c2]; linarith)
        (by rw [c3]; linarith) (by linarith) ⟨h, hz.2⟩
      refine this.trans (le_of_eq ?_)
      rw [phi3_eq3 (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])]
      unfold rho3; push_cast
      linear_combination (2 / 3 * √3 - 2 / 3 * (1 + z)) * hs
  · -- `[2,3]`
    let Q₁ : LPlan 3 2 0 :=
      { A := (3 + √3) / 6, B := (3 - √3) / 6, C := 0, u := 2 - √3, s := 1, v := 0
        A_nonneg := by linarith, B_nonneg := by linarith, C_nonneg := le_rfl
        u_mem := ⟨by linarith, by linarith⟩, s_mem := by simp, v_mem := by simp
        sum := by ring, mean := by linear_combination (1 / 6 : ℝ) * hs
        P1 := by simp, P2 := by nlinarith, low := by simp, high := by simp }
    let Q₂ : LPlan 3 2 1 := LPlan.stay ⟨zero_le_one, le_rfl⟩
    have n3 : phi3 (2 + 1) = 0 := by norm_num [v4]
    have c1 : Q₁.cost phi3 = (3 + √3) / 6 := by simp [Q₁, LPlan.cost, v2, n3]
    have c2 : Q₂.cost phi3 = 0 := by simp [Q₂, LPlan.stay, LPlan.cost, n3]
    have := LAt_le_line phi3_inK hk (c₀ := (3 + √3) / 6) (c₁ := -((3 + √3) / 6)) Q₁ Q₂
      (by rw [c1]; simp) (by rw [c2]; linarith) zero_lt_one hz
    refine this.trans (le_of_eq ?_)
    rw [phi3_eq4 (by push_cast; linarith [hz.1])]
    unfold rho3; push_cast
    linear_combination (-(1 - z) / 3) * hs

/-- `W ≤ φ`. -/
theorem W_le_phi3 : ∀ X ∈ Set.Icc (0 : ℝ) (3 : ℕ), W 3 X ≤ 1 * phi3 X := by
  intro X hX
  have hX3 : X ≤ 3 := by simpa using hX.2
  have h3 := s3_lo
  have w0 := W_le_wline 3 0 X
  have w1 := W_le_wline 3 1 X
  have w2 := W_le_wline 3 2 X
  unfold wline at w0 w1 w2; norm_num at w0 w1 w2
  rw [one_mul]
  rcases le_total X 1 with h | h
  · rw [phi3_eq1 h]; nlinarith [hX.1]
  rcases le_total X √3 with h' | h'
  · rw [phi3_eq2 h h']; have := mul_nonneg (by linarith : 0 ≤ (3 + √3) / 6) (sub_nonneg.2 h')
    linarith
  rcases le_total X 2 with h'' | h''
  · rw [phi3_eq3 h' h'']
    have := mul_nonneg (by linarith : 0 ≤ 2 + 4 * √3 / 3) (sub_nonneg.2 h')
    linarith
  · rw [phi3_eq4 h'']; nlinarith

/-- **Proposition 16, right-hand inequality** (it also holds for `n = 0`). -/
theorem proposition16_upper (n : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 3, W 3 x - V 3 n x ≤ rho3 ^ n * phi3 x := by
  have h3 := s3_lo
  have := corollary9a (m := 3) (by norm_num) phi3_inK.nonneg
    (ρ := rho3) (C := 1) (by unfold rho3; linarith) zero_le_one L_phi3_le W_le_phi3 n
  intro x hx
  simpa using this x (by simpa using hx)

end Insider
