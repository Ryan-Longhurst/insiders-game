/-
The straight end pieces used in the proof of Theorem 15: the eigenfunction is linear on `[0,1]` and
on `[m-1,m]`.
-/
import Insider.Main

namespace Insider

variable {m : ℕ} {φ : ℝ → ℝ} {r : ℝ}

/-- If `c g ≤ f` always implies `c g ≤ r f` (for `c ≤ b`), then `b g ≤ r f`. -/
theorem end_iterate {f g : ℝ → ℝ} {a b : ℝ} (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b)
    (g0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g z) (h0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, a * g z ≤ f z)
    (step : ∀ c, 0 ≤ c → c ≤ b → (∀ z ∈ Set.Icc (0 : ℝ) 1, c * g z ≤ f z) →
      ∀ z ∈ Set.Icc (0 : ℝ) 1, c * g z ≤ r * f z) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, b * g z ≤ r * f z := by
  have main : ∀ n : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, min (a / r ^ n) b * g z ≤ f z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (g0 z hz)) ?_
      rw [pow_zero, div_one]; exact h0 z hz
    | succ n ih =>
      intro z hz
      have c0 : 0 ≤ min (a / r ^ n) b := le_min (div_pos ha (pow_pos hr n)).le hb.le
      have h1 := step _ c0 (min_le_right _ _) ih z hz
      have h2 : r * min (a / r ^ (n + 1)) b ≤ min (a / r ^ n) b := by
        refine le_min ?_ ?_
        · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le).trans (le_of_eq ?_)
          rw [pow_succ]; field_simp
        · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans ?_
          exact mul_le_of_le_one_left hb.le hr1.le
      refine le_of_mul_le_mul_left ?_ hr
      have h3 := mul_le_mul_of_nonneg_right h2 (g0 z hz)
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hb) hr1
  have h1 : min (a / r ^ n) b = b := by
    refine min_eq_right ?_
    rw [le_div_iff₀ (pow_pos hr n)]
    rw [lt_div_iff₀ hb] at hn
    linarith
  have h2 := main n
  rw [h1] at h2
  exact step b hb.le le_rfl h2

/-- On `[0,1]` the eigenfunction is linear. -/
theorem Eigen.linear_left (hm : 3 ≤ m) (hr : 0 < r) (hr1 : r < 1) (h : Eigen m r φ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = φ 1 * x := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a, ha, hφa⟩ := h.slope_zero
  have sub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) m := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, le_rfl, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) (f := fun X => φ X / X)
    ((h.inK.cont.mono sub).div continuousOn_id fun X hX => by
      exact (by linarith [hX.1] : (0 : ℝ) < X).ne')
  have t0 : 0 < t := by linarith [ht.1]
  have hφt : 0 < φ t := h.pos t t0 (by linarith [ht.2])
  obtain ⟨b, hb⟩ : ∃ b, b = φ t / t := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact div_pos hφt t0
  have hbX : ∀ X ∈ Set.Icc (1 : ℝ) 2, b * X ≤ φ X := fun X hX => by
    have h1 := isMinOn_iff.1 hmin X hX
    rw [hb, ← le_div_iff₀ (by linarith [hX.1])]; exact h1
  have hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, LAt m 0 φ x = r * φ x := fun x hx => by
    have := h.eq 0 (by omega) x hx
    rwa [Nat.cast_zero, zero_add] at this
  have low : ∀ x ∈ Set.Icc (0 : ℝ) 1, b * x ≤ r * φ x := by
    refine end_iterate (f := φ) (g := fun x => x) hr hr1 ha b0 (fun z hz => hz.1) hφa ?_
    intro c c0 cb hc x hx
    have : Nonempty (LPlan m 0 x) := ⟨LPlan.stay hx⟩
    rw [← hL x hx]
    refine le_ciInf fun Q => ?_
    obtain ⟨s0, s1⟩ := Q.s_mem
    obtain ⟨v0, v1⟩ := Q.v_mem
    have hA := Q.low rfl
    have hmean := Q.mean
    have e1 := mul_le_mul_of_nonneg_left (hc Q.s ⟨s0, s1⟩) Q.B_nonneg
    have e2 : c * (1 + Q.v) ≤ φ (1 + Q.v) :=
      (mul_le_mul_of_nonneg_right cb (by linarith)).trans
        (hbX _ ⟨by linarith, by linarith⟩)
    have e3 := mul_le_mul_of_nonneg_left e2 Q.C_nonneg
    unfold LPlan.cost
    rw [hA] at hmean ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul, neg_zero] at hmean ⊢
    have e4 : c * x = Q.B * (c * Q.s) + Q.C * (c * (1 + Q.v)) := by
      linear_combination (-c) * hmean
    linarith
  have upp : ∀ x ∈ Set.Icc (0 : ℝ) 1, r * φ x ≤ b * x := by
    intro x hx
    have p0 : 0 ≤ x / t := div_nonneg hx.1 t0.le
    have p1 : x / t ≤ 1 := by rw [div_le_one t0]; linarith [hx.2, ht.1]
    have pt : x / t * t = x := div_mul_cancel₀ _ t0.ne'
    let Q : LPlan m 0 x :=
      { A := 0, B := 1 - x / t, C := x / t, u := 0, s := 0, v := t - 1
        A_nonneg := le_rfl, B_nonneg := by linarith, C_nonneg := p0
        u_mem := ⟨le_rfl, zero_le_one⟩, s_mem := ⟨le_rfl, zero_le_one⟩
        v_mem := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        sum := by ring
        mean := by linear_combination pt
        P1 := by rw [add_sub_cancel, pt]
        P2 := by linarith [hx.2]
        low := fun _ => rfl
        high := fun h => by omega }
    have h1 := LAt_le_cost (by omega) h.inK.nonneg Q
    rw [hL x hx] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [LPlan.cost, Q, Nat.cast_zero, zero_add, h.inK.zero, add_sub_cancel]
    rw [hb]; ring
  intro x hx
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 := le_antisymm (upp x hx) (low x hx)
  have e2 := le_antisymm (upp 1 i1) (low 1 i1)
  refine mul_left_cancel₀ hr.ne' ?_
  linear_combination e1 - x * e2

/-- On `[m-1,m]` the eigenfunction is linear. -/
theorem Eigen.linear_right (hm : 3 ≤ m) (hr : 0 < r) (hr1 : r < 1) (h : Eigen m r φ) :
    ∀ x ∈ Set.Icc ((m : ℝ) - 1) m, φ x = φ (m - 1) * (m - x) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hkm : (m : ℝ) = k + 1 := by rw [hk]; push_cast; ring
  obtain ⟨a, ha, hφa⟩ := h.slope_top
  have sub : Set.Icc ((k : ℝ) - 1) k ⊆ Set.Icc (0 : ℝ) m := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨k, by linarith, le_rfl⟩ : (Set.Icc ((k : ℝ) - 1) k).Nonempty) (f := fun X => φ X / (m - X))
    ((h.inK.cont.mono sub).div (continuousOn_const.sub continuousOn_id) fun X hX => by
      exact (by linarith [hX.2] : (0 : ℝ) < m - X).ne')
  have t0 : 0 < m - t := by linarith [ht.2]
  have hφt : 0 < φ t := h.pos t (by linarith [ht.1]) (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = φ t / (m - t) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact div_pos hφt t0
  have hbX : ∀ X ∈ Set.Icc ((k : ℝ) - 1) k, b * (m - X) ≤ φ X := fun X hX => by
    have h1 := isMinOn_iff.1 hmin X hX
    rw [hb, ← le_div_iff₀ (by linarith [hX.2])]; exact h1
  have hL := h.eq k (by omega)
  have low : ∀ z ∈ Set.Icc (0 : ℝ) 1, b * (1 - z) ≤ r * φ (k + z) := by
    refine end_iterate (f := fun z => φ (k + z)) (g := fun z => 1 - z) hr hr1 ha b0
      (fun z hz => by linarith [hz.2]) (fun z hz => ?_) ?_
    · have := hφa (k + z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rwa [show (m : ℝ) - (k + z) = 1 - z by rw [hkm]; ring] at this
    intro c c0 cb hc z hz
    have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
    show c * (1 - z) ≤ r * φ (k + z)
    rw [← hL z hz]
    refine le_ciInf fun Q => ?_
    obtain ⟨u0, u1⟩ := Q.u_mem
    obtain ⟨s0, s1⟩ := Q.s_mem
    have hC := Q.high hk.symm
    have hmean := Q.mean
    have hsum := Q.sum
    have e1 : Q.B * (c * (1 - Q.s)) ≤ Q.B * φ (k + Q.s) :=
      mul_le_mul_of_nonneg_left (hc Q.s ⟨s0, s1⟩) Q.B_nonneg
    have e2 : c * (1 + Q.u) ≤ φ (k - Q.u) := by
      have := hbX (k - Q.u) ⟨by linarith, by linarith⟩
      rw [show (m : ℝ) - (k - Q.u) = 1 + Q.u by rw [hkm]; ring] at this
      exact (mul_le_mul_of_nonneg_right cb (by linarith)).trans this
    have e3 := mul_le_mul_of_nonneg_left e2 Q.A_nonneg
    unfold LPlan.cost
    rw [hC] at hmean hsum ⊢
    have e4 : c * (1 - z) = Q.A * (c * (1 + Q.u)) + Q.B * (c * (1 - Q.s)) := by
      linear_combination c * hmean - c * hsum
    linarith
  have upp : ∀ z ∈ Set.Icc (0 : ℝ) 1, r * φ (k + z) ≤ b * (1 - z) := by
    intro z hz
    have p0 : 0 ≤ (1 - z) / (m - t) := div_nonneg (by linarith [hz.2]) t0.le
    have p1 : (1 - z) / (m - t) ≤ 1 := by rw [div_le_one t0]; linarith [hz.1, ht.2]
    have pt : (1 - z) / (m - t) * (m - t) = 1 - z := div_mul_cancel₀ _ t0.ne'
    have pt' : (1 - z) / (m - t) * (k + 1 - t) = 1 - z := by rw [← hkm]; exact pt
    let Q : LPlan m k z :=
      { A := (1 - z) / (m - t), B := 1 - (1 - z) / (m - t), C := 0, u := k - t, s := 1, v := 0
        A_nonneg := p0, B_nonneg := by linarith, C_nonneg := le_rfl
        u_mem := ⟨by linarith [ht.2], by linarith [ht.1]⟩, s_mem := ⟨zero_le_one, le_rfl⟩
        v_mem := ⟨le_rfl, zero_le_one⟩
        sum := by ring
        mean := by linear_combination -pt'
        P1 := by linarith [hz.1]
        P2 := by linarith
        low := fun h => by omega
        high := fun _ => rfl }
    have h1 := LAt_le_cost (by omega) h.inK.nonneg Q
    rw [hL z hz] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [LPlan.cost, Q]
    rw [show (k : ℝ) - (k - t) = t by ring, ← hkm, h.inK.top, hb]; ring
  intro x hx
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e1 := le_antisymm (upp _ hz) (low _ hz)
  have e2 := le_antisymm (upp 0 i0) (low 0 i0)
  rw [add_sub_cancel] at e1
  rw [add_zero] at e2
  rw [show (m : ℝ) - 1 = k by rw [hkm]; ring]
  refine mul_left_cancel₀ hr.ne' ?_
  rw [hkm]
  linear_combination e1 - (k + 1 - x) * e2

/-- **The straight end pieces**: the eigenfunction of Theorem 13 is linear on `[0,1]` and on
`[m-1,m]`. -/
theorem straight_ends (hm : 3 ≤ m) (h : Eigen m (rate m) φ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = φ 1 * x) ∧
    ∀ x ∈ Set.Icc ((m : ℝ) - 1) m, φ x = φ (m - 1) * (m - x) := by
  obtain ⟨h0, h1⟩ := rate_bounds hm
  have hr : 0 < rate m := by linarith
  have hr1 := h1.trans_le (Real.cos_le_one _)
  exact ⟨h.linear_left hm hr hr1, h.linear_right hm hr hr1⟩

end Insider
