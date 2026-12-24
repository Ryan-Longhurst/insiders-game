/-
Lemma 12 (behaviour of `L φ` at the two ends of `I_k`) and Theorem 8.
-/
import Insider.Duality

open Finset

namespace Insider

variable {m k : ℕ} {z : ℝ} {φ : ℝ → ℝ}

/-! ### The two ends of `I_k` (Lemma 12) -/

/-- **Lemma 12, left end** (with the better constant `2M`): `L φ (k) ≤ L φ (k + z) + 2 M z`. -/
theorem LAt_left (hφ : InK m φ) (hk : k < m) {M : ℝ} (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : LAt m k φ 0 ≤ LAt m k φ z + 2 * M * z := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  suffices H : ∀ Q : LPlan m k z, LAt m k φ 0 - 2 * M * z ≤ Q.cost φ by
    have : LAt m k φ 0 - 2 * M * z ≤ LAt m k φ z := le_ciInf H
    linarith
  intro Q
  have hc := Q.cost_nonneg hk hφ.nonneg
  have hMz := mul_nonneg hM0 hz.1
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have h1 := LAt_le_cost hk hφ.nonneg (LPlan.stay (m := m) (k := k) (z := 0) (by simp))
    have h2 : (LPlan.stay (m := m) (k := k) (z := 0) (by simp)).cost φ = 0 := by
      simp [LPlan.stay, LPlan.cost, h0, hφ.zero]
    linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have hv := Q.v_mem.1
    have hmean := Q.mean
    have hP1 := Q.P1
    have hC1 := mul_nonneg Q.C_nonneg hv
    have hCz : Q.C ≤ z := by linarith
    -- move the mass of bid `k+1` to the point `k`
    obtain ⟨y, ⟨y0, y1⟩, ye, yc⟩ := merge (hφ.convex k hk) Q.B_nonneg Q.C_nonneg
      (X := k + Q.s) (Y := k) ⟨by linarith [Q.s_mem.1], by linarith [Q.s_mem.2]⟩
      ⟨le_rfl, by linarith⟩
    let R : Adj m k :=
      { A := Q.A, B := Q.B + Q.C, C := 0, u := Q.u, s := y - k, v := 0
        A_nonneg := Q.A_nonneg, B_nonneg := add_nonneg Q.B_nonneg Q.C_nonneg, C_nonneg := le_rfl
        u_mem := Q.u_mem, s_mem := ⟨by linarith, by linarith⟩, v_mem := by simp
        sum := by linarith [Q.sum], low := Q.low, high := fun _ => rfl }
    have Ravg : R.avg = z - Q.C * (1 + Q.v) := by
      simp only [R, Adj.avg]; linear_combination ye + hmean
    have Rcost : R.cost φ ≤ Q.cost φ + M * z := by
      simp only [R, Adj.cost, LPlan.cost, add_sub_cancel]
      have e1 : Q.C * φ k ≤ M * z := by
        calc Q.C * φ k ≤ Q.C * M :=
              mul_le_mul_of_nonneg_left (hM k ⟨hk0, by linarith⟩) Q.C_nonneg
          _ ≤ z * M := mul_le_mul_of_nonneg_right hCz hM0
          _ = M * z := mul_comm _ _
      have e2 : 0 ≤ Q.C * φ (k + 1 + Q.v) := by
        rcases Nat.lt_or_ge (k + 1) m with h | h
        · have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h
          exact mul_nonneg Q.C_nonneg (hφ.nonneg _ ⟨by linarith, by linarith [Q.v_mem.2]⟩)
        · simp [Q.high (by omega)]
      linarith
    set q := z - Q.C * (1 + Q.v) with hq
    have hq0 : 0 ≤ q := by linarith
    have hqz : q ≤ z := by linarith [Q.C_nonneg]
    have hq1 : 0 < 1 + q := by linarith
    -- mix with the point `k-1`
    obtain ⟨P, p1, p2, p3, p4⟩ := Adj.mix hφ hk (p := 1 / (1 + q)) (q := q / (1 + q))
      (by positivity) (by positivity) (by field_simp) R (Adj.down m k h0 1 (by simp))
    have Rc := R.cost_nonneg hk hφ.nonneg
    have w1 : q / (1 + q) ≤ z := by
      rw [div_le_iff₀ hq1]; nlinarith
    have w2 : 1 / (1 + q) ≤ 1 := by rw [div_le_one hq1]; linarith
    have hd : (Adj.down m k h0 1 (by simp)).cost φ = φ (k - 1) := by simp [Adj.down, Adj.cost]
    have ha : (Adj.down m k h0 1 (by simp)).avg = -1 := by simp [Adj.down, Adj.avg]
    have h5 := P.LAt_le (z := 0) hk hφ.nonneg (by simp)
      (by rw [p3, Ravg, ha]; field_simp; ring) (fun _ => by rw [p2]; simp [R, Adj.down])
      (fun _ => by
        have := mul_le_mul P.u_mem.2 (by linarith [P.sum, P.B_nonneg, P.C_nonneg] : P.A ≤ 1)
          P.A_nonneg zero_le_one
        linarith)
    rw [hd] at p4
    have e3 : q / (1 + q) * φ (k - 1) ≤ z * M :=
      mul_le_mul w1 (hM _ ⟨by linarith, by linarith⟩) (hφ.nonneg _ ⟨by linarith, by linarith⟩) hz.1
    have e4 : 1 / (1 + q) * R.cost φ ≤ 1 * R.cost φ := mul_le_mul_of_nonneg_right w2 Rc
    linarith

/-- **Lemma 12, right end**: if `φ(k) - φ(k-u) ≤ R u` on `I_{k-1}`, then
`L φ (k+1) ≤ L φ (k+1-q) + (M + R) q`. -/
theorem LAt_right (hφ : InK m φ) (hk : k < m) {M R : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hR0 : 0 ≤ R)
    (hR : 0 < k → ∀ u ∈ Set.Icc (0 : ℝ) 1, φ k - φ (k - u) ≤ R * u)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : LAt m k φ 1 ≤ LAt m k φ z + (M + R) * (1 - z) := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  suffices H : ∀ Q : LPlan m k z, LAt m k φ 1 - (M + R) * (1 - z) ≤ Q.cost φ by
    have : LAt m k φ 1 - (M + R) * (1 - z) ≤ LAt m k φ z := le_ciInf H
    linarith
  intro Q
  have hc := Q.cost_nonneg hk hφ.nonneg
  have hMz : 0 ≤ (M + R) * (1 - z) := mul_nonneg (by linarith) (by linarith [hz.2])
  rcases Nat.lt_or_ge (k + 1) m with h0 | h0
  swap
  · have h1 := LAt_le_cost hk hφ.nonneg (LPlan.stay (m := m) (k := k) (z := 1) (by simp))
    have h2 : (LPlan.stay (m := m) (k := k) (z := 1) (by simp)).cost φ = 0 := by
      have : ((k : ℝ) + 1) = m := by exact_mod_cast (by omega : k + 1 = m)
      simp [LPlan.stay, LPlan.cost, this, hφ.top]
    linarith
  · have hk2 : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h0
    have hmean := Q.mean
    have hP2 := Q.P2
    have hAu := mul_nonneg Q.A_nonneg Q.u_mem.1
    -- move the mass of bid `k-1` to the point `k`
    obtain ⟨y, ⟨y0, y1⟩, ye, yc⟩ := merge (hφ.convex k hk) Q.B_nonneg Q.A_nonneg
      (X := k + Q.s) (Y := k) ⟨by linarith [Q.s_mem.1], by linarith [Q.s_mem.2]⟩
      ⟨le_rfl, by linarith⟩
    let P : Adj m k :=
      { A := 0, B := Q.B + Q.A, C := Q.C, u := 0, s := y - k, v := Q.v
        A_nonneg := le_rfl, B_nonneg := add_nonneg Q.B_nonneg Q.A_nonneg, C_nonneg := Q.C_nonneg
        u_mem := by simp, s_mem := ⟨by linarith, by linarith⟩, v_mem := Q.v_mem
        sum := by linarith [Q.sum], low := fun _ => rfl, high := Q.high }
    have Pavg : P.avg = z + Q.A * Q.u := by
      simp only [P, Adj.avg]; linear_combination ye + hmean
    have Pcost : P.cost φ ≤ Q.cost φ + R * (1 - z) := by
      simp only [P, Adj.cost, LPlan.cost, add_sub_cancel]
      have e1 : Q.A * φ k ≤ Q.A * φ (k - Q.u) + R * (1 - z) := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [Q.low h]; exact mul_nonneg hR0 (by linarith [hz.2])
        · have := mul_le_mul_of_nonneg_left (hR h Q.u Q.u_mem) Q.A_nonneg
          have := mul_le_mul_of_nonneg_left hP2 hR0
          linarith
      linarith
    set q := 1 - (z + Q.A * Q.u) with hq
    have hq0 : 0 ≤ q := by linarith
    have hqz : q ≤ 1 - z := by linarith
    have hq1 : 0 < 1 + q := by linarith
    -- mix with the point `k+2`
    obtain ⟨S, p1, p2, p3, p4⟩ := Adj.mix hφ hk (p := 1 / (1 + q)) (q := q / (1 + q))
      (by positivity) (by positivity) (by field_simp) P (Adj.up m k h0 1 (by simp))
    have Pc := P.cost_nonneg hk hφ.nonneg
    have w1 : q / (1 + q) ≤ 1 - z := by
      rw [div_le_iff₀ hq1]; nlinarith
    have w2 : 1 / (1 + q) ≤ 1 := by rw [div_le_one hq1]; linarith
    have hd : (Adj.up m k h0 1 (by simp)).cost φ = φ (k + 1 + 1) := by simp [Adj.up, Adj.cost]
    have ha : (Adj.up m k h0 1 (by simp)).avg = 2 := by simp [Adj.up, Adj.avg]; norm_num
    have hav : S.avg = 1 := by
      rw [p3, Pavg, ha, show z + Q.A * Q.u = 1 - q by rw [hq]; ring]; field_simp; ring
    have hAu0 : S.A * S.u = 0 := by rw [p1]; simp [P, Adj.up]
    have h5 := S.LAt_le (z := 1) hk hφ.nonneg (by simp) hav
      (fun _ => by
        have h6 := mul_nonneg S.B_nonneg S.s_mem.1
        unfold Adj.avg at hav; linarith)
      (fun _ => by rw [hAu0]; norm_num)
    rw [hd] at p4
    have e3 : q / (1 + q) * φ (k + 1 + 1) ≤ (1 - z) * M :=
      mul_le_mul w1 (hM _ ⟨by linarith, by linarith⟩) (hφ.nonneg _ ⟨by linarith, by linarith⟩)
        (by linarith [hz.2])
    have e4 : 1 / (1 + q) * P.cost φ ≤ 1 * P.cost φ := mul_le_mul_of_nonneg_right w2 Pc
    linarith

/-! ### Theorem 8 -/

theorem LAt_nonneg (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ LAt m k φ z :=
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  le_ciInf fun Q => Q.cost_nonneg hk hφ

/-- **Theorem 8, upper half.** -/
theorem theorem8_le (hφ : InK m φ) (hk : k < m) {M Λ ε : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ) (hε : 0 ≤ ε)
    (hε1 : ε * (4 * M + 3 * Λ) ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    T m (fun X => W m X - ε * φ X) (k + z) ≤ W m (k + z) - ε * LAt m k φ z := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  -- multipliers for a nearby interior point `z'`, used at `z`
  have near : ∀ z', 0 < z' → z' < 1 → T m (fun X => W m X - ε * φ X) (k + z)
      ≤ W m (k + z) - ε * (LAt m k φ z' - (2 * M + Λ) * |z - z'|) := by
    intro z' h0 h1
    obtain ⟨l₀, l₁, a, b, hD, hval⟩ := strong_duality hφ hk hM h0 h1 le_rfl
    obtain ⟨l₀', l₁', a', b', hD', hle, hab, hl, hl1, -, -⟩ := hD.bounded hφ hk hM hΛ hL h0 h1
      (by rw [hval]; exact LAt_nonneg hk hφ.nonneg ⟨h0.le, h1.le⟩)
    have h2 := hD'.T_le hk hφ.nonneg hL hΛ hM0 hab hl hl1 hε hε1 hz
    have h3 : LAt m k φ z' - (2 * M + Λ) * |z - z'| ≤ l₀' + l₁' * z := by
      have h4 : -((2 * M + Λ) * |z - z'|) ≤ l₁' * (z - z') := by
        have := neg_abs_le (l₁' * (z - z'))
        rw [abs_mul] at this
        have := mul_le_mul_of_nonneg_right hl (abs_nonneg (z - z'))
        linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hε
    linarith
  -- let `z'` tend to `z`
  have lim : ∀ N : ℝ, (∀ δ, 0 < δ → δ < 1 → T m (fun X => W m X - ε * φ X) (k + z)
      ≤ W m (k + z) - ε * LAt m k φ z + N * δ) →
      T m (fun X => W m X - ε * φ X) (k + z) ≤ W m (k + z) - ε * LAt m k φ z := by
    intro N hN
    by_contra hcon
    push Not at hcon
    set gap := T m (fun X => W m X - ε * φ X) (k + z) - (W m (k + z) - ε * LAt m k φ z) with hgap
    have hg : 0 < gap := by linarith
    have hs : 0 < |N| + gap + 1 := by positivity
    have := hN (gap / (|N| + gap + 1)) (by positivity)
      (by rw [div_lt_one hs]; linarith [abs_nonneg N])
    have h2 : N * (gap / (|N| + gap + 1)) < gap := by
      rw [mul_div_assoc', div_lt_iff₀ hs]
      nlinarith [le_abs_self N]
    linarith
  rcases hz.1.eq_or_lt with h0 | h0
  · subst h0
    refine lim (ε * (4 * M + Λ)) fun δ hδ hδ1 => ?_
    have h1 := near δ hδ hδ1
    have h2 := mul_le_mul_of_nonneg_left (LAt_left hφ hk hM ⟨hδ.le, hδ1.le⟩) hε
    rw [zero_sub, abs_neg, abs_of_pos hδ] at h1
    linarith
  rcases hz.2.eq_or_lt with h1 | h1
  · subst h1
    refine lim (ε * (3 * M + 2 * Λ)) fun δ hδ hδ1 => ?_
    have h2 := near (1 - δ) (by linarith) (by linarith)
    have hR : 0 < k → ∀ u ∈ Set.Icc (0 : ℝ) 1, φ k - φ (k - u) ≤ Λ * u := by
      intro hk1 u hu
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have := (abs_le.1 (hL k ⟨hk0, by linarith⟩ (k - u)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩)).2
      rwa [sub_sub_cancel, abs_of_nonneg hu.1] at this
    have h3 := mul_le_mul_of_nonneg_left
      (LAt_right (z := 1 - δ) hφ hk hM hΛ hR ⟨by linarith, by linarith⟩) hε
    rw [sub_sub_cancel, abs_of_pos hδ] at h2
    linarith
  · have := near z h0 h1
    simpa using this

/-- **Theorem 8.** Let `φ ∈ 𝒦` be bounded by `M` with Lipschitz constant `Λ`. If
`0 ≤ ε ≤ 1 / (4M + 3Λ)`, written here as `ε (4M + 3Λ) ≤ 1`, then `T(W - ε φ) = W - ε L φ`
exactly, at every belief `x = k + z`. -/
theorem theorem8 (hφ : InK m φ) (hk : k < m) {M Λ ε : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ) (hε : 0 ≤ ε)
    (hε1 : ε * (4 * M + 3 * Λ) ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    T m (fun X => W m X - ε * φ X) (k + z) = W m (k + z) - ε * LAt m k φ z :=
  le_antisymm (theorem8_le hφ hk hM hΛ hL hε hε1 hz) (lemma5_smul hk hz hφ.nonneg hε)

end Insider
