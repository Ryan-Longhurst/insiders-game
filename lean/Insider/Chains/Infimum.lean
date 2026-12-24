/-
**Theorem 15, second claim**: `r_m` is the infimum of the top eigenvalues over all chains.

As in the paper, take all multiples of `1/N` in `(0,m)`. At each of them take an optimal lossless
plan for the eigenfunction `φ`, and split each of its beliefs between the two neighbouring grid
points. This raises the cost by a factor `1 + ε` at most: nothing changes on `[0,1]` and `[m-1,m]`,
where `φ` is linear, and in between `φ` is Lipschitz and bounded below.
-/
import Insider.Chains.Lower
import Insider.Chains.Ends

open Finset

namespace Insider

variable {m : ℕ} {φ : ℝ → ℝ} {r : ℝ}

/-- The multiples of `1/N` in `(0,m)`. -/
noncomputable def grid (m N : ℕ) : Finset ℝ := (Finset.Ioo 0 (m * N)).image fun i : ℕ => (i : ℝ) / N

theorem grid_inside {N : ℕ} (hN : 0 < N) : ∀ x ∈ grid m N, 0 < x ∧ x < m := by
  intro x hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  obtain ⟨h0, h1⟩ := Finset.mem_Ioo.1 hi
  have h0' : (0 : ℝ) < i := by exact_mod_cast h0
  have h1' : (i : ℝ) < m * N := by exact_mod_cast h1
  exact ⟨div_pos h0' hN', (div_lt_iff₀ hN').2 h1'⟩

theorem mem_grid {N : ℕ} (hN : 0 < N) {i : ℕ} (h : (i : ℝ) / N ≤ m) :
    (i : ℝ) / N ∈ insert 0 (insert (m : ℝ) (grid m N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mem_insert, mem_insert]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · left; simp [h0]
  · have h1 : i ≤ m * N := by
      rw [div_le_iff₀ hN'] at h; exact_mod_cast h
    rcases h1.lt_or_eq with h2 | h2
    · right; right
      exact mem_image.2 ⟨i, Finset.mem_Ioo.2 ⟨h0, h2⟩, rfl⟩
    · right; left
      rw [h2]; push_cast; field_simp

/-- A point of `[j, j+1]` is an average of two grid points of `[j, j+1]` at distance `≤ 1/N`. -/
theorem split_grid {N : ℕ} (hN : 0 < N) (j : ℕ) {X : ℝ} (hX : X ∈ Set.Icc (j : ℝ) (j + 1)) :
    ∃ (i₀ i₁ : ℕ) (p q : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      p * ((i₀ : ℝ) / N) + q * ((i₁ : ℝ) / N) = X ∧
      (i₀ : ℝ) / N ∈ Set.Icc (j : ℝ) (j + 1) ∧ (i₁ : ℝ) / N ∈ Set.Icc (j : ℝ) (j + 1) ∧
      |(i₀ : ℝ) / N - X| ≤ 1 / N ∧ |(i₁ : ℝ) / N - X| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : (0 : ℝ) < 1 / N := div_pos one_pos hN'
  rcases hX.2.lt_or_eq with h1 | h1
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = (X - j) * N := ⟨_, rfl⟩
    have Y0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by linarith [hX.1]) hN'.le
    have Y1 : Y < N := by
      rw [hY]; exact mul_lt_of_lt_one_left hN' (by linarith)
    have hXY : X = j + Y / N := by rw [hY, mul_div_cancel_right₀ _ hN'.ne']; ring
    obtain ⟨i, hi⟩ : ∃ i, i = ⌊Y⌋₊ := ⟨_, rfl⟩
    have f0 : (i : ℝ) ≤ Y := by rw [hi]; exact Nat.floor_le Y0
    have f1 : Y < i + 1 := by rw [hi]; exact Nat.lt_floor_add_one Y
    have f2 : (i : ℝ) + 1 ≤ N := by
      have : (i : ℝ) < N := f0.trans_lt Y1
      have : i < N := by exact_mod_cast this
      exact_mod_cast this
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have e0 : ((j * N + i : ℕ) : ℝ) / N = j + i / N := by push_cast; field_simp
    have e1 : ((j * N + i + 1 : ℕ) : ℝ) / N = j + (i + 1) / N := by push_cast; field_simp; ring
    have d : ∀ t : ℝ, |t - Y| ≤ 1 → |(j : ℝ) + t / N - X| ≤ 1 / N := fun t ht => by
      rw [hXY, show (j : ℝ) + t / N - (j + Y / N) = (t - Y) / N by ring, abs_div,
        abs_of_pos hN']
      exact div_le_div_of_nonneg_right ht hN'.le
    have b : ∀ t : ℝ, 0 ≤ t → t ≤ N → (j : ℝ) + t / N ∈ Set.Icc (j : ℝ) (j + 1) := fun t h0 h1 =>
      ⟨by linarith [div_nonneg h0 hN'.le], by linarith [(div_le_one hN').2 h1]⟩
    refine ⟨j * N + i, j * N + i + 1, i + 1 - Y, Y - i, by linarith, by linarith, by ring, ?_, ?_⟩
    · rw [e0, e1, hXY]; field_simp; ring
    · rw [e0, e1]
      exact ⟨b _ i0 (by linarith), b _ (by linarith) f2,
        d _ (abs_le.2 ⟨by linarith, by linarith⟩), d _ (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  · have e : (((j + 1) * N : ℕ) : ℝ) / N = j + 1 := by push_cast; field_simp
    refine ⟨(j + 1) * N, (j + 1) * N, 1, 0, zero_le_one, le_rfl, by ring, ?_⟩
    rw [e, h1]
    refine ⟨by ring, ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, ?_, ?_⟩ <;>
      rw [sub_self, abs_zero] <;> exact hinv.le

/-- On a fine grid, splitting a belief between its neighbours raises `φ` by a factor `1 + ε` at
most. -/
theorem Eigen.fine_grid (hm : 3 ≤ m) (hr : 0 < r) (hr1 : r < 1) (h : Eigen m r φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ∀ j < m, ∀ X X₀ X₁ p q : ℝ, X ∈ Set.Icc (j : ℝ) (j + 1) →
      X₀ ∈ Set.Icc (j : ℝ) (j + 1) → X₁ ∈ Set.Icc (j : ℝ) (j + 1) → 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * X₀ + q * X₁ = X → |X₀ - X| ≤ 1 / N → |X₁ - X| ≤ 1 / N →
      p * φ X₀ + q * φ X₁ ≤ (1 + ε) * φ X := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Λ, hΛ, hL⟩ := h.lip
  have sub : Set.Icc (1 : ℝ) (m - 1) ⊆ Set.Icc (0 : ℝ) m := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, le_rfl, by linarith⟩ : (Set.Icc (1 : ℝ) (m - 1)).Nonempty) (h.inK.cont.mono sub)
  have hc : 0 < φ y := h.pos y (by linarith [hy.1]) (by linarith [hy.2])
  obtain ⟨N, hN⟩ := exists_nat_gt (Λ / (ε * φ y))
  have hN' : (0 : ℝ) < N := (div_nonneg hΛ (mul_pos hε hc).le).trans_lt hN
  have hN2 : Λ * (1 / N) ≤ ε * φ y := by
    rw [div_lt_iff₀ (mul_pos hε hc)] at hN
    rw [mul_one_div, div_le_iff₀ hN']; linarith
  refine ⟨N, by exact_mod_cast hN', fun j hj X X₀ X₁ p q hX h0 h1 hp hq hpq hav d0 d1 => ?_⟩
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hφX : 0 ≤ φ X := h.inK.nonneg X ⟨by linarith [hX.1], by linarith [hX.2]⟩
  have hεX : 0 ≤ ε * φ X := mul_nonneg hε.le hφX
  rcases Nat.eq_zero_or_pos j with hj1 | hj1
  · -- the first interval, where `φ` is linear
    subst hj1
    simp only [Nat.cast_zero, zero_add] at hX h0 h1
    have hl := h.linear_left hm hr hr1
    have e : p * φ X₀ + q * φ X₁ = φ X := by
      rw [hl _ h0, hl _ h1, hl _ hX]; linear_combination φ 1 * hav
    linarith
  · have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    by_cases hj2 : j + 1 = m
    · -- the last interval
      have hj2' : (m : ℝ) = j + 1 := by rw [← hj2]; push_cast; ring
      have hl := h.linear_right hm hr hr1
      have c : ∀ Y ∈ Set.Icc (j : ℝ) (j + 1), φ Y = φ (m - 1) * (m - Y) := fun Y hY =>
        hl Y ⟨by linarith [hY.1], by linarith [hY.2]⟩
      have e : p * φ X₀ + q * φ X₁ = φ X := by
        rw [c _ h0, c _ h1, c _ hX]
        linear_combination φ (m - 1) * m * hpq - φ (m - 1) * hav
      linarith
    · have hj2' : (j : ℝ) + 2 ≤ m := by
        have : j + 2 ≤ m := by omega
        exact_mod_cast this
      have low : φ y ≤ φ X := isMinOn_iff.1 hmin X ⟨by linarith [hX.1], by linarith [hX.2]⟩
      have near : ∀ Y ∈ Set.Icc (j : ℝ) (j + 1), |Y - X| ≤ 1 / N → φ Y ≤ φ X + ε * φ X :=
        fun Y hY d => by
          have l1 := (le_abs_self _).trans (hL Y ⟨by linarith [hY.1], by linarith [hY.2]⟩ X
            ⟨by linarith [hX.1], by linarith [hX.2]⟩)
          have l2 := mul_le_mul_of_nonneg_left d hΛ
          have l3 := mul_le_mul_of_nonneg_left low hε.le
          linarith
      have n0 := mul_le_mul_of_nonneg_left (near X₀ h0 d0) hp
      have n1 := mul_le_mul_of_nonneg_left (near X₁ h1 d1) hq
      have e : p * (φ X + ε * φ X) + q * (φ X + ε * φ X) = (1 + ε) * φ X := by
        linear_combination (φ X + ε * φ X) * hpq
      linarith

/-- The chance `A` of one bid, moved from its belief `Y` to the two neighbouring grid points. -/
theorem spread_bid {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (fine : ∀ j < m, ∀ X X₀ X₁ p q : ℝ, X ∈ Set.Icc (j : ℝ) (j + 1) →
      X₀ ∈ Set.Icc (j : ℝ) (j + 1) → X₁ ∈ Set.Icc (j : ℝ) (j + 1) → 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * X₀ + q * X₁ = X → |X₀ - X| ≤ 1 / N → |X₁ - X| ≤ 1 / N →
      p * φ X₀ + q * φ X₁ ≤ (1 + ε) * φ X)
    {j : ℕ} (hj : j < m) {A Y : ℝ} (hA : 0 ≤ A) (hY : Y ∈ Set.Icc (j : ℝ) (j + 1)) :
    ∃ f : ℝ → ℝ, Spread (insert 0 (insert (m : ℝ) (grid m N))) (Set.Icc (j : ℝ) (j + 1)) A (A * Y) f ∧
      ∑ X ∈ insert 0 (insert (m : ℝ) (grid m N)), f X * φ X ≤ (1 + ε) * (A * φ Y) := by
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  obtain ⟨i₀, i₁, p, q, hp, hq, hpq, hav, h0, h1, d0, d1⟩ := split_grid hN j hY
  have m0 := mem_grid hN (h0.2.trans hjm)
  have m1 := mem_grid hN (h1.2.trans hjm)
  have hf := (Spread.bump (mul_nonneg hA hp) (fun _ => m0) fun _ => h0).add
    (Spread.bump (mul_nonneg hA hq) (fun _ => m1) fun _ => h1)
  rw [show A * p + A * q = A by rw [← mul_add, hpq, mul_one],
    show A * p * ((i₀ : ℝ) / N) + A * q * ((i₁ : ℝ) / N) = A * Y by rw [← hav]; ring] at hf
  refine ⟨_, hf, ?_⟩
  simp_rw [add_mul]
  rw [sum_add_distrib, sum_bump (fun _ => m0) φ, sum_bump (fun _ => m1) φ]
  have := mul_le_mul_of_nonneg_left (fine j hj Y _ _ p q hY h0 h1 hp hq hpq hav d0 d1) hA
  linarith

/-- For every `ε > 0` there is a chain whose top eigenvalue is at most `(1 + ε) r_m`. -/
theorem exists_chain_near (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Chain m, topEig C.P ≤ (1 + ε) * rate m := by
  obtain ⟨φ, h⟩ := theorem13 hm
  obtain ⟨b0, b1⟩ := rate_bounds hm
  have hr : 0 < rInf m := by linarith [show rate m = rInf m from rfl]
  have hr1 : rInf m < 1 := b1.trans_le (Real.cos_le_one _)
  obtain ⟨N, hN, fine⟩ := h.fine_grid hm hr hr1 hε
  have inside := grid_inside (m := m) hN
  have ne : (grid m N).Nonempty := by
    refine ⟨_, mem_image_of_mem _ (Finset.mem_Ioo.2 ⟨one_pos, ?_⟩)⟩
    calc 1 < m := by omega
      _ ≤ m * N := Nat.le_mul_of_pos_right m hN
  obtain ⟨C, -, -, hC⟩ := exists_chain (lo := rate m) (hi := (1 + ε) * rate m) ne inside
    h.inK.zero h.inK.top (fun x hx => h.pos x (inside x hx).1 (inside x hx).2) fun x hx => by
      obtain ⟨x0, xm⟩ := inside x hx
      obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz (by omega) (⟨x0.le, xm.le⟩ : x ∈ Set.Icc (0 : ℝ) m)
      obtain ⟨Q, hQ⟩ := LAt_attained h.inK hk hz
      rw [h.eq k hk z hz] at hQ
      obtain ⟨u0, u1⟩ := Q.u_mem
      obtain ⟨s0, s1⟩ := Q.s_mem
      obtain ⟨v0, v1⟩ := Q.v_mem
      obtain ⟨a, ha, ca⟩ : ∃ a : ℝ → ℝ, Spread (insert 0 (insert (m : ℝ) (grid m N)))
          (Set.Icc ((k : ℝ) - 1) k) Q.A (Q.A * (k - Q.u)) a ∧
          ∑ X ∈ insert 0 (insert (m : ℝ) (grid m N)), a X * φ X
            ≤ (1 + ε) * (Q.A * φ (k - Q.u)) := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · have hA := Q.low h0
          refine ⟨bump Q.A (k - Q.u), Spread.bump Q.A_nonneg (fun h => absurd hA h)
            fun h => absurd hA h, ?_⟩
          rw [sum_bump (fun h => absurd hA h), hA]; simp
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have := spread_bid hN fine (j := j) (by omega) Q.A_nonneg
            (Y := ((j + 1 : ℕ) : ℝ) - Q.u) ⟨by push_cast; linarith, by push_cast; linarith⟩
          rwa [show (j : ℝ) = ((j + 1 : ℕ) : ℝ) - 1 by push_cast; ring, sub_add_cancel] at this
      obtain ⟨b, hb, cb⟩ := spread_bid hN fine hk Q.B_nonneg (Y := k + Q.s)
        ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, cc⟩ : ∃ c : ℝ → ℝ, Spread (insert 0 (insert (m : ℝ) (grid m N)))
          (Set.Icc ((k : ℝ) + 1) (k + 2)) Q.C (Q.C * (k + 1 + Q.v)) c ∧
          ∑ X ∈ insert 0 (insert (m : ℝ) (grid m N)), c X * φ X
            ≤ (1 + ε) * (Q.C * φ (k + 1 + Q.v)) := by
        by_cases h0 : k + 1 = m
        · have hC := Q.high h0
          refine ⟨bump Q.C (k + 1 + Q.v), Spread.bump Q.C_nonneg (fun h => absurd hC h)
            fun h => absurd hC h, ?_⟩
          rw [sum_bump (fun h => absurd hC h), hC]; simp
        · have := spread_bid hN fine (j := k + 1) (by omega) Q.C_nonneg
            (Y := (k : ℝ) + 1 + Q.v) ⟨by push_cast; linarith, by push_cast; linarith⟩
          rwa [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
            show (k : ℝ) + 1 + 1 = k + 2 by ring] at this
      have hx' : (k : ℝ) + z ∈ Set.Icc (k : ℝ) (k + 1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      let R := SPlan.ofSpreads hk hx' ha hb hc Q.sum
        (by linear_combination (k : ℝ) * Q.sum + Q.mean) (by linarith [Q.P1]) (by linarith [Q.P2])
        Q.low Q.high
      refine ⟨k, R, h.le_cost R, ?_⟩
      rw [SPlan.cost_eq]
      have e : (1 + ε) * rate m * φ (k + z) = (1 + ε) * Q.cost φ := by
        rw [hQ, mul_assoc]; rfl
      rw [e]
      unfold LPlan.cost
      have := add_le_add (add_le_add ca cb) cc
      calc _ ≤ _ := this
        _ = _ := by ring
  exact ⟨C, hC⟩

/-- **Theorem 15, second claim.** For every `ε > 0` there is a chain whose top eigenvalue is below
`r_m + ε`. -/
theorem theorem15_upper (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Chain m, topEig C.P < rate m + ε := by
  obtain ⟨C, hC⟩ := exists_chain_near hm hε
  obtain ⟨-, b1⟩ := rate_bounds hm
  have hr1 : rate m < 1 := b1.trans_le (Real.cos_le_one _)
  exact ⟨C, hC.trans_lt (by linarith [mul_lt_mul_of_pos_left hr1 hε])⟩

/-- **Theorem 15.** The top eigenvalue of every chain is at least `r_m`, and `r_m` is the infimum
over chains. -/
theorem theorem15 (hm : 3 ≤ m) : (∀ C : Chain m, rate m ≤ topEig C.P) ∧
    IsGLB (Set.range fun C : Chain m => topEig C.P) (rate m) := by
  refine ⟨theorem15_lower hm, ?_, fun t ht => ?_⟩
  · rintro _ ⟨C, rfl⟩
    exact theorem15_lower hm C
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨C, hC⟩ := theorem15_upper hm hε
    exact (ht ⟨C, rfl⟩).trans hC.le

end Insider
