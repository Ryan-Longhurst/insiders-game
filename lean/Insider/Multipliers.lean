/-
Lemma 7 (weak duality) and the upper half of Theorem 8 for explicitly given multipliers.
-/
import Insider.Lossless

open Finset

namespace Insider

/-- The constraints (D-), (D0), (D+) of Lemma 7 for the line `λ(t) = l₀ + l₁ t` and weights
`a, b ≥ 0`. A weight on a bid that does not exist is `0`. (The paper asks for `a = b = 0` in both
end intervals. Allowing the one weight that makes sense there is slightly more general.) -/
structure Mult (m k : ℕ) (φ : ℝ → ℝ) (l₀ l₁ a b : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  low : k = 0 → a = 0
  high : k + 1 = m → b = 0
  Dm : 0 < k → ∀ t ∈ Set.Icc (-1 : ℝ) 0, l₀ + l₁ * t + b + a * t ≤ φ (k + t)
  Dz : ∀ t ∈ Set.Icc (0 : ℝ) 1, l₀ + l₁ * t + a * t + b * (1 - t) ≤ φ (k + t)
  Dp : k + 1 < m → ∀ t ∈ Set.Icc (1 : ℝ) 2, l₀ + l₁ * t + b * (1 - t) ≤ φ (k + t)

variable {m k : ℕ} {z : ℝ} {φ : ℝ → ℝ} {l₀ l₁ a b : ℝ}

/-- **Lemma 7, weak duality**, for one lossless plan. -/
theorem Mult.le_cost (h : Mult m k φ l₀ l₁ a b) (hk : k < m) (Q : LPlan m k z) :
    l₀ + l₁ * z ≤ Q.cost φ := by
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have e1 : Q.A * (l₀ + l₁ * -Q.u + b + a * -Q.u) ≤ Q.A * φ (k - Q.u) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [Q.low h0]
    · have := h.Dm h0 (-Q.u) ⟨by linarith, by linarith⟩
      rw [← sub_eq_add_neg] at this
      exact mul_le_mul_of_nonneg_left this Q.A_nonneg
  have e2 : Q.B * (l₀ + l₁ * Q.s + a * Q.s + b * (1 - Q.s)) ≤ Q.B * φ (k + Q.s) :=
    mul_le_mul_of_nonneg_left (h.Dz _ Q.s_mem) Q.B_nonneg
  have e3 : Q.C * (l₀ + l₁ * (1 + Q.v) + b * (1 - (1 + Q.v))) ≤ Q.C * φ (k + 1 + Q.v) := by
    rcases Nat.lt_or_ge (k + 1) m with h0 | h0
    · have := h.Dp h0 (1 + Q.v) ⟨by linarith, by linarith⟩
      rw [← add_assoc] at this
      exact mul_le_mul_of_nonneg_left this Q.C_nonneg
    · simp [Q.high (by omega)]
  have p1 := mul_nonneg h.a_nonneg (sub_nonneg.2 Q.P1)
  have p2 := mul_nonneg h.b_nonneg (sub_nonneg.2 Q.P2)
  have key : Q.A * (l₀ + l₁ * -Q.u + b + a * -Q.u)
      + Q.B * (l₀ + l₁ * Q.s + a * Q.s + b * (1 - Q.s))
      + Q.C * (l₀ + l₁ * (1 + Q.v) + b * (1 - (1 + Q.v)))
      = l₀ + l₁ * z + a * (z - Q.C * (1 + Q.v)) + b * (1 - z - Q.A * Q.u) := by
    linear_combination (l₀ + b) * Q.sum + (l₁ + a - b) * Q.mean
  unfold LPlan.cost
  linarith

/-- **Lemma 7, weak duality**: `λ(z) ≤ L φ (k + z)`. -/
theorem Mult.le_LAt (h : Mult m k φ l₀ l₁ a b) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    l₀ + l₁ * z ≤ LAt m k φ z :=
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  le_ciInf fun Q => h.le_cost hk Q

/-- `φ` has Lipschitz constant `Λ` on `[0,m]`. -/
def LipOn (m : ℕ) (Λ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) m, ∀ y ∈ Set.Icc (0 : ℝ) m, |φ x - φ y| ≤ Λ * |x - y|

/-- If a line lies below `φ` on `I_i`, then outside `I_i` it exceeds `φ` by at most a multiple of
the distance to `I_i`. -/
theorem line_le_off_interval {Λ S p q : ℝ} (hφ : LipOn m Λ φ) (hS : |q| ≤ S) {i : ℕ} (hi : i < m)
    (hle : ∀ X ∈ Set.Icc (i : ℝ) (i + 1), p + q * X ≤ φ X) {X : ℝ}
    (hX : X ∈ Set.Icc (0 : ℝ) m) : p + q * X - φ X ≤ (Λ + S) * distI i X := by
  have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq := abs_le.1 hS
  rcases lt_or_ge X i with h | h
  · have hd : distI i X = i - X := by
      unfold distI; push_cast
      rw [max_eq_left (by linarith : X - ((i : ℝ) + 1) ≤ i - X), max_eq_left (by linarith)]
    have h1 := hφ i ⟨hi0, by linarith⟩ X hX
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ i - X)] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := hle i ⟨le_rfl, by linarith⟩
    have h4 := mul_le_mul_of_nonneg_right hq.1 (by linarith : (0 : ℝ) ≤ i - X)
    rw [hd]; linarith
  · rcases le_or_gt X (i + 1) with h' | h'
    · have hd : distI i X = 0 := by
        unfold distI; push_cast
        exact max_eq_right (max_le (by linarith) (by linarith))
      rw [hd]; linarith [hle X ⟨h, h'⟩]
    · have hd : distI i X = X - (i + 1) := by
        unfold distI; push_cast
        rw [max_eq_right (by linarith : (i : ℝ) - X ≤ X - (i + 1)), max_eq_left (by linarith)]
      have h1 := hφ (i + 1) ⟨by linarith, hi'⟩ X hX
      rw [abs_sub_comm (i + 1 : ℝ) X, abs_of_nonneg (by linarith : (0 : ℝ) ≤ X - (i + 1))] at h1
      have h2 := (abs_le.1 h1).2
      have h3 := hle (i + 1) ⟨by linarith, le_rfl⟩
      have h4 := mul_le_mul_of_nonneg_right hq.2 (by linarith : (0 : ℝ) ≤ X - (i + 1))
      rw [hd]; linarith

/-- The opponent's reply: bid `k-1` with chance `ε a`, `k+1` with chance `ε b`, else `k`. -/
theorem h_three (hk : k < m) (ha : k = 0 → a = 0) (hb : k + 1 = m → b = 0) (ε : ℝ) (i : Fin m)
    (X : ℝ) : h m (fun j => three k (ε * a) (1 - ε * (a + b)) (ε * b) j) i X
      = ε * a * pay i (k - 1) X + (1 - ε * (a + b)) * pay i k X + ε * b * pay i (k + 1) X := by
  rw [h_eq]
  exact sum_three hk (fun h => by simp [ha h]) (fun h => by simp [hb h]) (fun j => pay i j X)

/-- **Theorem 8, upper half, for explicit multipliers.** If `(λ, a, b)` satisfies the constraints
of Lemma 7 at `I_k`, with the bounds stated there, then for `ε (4M + 3Λ) ≤ 1`
`T(W - ε φ)(k + z) ≤ W(k + z) - ε λ(z)`. -/
theorem Mult.T_le (hD : Mult m k φ l₀ l₁ a b) (hk : k < m) {M Λ ε : ℝ}
    (hφ0 : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) (hφ : LipOn m Λ φ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hab : a + b ≤ 2 * M + Λ) (hl₁ : |l₁| ≤ 2 * M + Λ) (hl : l₀ + l₁ ≤ M)
    (hε : 0 ≤ ε) (hε1 : ε * (4 * M + 3 * Λ) ≤ 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    T m (fun X => W m X - ε * φ X) (k + z) ≤ W m (k + z) - ε * (l₀ + l₁ * z) := by
  have hm : 0 < m := by omega
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 := hD.a_nonneg
  have hb0 := hD.b_nonneg
  have hl₁' := abs_le.1 hl₁
  have hWx : W m (k + z) = wline m k (k + z) :=
    W_eq_wline m k (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])
  have hεab : ε * (a + b) ≤ 1 := by nlinarith
  -- the line `ℓ(X) = ℓ_k(X) - ε λ(X - k)`
  have hline : ∀ X, wline m k X - ε * (l₀ + l₁ * (X - k))
      = (wline m k 0 - ε * (l₀ - l₁ * k)) + ((m - 2 * k - 1 : ℝ) / 2 - ε * l₁) * X := by
    intro X; rw [wline_affine m k X]; push_cast; ring
  have goal := lemma2 (x := k + z) hm (f := fun X => W m X - ε * φ X)
    (y := fun j => three k (ε * a) (1 - ε * (a + b)) (ε * b) j)
    (c₀ := wline m k 0 - ε * (l₀ - l₁ * k)) (c₁ := (m - 2 * k - 1 : ℝ) / 2 - ε * l₁)
    ?_ ?_ ?_ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rw [← hline] at goal
    rw [hWx]
    calc _ ≤ _ := goal
      _ = _ := by ring
  · intro j
    unfold three
    split_ifs
    exacts [mul_nonneg hε ha0, by linarith, mul_nonneg hε hb0, le_rfl]
  · have := sum_three hk (A := ε * a) (B := 1 - ε * (a + b)) (C := ε * b)
      (fun h => by simp [hD.low h]) (fun h => by simp [hD.high h]) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; ring
  · intro i X hX
    rw [h_three hk hD.low hD.high, ← hline]
    -- It is enough to bound the two brackets of the slack.
    suffices H : ε * (l₀ + l₁ * (X - k) + (a * (pay i (k - 1) X - pay i k X)
        + b * (pay i (k + 1) X - pay i k X)) - φ X) ≤ D m k X - pay i k X by
      unfold D at H; nlinarith
    -- Bids whose second bracket is non-negative on some interval `I_n`.
    have near : ∀ (n : ℕ) (q : ℝ), n < m → |q| ≤ a + b →
        distI n X ≤ D m k X - pay i k X →
        a * (pay i (k - 1) X - pay i k X) + b * (pay i (k + 1) X - pay i k X)
          = q * X + (a * (pay i (k - 1) X - pay i k X) + b * (pay i (k + 1) X - pay i k X) - q * X) →
        (∀ Y ∈ Set.Icc (n : ℝ) (n + 1), l₀ - l₁ * k + (a * (pay i (k - 1) X - pay i k X)
          + b * (pay i (k + 1) X - pay i k X) - q * X) + (l₁ + q) * Y ≤ φ Y) →
        ε * (l₀ + l₁ * (X - k) + (a * (pay i (k - 1) X - pay i k X)
        + b * (pay i (k + 1) X - pay i k X)) - φ X) ≤ D m k X - pay i k X := by
      intro n q hn hq hd _ hY
      have h1 := line_le_off_interval hφ (S := 4 * M + 2 * Λ)
        (by
          have := abs_add_le l₁ q
          linarith) hn hY hX
      have hd0 := distI_nonneg n X
      have h2 : ε * ((Λ + (4 * M + 2 * Λ)) * distI n X) ≤ distI n X := by
        have := mul_le_mul_of_nonneg_right hε1 hd0
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hε
      refine le_trans ?_ (h2.trans hd)
      refine le_trans (le_of_eq ?_) h3
      ring
    have hab0 : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
    have ha1 : |a| ≤ a + b := by rw [abs_of_nonneg ha0]; linarith
    have hb1 : |-b| ≤ a + b := by rw [abs_neg, abs_of_nonneg hb0]; linarith
    have h01 : |(0 : ℝ)| ≤ a + b := by simp; linarith
    obtain ⟨i, hi⟩ := i
    simp only at near ⊢
    rcases Nat.lt_or_ge i k with hik | hik
    · -- `i ≤ k - 1`
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at near ⊢
      push_cast at near ⊢
      have Dm' : ∀ Y ∈ Set.Icc (n : ℝ) (n + 1),
          l₀ + l₁ * (Y - (n + 1)) + b + a * (Y - (n + 1)) ≤ φ Y := by
        intro Y hY
        have := hD.Dm (by omega) (Y - (n + 1)) ⟨by linarith [hY.1], by linarith [hY.2]⟩
        push_cast at this
        rwa [add_sub_cancel] at this
      have p2 : pay i (n + 1) X = n + 1 - X := by
        simp [pay, show i < n + 1 by omega, show ¬ n + 1 < i by omega]
      have p3 : pay i (n + 1 + 1) X = n + 1 + 1 - X := by
        simp [pay, show i < n + 1 + 1 by omega, show ¬ n + 1 + 1 < i by omega]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h' | h'
      · -- `i ≤ k - 2`: compare on `I_{k-1}`
        have p1 : pay i n X = n - X := by simp [pay, h', h'.not_gt]
        refine near n 0 (by omega) h01 (lemma3b m i n h' X) (by ring) fun Y hY => ?_
        have := Dm' Y hY
        have h5 := mul_nonneg ha0 (sub_nonneg.2 hY.1)
        rw [p1, p2, p3]; linarith
      · subst h'
        have p1 : pay i i X = 0 := by simp [pay]
        refine near i a (by omega) ha1 (lemma3a_down m i X) (by ring) fun Y hY => ?_
        have := Dm' Y hY
        rw [p1, p2, p3]; linarith
    · rcases hik.eq_or_lt with h' | h'
      · -- `i = k`
        subst h'
        have p1 : a * (pay k (k - 1) X - pay k k X) = a * (X - k) := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · simp [hD.low h0]
          · simp [pay, show k - 1 < k by omega]
        have p2 : pay k k X = 0 := by simp [pay]
        have p3 : pay k (k + 1) X = k + 1 - X := by simp [pay]
        refine near k (a - b) hk hab0 (lemma3a_mid m k X) (by ring) fun Y hY => ?_
        have := hD.Dz (Y - k) ⟨by linarith [hY.1], by linarith [hY.2]⟩
        rw [add_sub_cancel] at this
        rw [p1, p2, p3]; linarith
      · rcases Nat.lt_or_ge (k + 1) i with h'' | h''
        · -- `i ≥ k + 2`
          have p1 : a * (pay i (k - 1) X - pay i k X) = 0 := by
            simp [pay, show k - 1 < i by omega, h']
          have p2 : pay i k X = X - i := by simp [pay, h']
          have p3 : pay i (k + 1) X = X - i := by simp [pay, h'']
          have h3 := lemma3c m k i h'' X
          have hd0 := distI_nonneg (k + 1 : ℕ) X
          have hd1 : (k : ℝ) + 1 - X ≤ distI (k + 1 : ℕ) X := by
            unfold distI; push_cast
            exact le_trans (le_max_left _ _) (le_max_left _ _)
          have hd2 : X - (k + 1 + 1) ≤ distI (k + 1 : ℕ) X := by
            unfold distI; push_cast
            exact le_trans (le_max_right _ _) (le_max_left _ _)
          set d := distI (k + 1 : ℕ) X
          have hS : 0 ≤ 2 * M + Λ := by linarith
          have h4 : l₁ * (X - k - 1) ≤ (2 * M + Λ) * (1 + d) := by
            calc l₁ * (X - k - 1) ≤ |l₁ * (X - k - 1)| := le_abs_self _
              _ = |l₁| * |X - k - 1| := abs_mul _ _
              _ ≤ (2 * M + Λ) * (1 + d) := by
                apply mul_le_mul hl₁ _ (abs_nonneg _) hS
                exact abs_le.2 ⟨by linarith, by linarith⟩
          have h5 : l₀ + l₁ * (X - k) - φ X ≤ (4 * M + 3 * Λ) * (1 + d) := by
            have := hφ0 X hX
            have h6 : M ≤ (2 * M + 2 * Λ) * (1 + d) := by nlinarith
            linarith
          have h6 := mul_le_mul_of_nonneg_left h5 hε
          have h7 := mul_le_mul_of_nonneg_right hε1 (by linarith : (0 : ℝ) ≤ 1 + d)
          refine le_trans ?_ h3
          rw [p1, p3, ← p2]
          linarith
        · -- `i = k + 1`
          obtain rfl : i = k + 1 := by omega
          have p1 : a * (pay (k + 1) (k - 1) X - pay (k + 1) k X) = 0 := by
            simp [pay, show k - 1 < k + 1 by omega]
          have p2 : pay (k + 1) k X = X - (k + 1) := by simp [pay]
          have p3 : pay (k + 1) (k + 1) X = 0 := by simp [pay]
          refine near (k + 1) (-b) hi hb1 (lemma3a_up m k X) (by ring) fun Y hY => ?_
          push_cast at hY
          have := hD.Dp hi (Y - k) ⟨by linarith [hY.1], by linarith [hY.2]⟩
          rw [add_sub_cancel] at this
          rw [p1, p2, p3]; linarith

end Insider
