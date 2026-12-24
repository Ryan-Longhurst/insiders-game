/-
The remark in the introduction about hidden bids: if losing bids stay hidden, then for `m = 4`,
`n = 2` and `p = 1/2` the value is exactly `13/10`, more than the `113/90` of the paper's game.

After a round everybody knows who bought and at what price. So the loser's bid is the only thing
that can stay hidden: the winner does not learn it, and the loser learns the winner's bid.
-/
import Insider.Repeated
import Mathlib.Tactic.FinCases

open Finset

namespace Insider.Hidden

/-- What the insider sees of a round `(insider's bid, opponent's bid)`: their own bid, and the
opponent's bid unless it lost. -/
def seenByInsider {m : ℕ} (a : Fin m × Fin m) : Fin m × Option (Fin m) :=
  (a.1, if a.2 < a.1 then none else some a.2)

/-- What the opponent sees of a round: their own bid, and the insider's bid unless it lost. -/
def seenByOpponent {m : ℕ} (a : Fin m × Fin m) : Fin m × Option (Fin m) :=
  (a.2, if a.1 < a.2 then none else some a.1)

/-- An insider strategy that uses only what the insider sees when losing bids are hidden. -/
def InsiderBlind {m : ℕ} (σ : Strategy m) : Prop :=
  ∀ h h', h.map seenByInsider = h'.map seenByInsider → σ h = σ h'

/-- An opponent strategy that uses only what the opponent sees when losing bids are hidden. -/
def OpponentBlind {m : ℕ} (τ : Strategy m) : Prop :=
  ∀ h h', h.map seenByOpponent = h'.map seenByOpponent → τ h = τ h'

/-- Four chances. -/
def mix (a b c d : ℝ) (h : (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∧ a + b + c + d = 1) : Mix 4 where
  y := ![a, b, c, d]
  nonneg i := by fin_cases i <;> simp [h]
  sum := by simp [Fin.sum_univ_four, h.2]

@[simp] theorem mix_y (a b c d : ℝ) (h) : (mix a b c d h).y = ![a, b, c, d] := rfl

/-- The insider's plan if the share is worthless, as a function of what they see. -/
noncomputable def low : List (Fin 4 × Option (Fin 4)) → Mix 4
  | [] => mix (8 / 15) (4 / 15) (1 / 5) 0 (by norm_num)
  | a :: _ => if a = (0, some 3) then mix 0 0 1 0 (by norm_num) else mix 1 0 0 0 (by norm_num)

/-- The insider's plan if the share is worth 4. -/
noncomputable def high : List (Fin 4 × Option (Fin 4)) → Mix 4
  | [] => mix 0 (4 / 15) (3 / 5) (2 / 15) (by norm_num)
  | a :: _ =>
    if a = (1, some 3) then mix 0 0 (5 / 8) (3 / 8) (by norm_num)
    else if a = (1, some 2) then mix 0 1 0 0 (by norm_num)
    else if a.1 = 1 then mix 0 0 1 0 (by norm_num)
    else if a = (2, some 3) then mix 0 (7 / 27) (20 / 27) 0 (by norm_num)
    else mix 0 0 0 1 (by norm_num)

/-- The opponent's plan. -/
noncomputable def opp : List (Fin 4 × Option (Fin 4)) → Mix 4
  | [] => mix (1 / 5) (1 / 5) (3 / 5) 0 (by norm_num)
  | a :: _ =>
    if a = (0, some 1) ∨ a = (1, some 1) then mix (1 / 2) 0 (1 / 2) 0 (by norm_num)
    else if a = (0, some 0) ∨ a = (1, none) then mix 1 0 0 0 (by norm_num)
    else if a = (2, none) then mix (2 / 3) (1 / 3) 0 0 (by norm_num)
    else if a = (2, some 2) then mix (1 / 3) 0 0 (2 / 3) (by norm_num)
    else mix 0 0 0 1 (by norm_num)

/-- What the insider earns in the second round after the bids `a`. -/
noncomputable def second (c : ℝ) (σ τ : Strategy 4) (a : Fin 4 × Fin 4) : ℝ :=
  ∑ k, ∑ l, (σ [a]).y k * (τ [a]).y l * pay k l c

theorem total_two (c : ℝ) (σ τ : Strategy 4) : total c 2 σ τ =
    ∑ i, ∑ j, (σ []).y i * (τ []).y j * (pay i j c + second c σ τ (i, j)) := by
  simp only [total, second, Strategy.after, add_zero]

/-- A weighted average of numbers above `v` is above `v`. -/
theorem le_avg (M : Mix 4) {G : Fin 4 → ℝ} {v : ℝ} (h : ∀ j, v ≤ G j) : v ≤ ∑ j, M.y j * G j :=
  calc v = ∑ j, M.y j * v := by rw [← sum_mul, M.sum, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (M.nonneg j)

theorem avg_le (M : Mix 4) {G : Fin 4 → ℝ} {v : ℝ} (h : ∀ j, G j ≤ v) : ∑ j, M.y j * G j ≤ v :=
  calc _ ≤ ∑ j, M.y j * v := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (M.nonneg j)
    _ = v := by rw [← sum_mul, M.sum, one_mul]

theorem mix_facts (M : Mix 4) :
    0 ≤ M.y 0 ∧ 0 ≤ M.y 1 ∧ 0 ≤ M.y 2 ∧ 0 ≤ M.y 3 ∧ M.y 3 = 1 - M.y 0 - M.y 1 - M.y 2 := by
  have := M.sum
  rw [Fin.sum_univ_four] at this
  exact ⟨M.nonneg 0, M.nonneg 1, M.nonneg 2, M.nonneg 3, by linarith⟩

/-- The insider can guarantee `13/10`. -/
theorem insider_gets (τ : Strategy 4) (hτ : OpponentBlind τ) :
    13 / 10 ≤ profit (1 / 2) 2 (fun h => high (h.map seenByInsider))
      (fun h => low (h.map seenByInsider)) τ := by
  have e1 : τ [(1, 2)] = τ [(0, 2)] := hτ _ _ (by decide)
  have e2 : τ [(1, 3)] = τ [(0, 3)] := hτ _ _ (by decide)
  have e3 : τ [(2, 3)] = τ [(0, 3)] := hτ _ _ (by decide)
  rw [profit, total_two, total_two]
  have key : ∀ j : Fin 4, 13 / 10 ≤
      1 / 2 * ∑ i, (high []).y i * (pay i j ((4 : ℕ) : ℝ) + second ((4 : ℕ) : ℝ)
        (fun h => high (h.map seenByInsider)) τ (i, j)) +
      (1 - 1 / 2) * ∑ i, (low []).y i * (pay i j 0 + second 0
        (fun h => low (h.map seenByInsider)) τ (i, j)) := by
    intro j
    fin_cases j
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (τ [(0, 0)])
      obtain ⟨b0, b1, b2, b3, b4⟩ := mix_facts (τ [(1, 0)])
      obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (τ [(2, 0)])
      obtain ⟨d0, d1, d2, d3, d4⟩ := mix_facts (τ [(3, 0)])
      simp [second, Fin.sum_univ_four, high, low, seenByInsider, pay, a4, b4, c4, d4]
      linarith
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (τ [(0, 1)])
      obtain ⟨b0, b1, b2, b3, b4⟩ := mix_facts (τ [(1, 1)])
      obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (τ [(2, 1)])
      obtain ⟨d0, d1, d2, d3, d4⟩ := mix_facts (τ [(3, 1)])
      simp [second, Fin.sum_univ_four, high, low, seenByInsider, pay, a4, b4, c4, d4]
      linarith
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (τ [(0, 2)])
      obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (τ [(2, 2)])
      obtain ⟨d0, d1, d2, d3, d4⟩ := mix_facts (τ [(3, 2)])
      simp [second, Fin.sum_univ_four, high, low, seenByInsider, pay, e1, a4, c4, d4]
      linarith
    · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (τ [(0, 3)])
      obtain ⟨d0, d1, d2, d3, d4⟩ := mix_facts (τ [(3, 3)])
      simp [second, Fin.sum_univ_four, high, low, seenByInsider, pay, e2, e3, a4, d4]
      linarith
  refine (le_avg (τ []) key).trans (le_of_eq ?_)
  simp only [List.map_nil, Fin.sum_univ_four]
  ring

/-- The opponent can hold every insider to `13/10`. -/
theorem opponent_holds (σhigh σlow : Strategy 4) (h1 : InsiderBlind σhigh)
    (h2 : InsiderBlind σlow) :
    profit (1 / 2) 2 σhigh σlow (fun h => opp (h.map seenByOpponent)) ≤ 13 / 10 := by
  have key : ∀ c T : ℝ, (c = 0 ∧ T = 8 / 5 ∨ c = 4 ∧ T = 1) → ∀ σ : Strategy 4, InsiderBlind σ →
      total c 2 σ (fun h => opp (h.map seenByOpponent)) ≤ T := by
    intro c T hc σ hσ
    have e1 : σ [(2, 1)] = σ [(2, 0)] := hσ _ _ (by decide)
    have e2 : σ [(3, 1)] = σ [(3, 0)] := hσ _ _ (by decide)
    have e3 : σ [(3, 2)] = σ [(3, 0)] := hσ _ _ (by decide)
    rw [total_two]
    have : ∀ i : Fin 4, ∑ j, (opp []).y j * (pay i j c + second c σ
        (fun h => opp (h.map seenByOpponent)) (i, j)) ≤ T := by
      intro i
      fin_cases i
      · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (σ [(0, 0)])
        obtain ⟨b0, b1, b2, b3, b4⟩ := mix_facts (σ [(0, 1)])
        obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (σ [(0, 2)])
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [second, Fin.sum_univ_four, opp, seenByOpponent, pay, a4, b4, c4] <;> linarith
      · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (σ [(1, 0)])
        obtain ⟨b0, b1, b2, b3, b4⟩ := mix_facts (σ [(1, 1)])
        obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (σ [(1, 2)])
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [second, Fin.sum_univ_four, opp, seenByOpponent, pay, a4, b4, c4] <;> linarith
      · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (σ [(2, 0)])
        obtain ⟨c0, c1, c2, c3, c4⟩ := mix_facts (σ [(2, 2)])
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [second, Fin.sum_univ_four, opp, seenByOpponent, pay, e1, a4, c4] <;> linarith
      · obtain ⟨a0, a1, a2, a3, a4⟩ := mix_facts (σ [(3, 0)])
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [second, Fin.sum_univ_four, opp, seenByOpponent, pay, e2, e3, a4] <;> linarith
    refine le_trans (le_of_eq ?_) (avg_le (σ []) this)
    simp only [List.map_nil, mul_sum, mul_assoc]
  rw [profit]
  have k1 := key ((4 : ℕ) : ℝ) 1 (Or.inr ⟨by norm_num, rfl⟩) σhigh h1
  have k2 := key 0 (8 / 5) (Or.inl ⟨rfl, rfl⟩) σlow h2
  exact (show ∀ A B : ℝ, A ≤ 1 → B ≤ 8 / 5 → 1 / 2 * A + (1 - 1 / 2) * B ≤ 13 / 10 from
    fun A B _ _ => by linarith) _ _ k1 k2

/-- **The remark on hidden bids.** With losing bids hidden, the two-round game with `m = 4` and
`p = 1/2` has value `13/10`. -/
theorem hidden_value :
    (∃ σhigh σlow : Strategy 4, InsiderBlind σhigh ∧ InsiderBlind σlow ∧
      ∀ τ, OpponentBlind τ → 13 / 10 ≤ profit (1 / 2) 2 σhigh σlow τ) ∧
    (∃ τ : Strategy 4, OpponentBlind τ ∧ ∀ σhigh σlow, InsiderBlind σhigh → InsiderBlind σlow →
      profit (1 / 2) 2 σhigh σlow τ ≤ 13 / 10) :=
  ⟨⟨_, _, fun h h' e => by simp only [e], fun h h' e => by simp only [e], insider_gets⟩,
    ⟨_, fun h h' e => by simp only [e], opponent_holds⟩⟩

end Insider.Hidden
