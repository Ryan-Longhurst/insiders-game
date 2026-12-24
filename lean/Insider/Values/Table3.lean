/-
**Table 3** of the paper: exact values `V_n(x)` for small `n`. The full solutions, at every belief,
are the theorems `exact3_1` to `exact5_5` in the files `M3N1.lean` to `M5N5.lean`.
-/
import Insider.Values.M3N10
import Insider.Values.M4N8
import Insider.Values.M5N5

namespace Insider

/-- Table 3, columns `m = 3`, `x = 1` and `x = 2`. -/
theorem values_three :
    (V 3 1 1 = 2 / 3 ∧ V 3 2 1 = 5 / 6 ∧ V 3 3 1 = 17 / 18 ∧ V 3 4 1 = 47 / 48 ∧
      V 3 5 1 = 131 / 132) ∧
    (V 3 1 2 = 2 / 3 ∧ V 3 2 2 = 5 / 6 ∧ V 3 3 2 = 11 / 12 ∧ V 3 4 2 = 35 / 36 ∧
      V 3 5 2 = 95 / 96) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using known3_1.eval 1 (2 / 3) (by decide +kernel)
  · simpa using known3_2.eval 1 (5 / 6) (by decide +kernel)
  · simpa using known3_3.eval 1 (17 / 18) (by decide +kernel)
  · simpa using known3_4.eval 1 (47 / 48) (by decide +kernel)
  · simpa using known3_5.eval 1 (131 / 132) (by decide +kernel)
  · simpa using known3_1.eval 2 (2 / 3) (by decide +kernel)
  · simpa using known3_2.eval 2 (5 / 6) (by decide +kernel)
  · simpa using known3_3.eval 2 (11 / 12) (by decide +kernel)
  · simpa using known3_4.eval 2 (35 / 36) (by decide +kernel)
  · simpa using known3_5.eval 2 (95 / 96) (by decide +kernel)

/-- Table 3, columns `m = 4`, `x = 1`, `x = 2` and `x = 3`. -/
theorem values_four :
    (V 4 1 1 = 3 / 4 ∧ V 4 2 1 = 1 ∧ V 4 3 1 = 23 / 20 ∧ V 4 4 1 = 775 / 608 ∧
      V 4 5 1 = 91973 / 68088) ∧
    (V 4 1 2 = 1 ∧ V 4 2 2 = 113 / 90 ∧ V 4 3 2 = 401 / 264 ∧ V 4 4 2 = 241 / 144 ∧
      V 4 5 2 = 53743 / 30096) ∧
    (V 4 1 3 = 3 / 4 ∧ V 4 2 3 = 1 ∧ V 4 3 3 = 203 / 180 ∧ V 4 4 3 = 665 / 528 ∧
      V 4 5 3 = 385 / 288) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using known4_1.eval 1 (3 / 4) (by decide +kernel)
  · simpa using known4_2.eval 1 1 (by decide +kernel)
  · simpa using known4_3.eval 1 (23 / 20) (by decide +kernel)
  · simpa using known4_4.eval 1 (775 / 608) (by decide +kernel)
  · simpa using known4_5.eval 1 (91973 / 68088) (by decide +kernel)
  · simpa using known4_1.eval 2 1 (by decide +kernel)
  · simpa using known4_2.eval 2 (113 / 90) (by decide +kernel)
  · simpa using known4_3.eval 2 (401 / 264) (by decide +kernel)
  · simpa using known4_4.eval 2 (241 / 144) (by decide +kernel)
  · simpa using known4_5.eval 2 (53743 / 30096) (by decide +kernel)
  · simpa using known4_1.eval 3 (3 / 4) (by decide +kernel)
  · simpa using known4_2.eval 3 1 (by decide +kernel)
  · simpa using known4_3.eval 3 (203 / 180) (by decide +kernel)
  · simpa using known4_4.eval 3 (665 / 528) (by decide +kernel)
  · simpa using known4_5.eval 3 (385 / 288) (by decide +kernel)

/-- Table 3, column `m = 5`, `x = 5/2`. The last two are the fractions behind `2.139839...` and
`2.326702...`. -/
theorem values_five :
    V 5 1 (5 / 2) = 5 / 4 ∧ V 5 2 (5 / 2) = 617 / 384 ∧ V 5 3 (5 / 2) = 1671835 / 882672 ∧
    V 5 4 (5 / 2) = 1549203632494 / 723981391095 ∧
    V 5 5 (5 / 2) = 6034168661997836142293137 / 2593442592791412808612528 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using known5_1.eval (5 / 2) (5 / 4) (by decide +kernel)
  · simpa using known5_2.eval (5 / 2) (617 / 384) (by decide +kernel)
  · simpa using known5_3.eval (5 / 2) (1671835 / 882672) (by decide +kernel)
  · simpa using known5_4.eval (5 / 2) (1549203632494 / 723981391095) (by decide +kernel)
  · simpa using known5_5.eval (5 / 2)
      (6034168661997836142293137 / 2593442592791412808612528) (by decide +kernel)

/-- The six decimals printed in Table 3 are cut off, not rounded. -/
theorem values_five_decimals :
    V 5 4 (5 / 2) ∈ Set.Ico (2.139839 : ℝ) 2.139840 ∧
    V 5 5 (5 / 2) ∈ Set.Ico (2.326702 : ℝ) 2.326703 := by
  obtain ⟨-, -, -, h4, h5⟩ := values_five
  rw [h4, h5]
  constructor <;> constructor <;> norm_num

/-- Other values quoted in the README of the repository, all at `p = 1/2`: the longest games solved
for `m = 3` and `m = 4`, and the small example with one and two rounds. -/
theorem values_readme :
    V 3 10 (3 / 2) = 26751/26752 ∧ V 4 8 2 ∈ Set.Ioo (1.9383493954315 : ℝ) 1.9383493954325 ∧
    V 3 1 (3 / 2) = 3/4 ∧ V 3 2 (3 / 2) = 7/8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using known3_10.eval (3 / 2) (26751/26752) (by decide +kernel)
  · have h := known4_8.eval 2
      (5801391191119633004640335/2992954317107379711066624) (by decide +kernel)
    rw [Rat.cast_ofNat] at h
    rw [h]
    constructor <;> norm_num
  · simpa using known3_1.eval (3 / 2) (3/4) (by decide +kernel)
  · simpa using known3_2.eval (3 / 2) (7/8) (by decide +kernel)

/-- Kreps's numbers `δ_0 = 0`, `δ_1 = 2`, `δ_{n+1} = 2 (δ_n + δ_{n-1})`. -/
def kreps : ℕ → ℚ
  | 0 => 0
  | 1 => 2
  | n + 2 => 2 * (kreps (n + 1) + kreps n)

/-- Kreps's formula `W - V_n = 1 / (3 δ_{n-1})` at `x = 2`, `m = 3`, for `2 ≤ n ≤ 10`. (The paper
quotes it for every `n ≥ 2`; this checks the range that we solved.) -/
theorem kreps_formula {n : ℕ} (h2 : 2 ≤ n) (h10 : n ≤ 10) :
    1 - V 3 n 2 = ((1 / (3 * kreps (n - 1)) : ℚ) : ℝ) := by
  have key : ∀ (k : ℕ) (v : ℚ), V 3 k ((2 : ℚ) : ℝ) = v → 1 - v = 1 / (3 * kreps (k - 1)) →
      1 - V 3 k 2 = ((1 / (3 * kreps (k - 1)) : ℚ) : ℝ) := by
    intro k v h1 h
    rw [← h, Rat.cast_sub, Rat.cast_one, ← h1, Rat.cast_ofNat]
  interval_cases n
  · exact key 2 _ (known3_2.eval 2 (5 / 6) (by decide +kernel)) (by decide +kernel)
  · exact key 3 _ (known3_3.eval 2 (11 / 12) (by decide +kernel)) (by decide +kernel)
  · exact key 4 _ (known3_4.eval 2 (35 / 36) (by decide +kernel)) (by decide +kernel)
  · exact key 5 _ (known3_5.eval 2 (95 / 96) (by decide +kernel)) (by decide +kernel)
  · exact key 6 _ (known3_6.eval 2 (263 / 264) (by decide +kernel)) (by decide +kernel)
  · exact key 7 _ (known3_7.eval 2 (719 / 720) (by decide +kernel)) (by decide +kernel)
  · exact key 8 _ (known3_8.eval 2 (1967 / 1968) (by decide +kernel)) (by decide +kernel)
  · exact key 9 _ (known3_9.eval 2 (5375 / 5376) (by decide +kernel)) (by decide +kernel)
  · exact key 10 _ (known3_10.eval 2 (14687 / 14688) (by decide +kernel)) (by decide +kernel)

end Insider
