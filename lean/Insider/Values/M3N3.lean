/-
Exact value of the game with m = 3 and n = 3. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N2

namespace Insider

def lines3_3 : List (ℚ × ℚ) := [(0, (17/6)), ((11/12), 1), ((5/4), (3/4)), ((11/4), 0)]

def replies3_3 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (2/3), (1/3), 0], [(5/9), (4/9), 0, 0]]⟩,
  ⟨[(1/12), (11/12), 0], [[1, 0, 0, 0], [0, (2/3), (1/3), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (3/4), (1/4)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_3 : List Kink := [
  ⟨1, (17/18), [(4/9), (5/9), 0], [0, (9/5), 0], [0, 1, 0]⟩,
  ⟨(12/7), (27/28), [(2/7), (5/14), (5/14)], [0, (9/5), 3], [0, 1, 3]⟩,
  ⟨2, (11/12), [0, (5/6), (1/6)], [0, (9/5), 3], [0, 1, 3]⟩]

def pieces3_3 : List Piece := [
  ⟨0, 1, (0, (17/6))⟩,
  ⟨1, (12/7), ((11/12), 1)⟩,
  ⟨(12/7), 2, ((5/4), (3/4))⟩,
  ⟨2, 3, ((11/4), 0)⟩]

theorem level3_3 : levelOK 3 lines3_2 pieces3_2 lines3_3 replies3_3 kinks3_3
    pieces3_3 = true := by decide +kernel

theorem known3_3 : Known 3 3 lines3_3 pieces3_3 :=
  level_sound (by norm_num) known3_2 level3_3

/-- The value for m = 3 and n = 3, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_3 : IsLowest 3 3 lines3_3 :=
  known3_3.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
