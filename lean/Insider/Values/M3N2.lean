/-
Exact value of the game with m = 3 and n = 2. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N1

namespace Insider

def lines3_2 : List (ℚ × ℚ) := [(0, (5/2)), ((3/4), 1), ((3/2), (1/2)), ((5/2), 0)]

def replies3_2 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, 0, 1, 0], [(1/2), (1/2), 0, 0]]⟩,
  ⟨[(1/4), (3/4), 0], [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (1/2), (1/2)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_2 : List Kink := [
  ⟨1, (5/6), [(1/2), (1/2), 0], [0, 2, 0], [0, 2, 0]⟩,
  ⟨(9/5), (9/10), [(1/5), (2/5), (2/5)], [0, (3/2), 3], [0, 1, 3]⟩,
  ⟨2, (5/6), [0, (2/3), (1/3)], [0, (3/2), 3], [0, 1, 3]⟩]

def pieces3_2 : List Piece := [
  ⟨0, 1, (0, (5/2))⟩,
  ⟨1, (9/5), ((3/4), 1)⟩,
  ⟨(9/5), 2, ((3/2), (1/2))⟩,
  ⟨2, 3, ((5/2), 0)⟩]

theorem level3_2 : levelOK 3 lines3_1 pieces3_1 lines3_2 replies3_2 kinks3_2
    pieces3_2 = true := by decide +kernel

theorem known3_2 : Known 3 2 lines3_2 pieces3_2 :=
  level_sound (by norm_num) known3_1 level3_2

/-- The value for m = 3 and n = 2, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_2 : IsLowest 3 2 lines3_2 :=
  known3_2.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
