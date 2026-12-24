/-
Exact value of the game with m = 3 and n = 1. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.Checker

namespace Insider

def lines3_1 : List (ℚ × ℚ) := [(0, 2), ((1/2), 1), (1, (1/2)), (2, 0)]

def replies3_1 : List Reply := [
  ⟨[1, 0, 0], [[1], [1], [1]]⟩,
  ⟨[(1/2), (1/2), 0], [[1], [1], [1]]⟩,
  ⟨[(1/2), 0, (1/2)], [[1], [1], [1]]⟩,
  ⟨[0, 0, 1], [[1], [1], [1]]⟩]

def kinks3_1 : List Kink := [
  ⟨1, (2/3), [(2/3), (1/3), 0], [0, 3, 0], [0, 0, 0]⟩,
  ⟨(3/2), (3/4), [(1/2), (1/4), (1/4)], [0, 3, 3], [0, 0, 0]⟩,
  ⟨2, (2/3), [(1/3), 0, (2/3)], [0, 0, 3], [0, 0, 0]⟩]

def pieces3_1 : List Piece := [
  ⟨0, 1, (0, 2)⟩,
  ⟨1, (3/2), ((1/2), 1)⟩,
  ⟨(3/2), 2, (1, (1/2))⟩,
  ⟨2, 3, (2, 0)⟩]

theorem level3_1 : levelOK 3 [(0, 0)] [⟨0, 3, (0, 0)⟩] lines3_1 replies3_1 kinks3_1
    pieces3_1 = true := by decide +kernel

theorem known3_1 : Known 3 1 lines3_1 pieces3_1 :=
  level_sound (by norm_num) (known_zero 3) level3_1

/-- The value for m = 3 and n = 1, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_1 : IsLowest 3 1 lines3_1 :=
  known3_1.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
