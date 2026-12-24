/-
Exact value of the game with m = 4 and n = 1. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.Checker

namespace Insider

def lines4_1 : List (ℚ × ℚ) := [(0, 3), ((1/3), 2), ((2/3), (4/3)), ((5/4), (3/4)), ((5/3), (1/2)), (2, (1/3)), (3, 0)]

def replies4_1 : List Reply := [
  ⟨[1, 0, 0, 0], [[1], [1], [1], [1]]⟩,
  ⟨[(2/3), (1/3), 0, 0], [[1], [1], [1], [1]]⟩,
  ⟨[(2/3), 0, (1/3), 0], [[1], [1], [1], [1]]⟩,
  ⟨[(1/2), 0, (1/4), (1/4)], [[1], [1], [1], [1]]⟩,
  ⟨[(1/3), (1/6), 0, (1/2)], [[1], [1], [1], [1]]⟩,
  ⟨[(1/3), 0, 0, (2/3)], [[1], [1], [1], [1]]⟩,
  ⟨[0, 0, 0, 1], [[1], [1], [1], [1]]⟩]

def kinks4_1 : List Kink := [
  ⟨1, (3/4), [(3/4), (1/4), 0, 0], [0, 4, 0, 0], [0, 0, 0, 0]⟩,
  ⟨(4/3), (8/9), [(2/3), (2/9), (1/9), 0], [0, 4, 4, 0], [0, 0, 0, 0]⟩,
  ⟨2, 1, [(1/2), 0, (1/2), 0], [0, 0, 4, 0], [0, 0, 0, 0]⟩,
  ⟨(5/2), (15/16), [(3/8), (1/8), (1/16), (7/16)], [0, 4, 4, 4], [0, 0, 0, 0]⟩,
  ⟨(8/3), (8/9), [(1/3), (1/9), 0, (5/9)], [0, 4, 0, 4], [0, 0, 0, 0]⟩,
  ⟨3, (3/4), [(1/4), 0, 0, (3/4)], [0, 0, 0, 4], [0, 0, 0, 0]⟩]

def pieces4_1 : List Piece := [
  ⟨0, 1, (0, 3)⟩,
  ⟨1, (4/3), ((1/3), 2)⟩,
  ⟨(4/3), 2, ((2/3), (4/3))⟩,
  ⟨2, (5/2), ((5/4), (3/4))⟩,
  ⟨(5/2), (8/3), ((5/3), (1/2))⟩,
  ⟨(8/3), 3, (2, (1/3))⟩,
  ⟨3, 4, (3, 0)⟩]

theorem level4_1 : levelOK 4 [(0, 0)] [⟨0, 4, (0, 0)⟩] lines4_1 replies4_1 kinks4_1
    pieces4_1 = true := by decide +kernel

theorem known4_1 : Known 4 1 lines4_1 pieces4_1 :=
  level_sound (by norm_num) (known_zero 4) level4_1

/-- The value for m = 4 and n = 1, at every belief: the lowest of 7 explicit lines. -/
theorem exact4_1 : IsLowest 4 1 lines4_1 :=
  known4_1.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
