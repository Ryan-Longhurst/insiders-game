/-
Exact value of the game with m = 3 and n = 7. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N6

namespace Insider

def lines3_7 : List (ℚ × ℚ) := [(0, (983/328)), ((655/656), 1), ((241/240), (239/240)), ((719/240), 0)]

def replies3_7 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (30/41), (11/41), 0], [(4905/9799), (4894/9799), 0, 0]]⟩,
  ⟨[(1/656), (655/656), 0], [[1, 0, 0, 0], [0, (30/41), (11/41), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (239/240), (1/240)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_7 : List Kink := [
  ⟨1, (983/984), [(52/123), (71/123), 0], [0, (123/71), 0], [0, 1, 0]⟩,
  ⟨(168/97), (1551/1552), [(26/97), (71/194), (71/194)], [0, (123/71), 3], [0, 1, 3]⟩,
  ⟨2, (719/720), [0, (71/90), (19/90)], [0, (123/71), 3], [0, 1, 3]⟩]

def pieces3_7 : List Piece := [
  ⟨0, 1, (0, (983/328))⟩,
  ⟨1, (168/97), ((655/656), 1)⟩,
  ⟨(168/97), 2, ((241/240), (239/240))⟩,
  ⟨2, 3, ((719/240), 0)⟩]

theorem level3_7 : levelOK 3 lines3_6 pieces3_6 lines3_7 replies3_7 kinks3_7
    pieces3_7 = true := by decide +kernel

theorem known3_7 : Known 3 7 lines3_7 pieces3_7 :=
  level_sound (by norm_num) known3_6 level3_7

/-- The value for m = 3 and n = 7, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_7 : IsLowest 3 7 lines3_7 :=
  known3_7.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
