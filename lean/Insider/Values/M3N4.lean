/-
Exact value of the game with m = 3 and n = 4. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N3

namespace Insider

def lines3_4 : List (ℚ × ℚ) := [(0, (47/16)), ((31/32), 1), ((13/12), (11/12)), ((35/12), 0)]

def replies3_4 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (3/4), (1/4), 0], [(45/88), (43/88), 0, 0]]⟩,
  ⟨[(1/32), (31/32), 0], [[1, 0, 0, 0], [0, (3/4), (1/4), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (11/12), (1/12)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_4 : List Kink := [
  ⟨1, (47/48), [(5/12), (7/12), 0], [0, (12/7), 0], [0, 1, 0]⟩,
  ⟨(33/19), (75/76), [(5/19), (7/19), (7/19)], [0, (12/7), 3], [0, 1, 3]⟩,
  ⟨2, (35/36), [0, (7/9), (2/9)], [0, (12/7), 3], [0, 1, 3]⟩]

def pieces3_4 : List Piece := [
  ⟨0, 1, (0, (47/16))⟩,
  ⟨1, (33/19), ((31/32), 1)⟩,
  ⟨(33/19), 2, ((13/12), (11/12))⟩,
  ⟨2, 3, ((35/12), 0)⟩]

theorem level3_4 : levelOK 3 lines3_3 pieces3_3 lines3_4 replies3_4 kinks3_4
    pieces3_4 = true := by decide +kernel

theorem known3_4 : Known 3 4 lines3_4 pieces3_4 :=
  level_sound (by norm_num) known3_3 level3_4

/-- The value for m = 3 and n = 4, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_4 : IsLowest 3 4 lines3_4 :=
  known3_4.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
