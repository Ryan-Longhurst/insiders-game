/-
Exact value of the game with m = 3 and n = 6. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N5

namespace Insider

def lines3_6 : List (ℚ × ℚ) := [(0, (359/120)), ((239/240), 1), ((89/88), (87/88)), ((263/88), 0)]

def replies3_6 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (11/15), (4/15), 0], [(1309/2610), (1301/2610), 0, 0]]⟩,
  ⟨[(1/240), (239/240), 0], [[1, 0, 0, 0], [0, (11/15), (4/15), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (87/88), (1/88)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_6 : List Kink := [
  ⟨1, (359/360), [(19/45), (26/45), 0], [0, (45/26), 0], [0, 1, 0]⟩,
  ⟨(123/71), (567/568), [(19/71), (26/71), (26/71)], [0, (45/26), 3], [0, 1, 3]⟩,
  ⟨2, (263/264), [0, (26/33), (7/33)], [0, (45/26), 3], [0, 1, 3]⟩]

def pieces3_6 : List Piece := [
  ⟨0, 1, (0, (359/120))⟩,
  ⟨1, (123/71), ((239/240), 1)⟩,
  ⟨(123/71), 2, ((89/88), (87/88))⟩,
  ⟨2, 3, ((263/88), 0)⟩]

theorem level3_6 : levelOK 3 lines3_5 pieces3_5 lines3_6 replies3_6 kinks3_6
    pieces3_6 = true := by decide +kernel

theorem known3_6 : Known 3 6 lines3_6 pieces3_6 :=
  level_sound (by norm_num) known3_5 level3_6

/-- The value for m = 3 and n = 6, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_6 : IsLowest 3 6 lines3_6 :=
  known3_6.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
