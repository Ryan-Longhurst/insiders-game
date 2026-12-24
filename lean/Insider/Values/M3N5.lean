/-
Exact value of the game with m = 3 and n = 5. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N4

namespace Insider

def lines3_5 : List (ℚ × ℚ) := [(0, (131/44)), ((87/88), 1), ((33/32), (31/32)), ((95/32), 0)]

def replies3_5 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (8/11), (3/11), 0], [(172/341), (169/341), 0, 0]]⟩,
  ⟨[(1/88), (87/88), 0], [[1, 0, 0, 0], [0, (8/11), (3/11), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (31/32), (1/32)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_5 : List Kink := [
  ⟨1, (131/132), [(14/33), (19/33), 0], [0, (33/19), 0], [0, 1, 0]⟩,
  ⟨(45/26), (207/208), [(7/26), (19/52), (19/52)], [0, (33/19), 3], [0, 1, 3]⟩,
  ⟨2, (95/96), [0, (19/24), (5/24)], [0, (33/19), 3], [0, 1, 3]⟩]

def pieces3_5 : List Piece := [
  ⟨0, 1, (0, (131/44))⟩,
  ⟨1, (45/26), ((87/88), 1)⟩,
  ⟨(45/26), 2, ((33/32), (31/32))⟩,
  ⟨2, 3, ((95/32), 0)⟩]

theorem level3_5 : levelOK 3 lines3_4 pieces3_4 lines3_5 replies3_5 kinks3_5
    pieces3_5 = true := by decide +kernel

theorem known3_5 : Known 3 5 lines3_5 pieces3_5 :=
  level_sound (by norm_num) known3_4 level3_5

/-- The value for m = 3 and n = 5, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_5 : IsLowest 3 5 lines3_5 :=
  known3_5.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
