/-
Exact value of the game with m = 3 and n = 10. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N9

namespace Insider

def lines3_10 : List (ℚ × ℚ) := [(0, (20063/6688)), ((13375/13376), 1), ((4897/4896), (4895/4896)), ((14687/4896), 0)]

def replies3_10 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (153/209), (56/209), 0], [(1023111/2046110), (1022999/2046110), 0, 0]]⟩,
  ⟨[(1/13376), (13375/13376), 0], [[1, 0, 0, 0], [0, (153/209), (56/209), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (4895/4896), (1/4896)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_10 : List Kink := [
  ⟨1, (20063/20064), [(265/627), (362/627), 0], [0, (627/362), 0], [0, 1, 0]⟩,
  ⟨(1713/989), (31647/31648), [(265/989), (362/989), (362/989)], [0, (627/362), 3], [0, 1, 3]⟩,
  ⟨2, (14687/14688), [0, (362/459), (97/459)], [0, (627/362), 3], [0, 1, 3]⟩]

def pieces3_10 : List Piece := [
  ⟨0, 1, (0, (20063/6688))⟩,
  ⟨1, (1713/989), ((13375/13376), 1)⟩,
  ⟨(1713/989), 2, ((4897/4896), (4895/4896))⟩,
  ⟨2, 3, ((14687/4896), 0)⟩]

theorem level3_10 : levelOK 3 lines3_9 pieces3_9 lines3_10 replies3_10 kinks3_10
    pieces3_10 = true := by decide +kernel

theorem known3_10 : Known 3 10 lines3_10 pieces3_10 :=
  level_sound (by norm_num) known3_9 level3_10

/-- The value for m = 3 and n = 10, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_10 : IsLowest 3 10 lines3_10 :=
  known3_10.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
