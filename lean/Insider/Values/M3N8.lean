/-
Exact value of the game with m = 3 and n = 8. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N7

namespace Insider

def lines3_8 : List (ℚ × ℚ) := [(0, (2687/896)), ((1791/1792), 1), ((657/656), (655/656)), ((1967/656), 0)]

def replies3_8 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (41/56), (15/56), 0], [(7339/14672), (7333/14672), 0, 0]]⟩,
  ⟨[(1/1792), (1791/1792), 0], [[1, 0, 0, 0], [0, (41/56), (15/56), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (655/656), (1/656)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_8 : List Kink := [
  ⟨1, (2687/2688), [(71/168), (97/168), 0], [0, (168/97), 0], [0, 1, 0]⟩,
  ⟨(459/265), (4239/4240), [(71/265), (97/265), (97/265)], [0, (168/97), 3], [0, 1, 3]⟩,
  ⟨2, (1967/1968), [0, (97/123), (26/123)], [0, (168/97), 3], [0, 1, 3]⟩]

def pieces3_8 : List Piece := [
  ⟨0, 1, (0, (2687/896))⟩,
  ⟨1, (459/265), ((1791/1792), 1)⟩,
  ⟨(459/265), 2, ((657/656), (655/656))⟩,
  ⟨2, 3, ((1967/656), 0)⟩]

theorem level3_8 : levelOK 3 lines3_7 pieces3_7 lines3_8 replies3_8 kinks3_8
    pieces3_8 = true := by decide +kernel

theorem known3_8 : Known 3 8 lines3_8 pieces3_8 :=
  level_sound (by norm_num) known3_7 level3_8

/-- The value for m = 3 and n = 8, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_8 : IsLowest 3 8 lines3_8 :=
  known3_8.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
