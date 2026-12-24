/-
Exact value of the game with m = 3 and n = 9. Made by tools/make_values.py, checked by Lean.
-/
import Insider.Values.M3N8

namespace Insider

def lines3_9 : List (ℚ × ℚ) := [(0, (7343/2448)), ((4895/4896), 1), ((1793/1792), (1791/1792)), ((5375/1792), 0)]

def replies3_9 : List Reply := [
  ⟨[1, 0, 0], [[1, 0, 0, 0], [0, (112/153), (41/153), 0], [(137032/274023), (136991/274023), 0, 0]]⟩,
  ⟨[(1/4896), (4895/4896), 0], [[1, 0, 0, 0], [0, (112/153), (41/153), 0], [0, 0, 0, 1]]⟩,
  ⟨[0, (1791/1792), (1/1792)], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩,
  ⟨[0, 0, 1], [[0, 1, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩]

def kinks3_9 : List Kink := [
  ⟨1, (7343/7344), [(194/459), (265/459), 0], [0, (459/265), 0], [0, 1, 0]⟩,
  ⟨(627/362), (11583/11584), [(97/362), (265/724), (265/724)], [0, (459/265), 3], [0, 1, 3]⟩,
  ⟨2, (5375/5376), [0, (265/336), (71/336)], [0, (459/265), 3], [0, 1, 3]⟩]

def pieces3_9 : List Piece := [
  ⟨0, 1, (0, (7343/2448))⟩,
  ⟨1, (627/362), ((4895/4896), 1)⟩,
  ⟨(627/362), 2, ((1793/1792), (1791/1792))⟩,
  ⟨2, 3, ((5375/1792), 0)⟩]

theorem level3_9 : levelOK 3 lines3_8 pieces3_8 lines3_9 replies3_9 kinks3_9
    pieces3_9 = true := by decide +kernel

theorem known3_9 : Known 3 9 lines3_9 pieces3_9 :=
  level_sound (by norm_num) known3_8 level3_9

/-- The value for m = 3 and n = 9, at every belief: the lowest of 4 explicit lines. -/
theorem exact3_9 : IsLowest 3 9 lines3_9 :=
  known3_9.isLowest (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Insider
