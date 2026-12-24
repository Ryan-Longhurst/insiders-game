/-
Piecewise linear functions given by a list of rational nodes.
-/
import Insider.Start

namespace Insider

/-- Linear interpolation between the points of a list of pairs (position, value). It is written
for any field, so that the same definition can be computed in `ℚ` and used in `ℝ`. -/
def pl {K : Type*} [Field K] [LinearOrder K] : List (K × K) → K → K
  | [], _ => 0
  | [a], _ => a.2
  | a :: b :: l, X =>
      if X ≤ b.1 then a.2 + (b.2 - a.2) * ((X - a.1) / (b.1 - a.1)) else pl (b :: l) X

/-- Pairs of neighbouring nodes. -/
def pieces {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: l => (a, b) :: pieces (b :: l)

theorem mem_of_pieces {α : Type*} : ∀ {L : List α} {e : α × α}, e ∈ pieces L → e.1 ∈ L ∧ e.2 ∈ L
  | [], _, h => by simp [pieces] at h
  | [_], _, h => by simp [pieces] at h
  | a :: b :: l, e, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp
    · have := mem_of_pieces (L := b :: l) h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- The nodes as real numbers. -/
def realL (L : List (ℚ × ℚ)) : List (ℝ × ℝ) := L.map fun e => ((e.1 : ℝ), (e.2 : ℝ))

/-- Computing in `ℚ` gives the right real number. -/
theorem pl_cast : ∀ (L : List (ℚ × ℚ)) (t : ℚ), pl (realL L) (t : ℝ) = ((pl L t : ℚ) : ℝ)
  | [], t => by simp [pl, realL]
  | [a], t => by simp [pl, realL]
  | a :: b :: l, t => by
    have ih := pl_cast (b :: l) t
    simp only [realL, List.map_cons] at ih ⊢
    unfold pl
    simp only [Rat.cast_le]
    split_ifs
    · push_cast; ring
    · exact ih

/-- On `[first, last]` the function is given by one of its pieces. -/
theorem pl_piece : ∀ (L : List (ℝ × ℝ)) (a : ℝ × ℝ), (∀ e ∈ pieces (a :: L), e.1.1 < e.2.1) →
    L ≠ [] → ∀ X, a.1 ≤ X → X ≤ ((a :: L).getLast (List.cons_ne_nil _ _)).1 →
    ∃ e ∈ pieces (a :: L), e.1.1 ≤ X ∧ X ≤ e.2.1 ∧
      pl (a :: L) X = e.1.2 + (e.2.2 - e.1.2) * ((X - e.1.1) / (e.2.1 - e.1.1))
  | [], _, _, h, _, _, _ => absurd rfl h
  | b :: l, a, hs, _, X, h1, h2 => by
    by_cases hX : X ≤ b.1
    · exact ⟨(a, b), by simp [pieces], h1, hX, by simp [pl, hX]⟩
    · push Not at hX
      rcases l with _ | ⟨c, l⟩
      · simp at h2; linarith
      · obtain ⟨e, he, h3, h4, h5⟩ := pl_piece (c :: l) b
          (fun e he => hs e (by simp only [pieces, List.mem_cons] at he ⊢; exact Or.inr he))
          (List.cons_ne_nil _ _) X hX.le (by simpa using h2)
        refine ⟨e, List.mem_cons_of_mem _ he, h3, h4, ?_⟩
        rw [← h5, pl, ite_eq_right (not_le.2 hX)]

/-- Data for one unit interval `[k, k+1]`, in the local coordinate `t = x - k`: the first node is
at `t = 0`, the last at `t = 1`, and the pieces are in order. -/
structure Grid (L : List (ℝ × ℝ)) : Prop where
  ordered : ∀ e ∈ pieces L, e.1.1 < e.2.1
  first : L.head?.map Prod.fst = some 0
  last : L.getLast?.map Prod.fst = some 1

variable {L : List (ℝ × ℝ)}

theorem Grid.piece (h : Grid L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ e ∈ pieces L, e.1.1 ≤ t ∧ t ≤ e.2.1 ∧
      pl L t = e.1.2 + (e.2.2 - e.1.2) * ((t - e.1.1) / (e.2.1 - e.1.1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases L with _ | ⟨a, l⟩
  · simp at h2
  · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h2
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a l), Option.map_some,
      Option.some.injEq] at h3
    have hl : l ≠ [] := by
      rintro rfl
      simp only [List.getLast_singleton] at h3
      rw [h2] at h3; exact zero_ne_one h3
    exact pl_piece l a h1 hl t (by rw [h2]; exact ht.1) (by rw [h3]; exact ht.2)

theorem pl_head (a : ℝ × ℝ) (l : List (ℝ × ℝ)) (h : ∀ e ∈ pieces (a :: l), e.1.1 < e.2.1) :
    pl (a :: l) a.1 = a.2 := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · have := h (a, b) (by simp [pieces])
    simp [pl, this.le]

theorem pl_getLast : ∀ (l : List (ℝ × ℝ)) (a : ℝ × ℝ), (∀ e ∈ pieces (a :: l), e.1.1 < e.2.1) →
    a.1 ≤ ((a :: l).getLast (List.cons_ne_nil _ _)).1 ∧
    pl (a :: l) ((a :: l).getLast (List.cons_ne_nil _ _)).1
      = ((a :: l).getLast (List.cons_ne_nil _ _)).2
  | [], a, _ => ⟨le_rfl, rfl⟩
  | b :: l, a, h => by
    have hab : a.1 < b.1 := h (a, b) (by simp [pieces])
    obtain ⟨h1, h2⟩ := pl_getLast l b fun e he => h e (List.mem_cons_of_mem _ he)
    rw [List.getLast_cons (List.cons_ne_nil b l)]
    refine ⟨hab.le.trans h1, ?_⟩
    rw [pl]
    split_ifs with h3
    · have h4 := le_antisymm h3 h1
      rw [h4, pl_head b l fun e he => h e (List.mem_cons_of_mem _ he)] at h2
      rw [h4, ← h2, div_self (sub_pos.2 hab).ne']; ring
    · exact h2

theorem Grid.at_zero (h : Grid L) {y : ℝ} (hy : L.head?.map Prod.snd = some y) :
    pl L 0 = y := by
  obtain ⟨h1, h2, _⟩ := h
  rcases L with _ | ⟨a, l⟩
  · simp at h2
  · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h2 hy
    rw [← h2, pl_head a l h1, hy]

theorem Grid.at_one (h : Grid L) {y : ℝ} (hy : L.getLast?.map Prod.snd = some y) :
    pl L 1 = y := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases L with _ | ⟨a, l⟩
  · simp at h2
  · rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a l), Option.map_some,
      Option.some.injEq] at h3 hy
    rw [← h3, (pl_getLast l a h1).2, hy]

/-- The value on a piece as a mixture of the values at its ends. -/
theorem piece_mix {a b : ℝ × ℝ} {X : ℝ} (hab : a.1 < b.1) (h1 : a.1 ≤ X) (h2 : X ≤ b.1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ X = p * a.1 + q * b.1 ∧
      a.2 + (b.2 - a.2) * ((X - a.1) / (b.1 - a.1)) = p * a.2 + q * b.2 := by
  have hd := sub_pos.2 hab
  refine ⟨(b.1 - X) / (b.1 - a.1), (X - a.1) / (b.1 - a.1), div_nonneg (sub_nonneg.2 h2) hd.le,
    div_nonneg (sub_nonneg.2 h1) hd.le, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- If a line lies below the function at every node, it lies below everywhere. -/
theorem Grid.line_le (h : Grid L) {c d : ℝ} (hle : ∀ e ∈ L, c + d * e.1 ≤ e.2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : c + d * t ≤ pl L t := by
  obtain ⟨e, he, h1, h2, h3⟩ := h.piece ht
  obtain ⟨p, q, hp, hq, hpq, e1, e2⟩ := piece_mix (h.ordered e he) h1 h2
  have m1 := mul_le_mul_of_nonneg_left (hle _ (mem_of_pieces he).1) hp
  have m2 := mul_le_mul_of_nonneg_left (hle _ (mem_of_pieces he).2) hq
  rw [h3, e2, e1]
  linear_combination m1 + m2 + (-c) * hpq

/-- A line above the function at both ends of every piece lies above it. -/
theorem Grid.le_line (h : Grid L) {c d : ℝ} (hle : ∀ e ∈ L, e.2 ≤ c + d * e.1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : pl L t ≤ c + d * t := by
  obtain ⟨e, he, h1, h2, h3⟩ := h.piece ht
  obtain ⟨p, q, hp, hq, hpq, e1, e2⟩ := piece_mix (h.ordered e he) h1 h2
  have m1 := mul_le_mul_of_nonneg_left (hle _ (mem_of_pieces he).1) hp
  have m2 := mul_le_mul_of_nonneg_left (hle _ (mem_of_pieces he).2) hq
  rw [h3, e2, e1]
  linear_combination m1 + m2 + c * hpq

/-- The line through a piece lies below all nodes. (Checking this for every piece proves that the
function is convex.) -/
def Below (e : (ℝ × ℝ) × (ℝ × ℝ)) (L : List (ℝ × ℝ)) : Prop :=
  ∀ a ∈ L, (e.2.2 - e.1.2) * (a.1 - e.1.1) ≤ (a.2 - e.1.2) * (e.2.1 - e.1.1)

/-- Lines of support, with a uniform bound on the slopes. -/
theorem Grid.support (h : Grid L) (hb : ∀ e ∈ pieces L, Below e L) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s : ℝ, |s| ≤ S ∧
      ∀ X ∈ Set.Icc (0 : ℝ) 1, pl L t + s * (X - t) ≤ pl L X := by
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ e ∈ pieces L, |(e.2.2 - e.1.2) / (e.2.1 - e.1.1)| ≤ S := by
    generalize pieces L = P
    induction P with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons e P ih =>
      obtain ⟨S, h0, h1⟩ := ih
      refine ⟨max S |(e.2.2 - e.1.2) / (e.2.1 - e.1.1)|, h0.trans (le_max_left _ _), ?_⟩
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | h2
      · exact le_max_right _ _
      · exact (h1 e' h2).trans (le_max_left _ _)
  refine ⟨S, hS0, fun t ht => ?_⟩
  obtain ⟨e, he, h1, h2, h3⟩ := h.piece ht
  have hd := sub_pos.2 (h.ordered e he)
  refine ⟨_, hS e he, fun X hX => ?_⟩
  have := h.line_le (c := e.1.2 - (e.2.2 - e.1.2) / (e.2.1 - e.1.1) * e.1.1)
    (d := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)) (fun a ha => ?_) hX
  · refine le_trans (le_of_eq ?_) this
    rw [h3]; ring
  · have h4 : (e.2.2 - e.1.2) * (a.1 - e.1.1) / (e.2.1 - e.1.1) ≤ a.2 - e.1.2 :=
      (div_le_iff₀ hd).2 (hb e he a ha)
    have h5 : (e.2.2 - e.1.2) / (e.2.1 - e.1.1) * (a.1 - e.1.1)
        = (e.2.2 - e.1.2) * (a.1 - e.1.1) / (e.2.1 - e.1.1) := by ring
    linarith

/-- A function with a line of support at every point of an interval is convex there. -/
theorem convexOn_of_support {f : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ Set.Icc a b, ∃ s : ℝ,
    ∀ X ∈ Set.Icc a b, f t + s * (X - t) ≤ f X) : ConvexOn ℝ (Set.Icc a b) f := by
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  obtain ⟨s, hs⟩ := h _ ((convex_Icc a b) hx hy hp hq hpq)
  have h1 := mul_le_mul_of_nonneg_left (hs x hx) hp
  have h2 := mul_le_mul_of_nonneg_left (hs y hy) hq
  simp only [smul_eq_mul] at *
  linear_combination h1 + h2 + (s * (p * x + q * y) - f (p * x + q * y)) * hpq

/-- Lipschitz bounds on neighbouring unit intervals combine. -/
theorem LipOn.of_units {m : ℕ} {f : ℝ → ℝ} {S : ℝ}
    (h : ∀ k : ℕ, k < m → ∀ x ∈ Set.Icc (k : ℝ) (k + 1), ∀ y ∈ Set.Icc (k : ℝ) (k + 1),
      |f x - f y| ≤ S * |x - y|) : LipOn m S f := by
  have main : ∀ n : ℕ, n ≤ m → ∀ x ∈ Set.Icc (0 : ℝ) n, ∀ y ∈ Set.Icc (0 : ℝ) n, x ≤ y →
      |f x - f y| ≤ S * |x - y| := by
    intro n
    induction n with
    | zero =>
      intro _ x hx y hy _
      simp only [Nat.cast_zero, Set.Icc_self, Set.mem_singleton_iff] at hx hy
      subst hx; subst hy; simp
    | succ n ih =>
      intro hn x hx y hy hxy
      push_cast at hx hy
      rcases le_total y n with h1 | h1
      · exact ih (by omega) x ⟨hx.1, hxy.trans h1⟩ y ⟨hy.1, h1⟩ hxy
      · rcases le_total x n with h2 | h2
        · have a1 := ih (by omega) x ⟨hx.1, h2⟩ n ⟨Nat.cast_nonneg n, le_rfl⟩ h2
          have a2 := h n (by omega) n ⟨le_rfl, by linarith⟩ y ⟨h1, hy.2⟩
          rw [abs_of_nonpos (by linarith : x - (n : ℝ) ≤ 0)] at a1
          rw [abs_of_nonpos (by linarith : (n : ℝ) - y ≤ 0)] at a2
          rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
          have := abs_add_le (f x - f n) (f n - f y)
          rw [sub_add_sub_cancel] at this
          linarith
        · exact h n (by omega) x ⟨h2, hx.2⟩ y ⟨h1, hy.2⟩
  intro x hx y hy
  rcases le_total x y with h1 | h1
  · exact main m le_rfl x hx y hy h1
  · rw [abs_sub_comm, abs_sub_comm x y]; exact main m le_rfl y hy x hx h1

end Insider
