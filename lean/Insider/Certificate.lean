/-
Rate certificates (Section 8 of the paper): a finite check in exact fractions that proves a
two-sided bound on `W - V_n`.
-/
import Insider.PiecewiseLinear

namespace Insider

/-- An insider plan with rational entries, as in `LPlan`. -/
structure PlanQ where
  A : ℚ
  B : ℚ
  C : ℚ
  u : ℚ
  s : ℚ
  v : ℚ

/-- Multipliers for one piece: the line `λ(t) = l₀ + l₁ t` and the weights `a, b`. -/
structure LineQ where
  l₀ : ℚ
  l₁ : ℚ
  a : ℚ
  b : ℚ

/-- The part of a certificate that belongs to one unit interval `[k, k+1]`, in the coordinate
`t = x - k`: the nodes `(t, ψ(k+t))`, a plan for every node, and multipliers for every piece. -/
structure UnitQ where
  nodes : List (ℚ × ℚ)
  plans : List PlanQ
  lines : List LineQ

/-- A certificate for `lo ≤ r_m ≤ hi`. -/
structure RateCert where
  m : ℕ
  lo : ℚ
  hi : ℚ
  units : List UnitQ

/-- Two lists of the same length, compared entry by entry. -/
def all2 {α β : Type*} (R : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => R a b && all2 R as bs
  | _, _ => false

theorem exists_of_all2 {α β : Type*} {R : α → β → Bool} : ∀ {as : List α} {bs : List β},
    all2 R as bs = true → ∀ a ∈ as, ∃ b, R a b = true
  | [], _, _, a, ha => by simp at ha
  | a :: as, [], h, _, _ => by simp [all2] at h
  | a :: as, b :: bs, h, x, hx => by
    simp only [all2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, h.1⟩
    · exact exists_of_all2 h.2 x hx

/-- Is the plan `Q` lossless at `x = k + n.1`, with cost at most `hi * ψ(x)`? The lists are the
nodes of `I_{k-1}`, `I_k` and `I_{k+1}`. -/
def planOK (m k : ℕ) (hi : ℚ) (prev cur next : List (ℚ × ℚ)) (n : ℚ × ℚ) (Q : PlanQ) : Bool :=
  decide (0 ≤ Q.A) && decide (0 ≤ Q.B) && decide (0 ≤ Q.C) &&
  decide (0 ≤ Q.u) && decide (Q.u ≤ 1) && decide (0 ≤ Q.s) && decide (Q.s ≤ 1) &&
  decide (0 ≤ Q.v) && decide (Q.v ≤ 1) &&
  decide (Q.A + Q.B + Q.C = 1) && decide (-Q.A * Q.u + Q.B * Q.s + Q.C * (1 + Q.v) = n.1) &&
  decide (Q.C * (1 + Q.v) ≤ n.1) && decide (Q.A * Q.u ≤ 1 - n.1) &&
  (decide (k ≠ 0) || decide (Q.A = 0)) && (decide (k + 1 ≠ m) || decide (Q.C = 0)) &&
  decide (Q.A * pl prev (1 - Q.u) + Q.B * pl cur Q.s + Q.C * pl next Q.v ≤ hi * n.2)

/-- Is `c₀ + c₁ t ≤ y`? The test multiplies out the denominators, so that it uses whole numbers only
and the kernel can do it quickly. `linLE_sound` proves that it is right. -/
def linLE (c₀ c₁ t y : ℚ) : Bool :=
  decide ((c₀.num * (c₁.den * t.den : ℕ) + c₁.num * t.num * c₀.den) * y.den
    ≤ y.num * (c₀.den * (c₁.den * t.den) : ℕ))

theorem linLE_sound {c₀ c₁ t y : ℚ} (h : linLE c₀ c₁ t y = true) : c₀ + c₁ * t ≤ y := by
  have h1 := of_decide_eq_true h
  have p0 : (0 : ℚ) < c₀.den := by exact_mod_cast c₀.den_pos
  have p1 : (0 : ℚ) < c₁.den := by exact_mod_cast c₁.den_pos
  have p2 : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have p3 : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
  have h2 : ((c₀.num : ℚ) * (c₁.den * t.den) + c₁.num * t.num * c₀.den) * y.den
      ≤ y.num * (c₀.den * (c₁.den * t.den)) := by exact_mod_cast h1
  have e0 : (c₀.num : ℚ) = c₀ * c₀.den := (Rat.mul_den_eq_num c₀).symm
  have e1 : (c₁.num : ℚ) = c₁ * c₁.den := (Rat.mul_den_eq_num c₁).symm
  have e2 : (t.num : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
  have e3 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  rw [e0, e1, e2, e3] at h2
  have h3 : (c₀ + c₁ * t) * ((c₀.den * (c₁.den * t.den)) * y.den : ℚ)
      ≤ y * ((c₀.den * (c₁.den * t.den)) * y.den : ℚ) := by linarith
  exact le_of_mul_le_mul_right h3 (mul_pos (mul_pos p0 (mul_pos p1 p2)) p3)

/-- Is the line `c₀ + c₁ t` below all the nodes? -/
def lineBelow (c₀ c₁ : ℚ) (L : List (ℚ × ℚ)) : Bool := L.all fun n => linLE c₀ c₁ n.1 n.2

theorem lineBelow_sound {c₀ c₁ : ℚ} {L : List (ℚ × ℚ)} (h : lineBelow c₀ c₁ L = true) :
    ∀ n ∈ L, c₀ + c₁ * n.1 ≤ n.2 := fun n hn => linLE_sound (List.all_eq_true.1 h n hn)

/-- Do the multipliers `l` satisfy (D-), (D0), (D+) at all nodes, and is `λ ≥ lo * ψ` at both
ends of the piece `e`? -/
def lineOK (m k : ℕ) (lo : ℚ) (prev cur next : List (ℚ × ℚ)) (e : (ℚ × ℚ) × (ℚ × ℚ))
    (l : LineQ) : Bool :=
  decide (0 ≤ l.a) && decide (0 ≤ l.b) &&
  (decide (k ≠ 0) || decide (l.a = 0)) && (decide (k + 1 ≠ m) || decide (l.b = 0)) &&
  (decide (k = 0) ||
    lineBelow (l.l₀ - l.l₁ + l.b - l.a) (l.l₁ + l.a) prev) &&
  lineBelow (l.l₀ + l.b) (l.l₁ + l.a - l.b) cur &&
  (decide (k + 1 = m) || lineBelow (l.l₀ + l.l₁) (l.l₁ - l.b) next) &&
  decide (lo * e.1.2 ≤ l.l₀ + l.l₁ * e.1.1) && decide (lo * e.2.2 ≤ l.l₀ + l.l₁ * e.2.1)

/-- The checks for one unit interval. -/
def unitOK (m k : ℕ) (lo hi : ℚ) (prev cur next : List (ℚ × ℚ)) (U : UnitQ) : Bool :=
  -- the nodes run from `0` to `1`, in order
  (pieces cur).all (fun e => decide (e.1.1 < e.2.1)) &&
  decide (cur.head?.map Prod.fst = some 0) && decide (cur.getLast?.map Prod.fst = some 1) &&
  -- convexity: the line through every piece is below every node
  (pieces cur).all (fun e => lineBelow (e.1.2 - (e.2.2 - e.1.2) / (e.2.1 - e.1.1) * e.1.1)
    ((e.2.2 - e.1.2) / (e.2.1 - e.1.1)) cur) &&
  -- `ψ > 0`, except at `x = 0` and `x = m`
  cur.all (fun n => decide (0 < n.2) ||
    (decide (n.2 = 0) && ((decide (k = 0) && decide (n.1 = 0)) ||
      (decide (k + 1 = m) && decide (n.1 = 1))))) &&
  -- values at whole numbers
  (decide (k ≠ 0) || decide (cur.head?.map Prod.snd = some 0)) &&
  (if k + 1 = m then decide (cur.getLast?.map Prod.snd = some 0)
    else decide (cur.getLast?.map Prod.snd = next.head?.map Prod.snd)) &&
  all2 (planOK m k hi prev cur next) cur U.plans &&
  all2 (lineOK m k lo prev cur next) (pieces cur) U.lines

/-- The nodes in `I_k`. -/
def RateCert.nodes (c : RateCert) (k : ℕ) : List (ℚ × ℚ) :=
  match c.units[k]? with
  | some U => U.nodes
  | none => []

/-- The checks for the unit interval `I_k` of a certificate. -/
def RateCert.checkUnit (c : RateCert) (k : ℕ) : Bool :=
  match c.units[k]? with
  | some U => unitOK c.m k c.lo c.hi (c.nodes (k - 1)) U.nodes (c.nodes (k + 1)) U
  | none => false

/-- The checks on the numbers `m`, `lo` and `hi`. -/
def RateCert.checkHead (c : RateCert) : Bool :=
  decide (3 ≤ c.m) && decide (0 < c.lo) && decide (c.lo ≤ 1) && decide (0 ≤ c.hi)

/-- **The checker.** Everything here is arithmetic with fractions. -/
def RateCert.check (c : RateCert) : Bool :=
  c.checkHead && (List.range c.m).all c.checkUnit

/-- The checks can be done one unit interval at a time. -/
theorem RateCert.check_of {c : RateCert} (h : c.checkHead = true)
    (hU : ∀ k < c.m, c.checkUnit k = true) : c.check = true := by
  rw [check, Bool.and_eq_true, List.all_eq_true]
  exact ⟨h, fun k hk => hU k (List.mem_range.1 hk)⟩

/-- The trial function `ψ` of a certificate: linear between its nodes. -/
noncomputable def RateCert.psi (c : RateCert) (x : ℝ) : ℝ :=
  pl (realL (c.nodes (min ⌊x⌋₊ (c.m - 1)))) (x - (min ⌊x⌋₊ (c.m - 1) : ℕ))

/-! ### Reading the checks as statements about real numbers -/

theorem pieces_realL : ∀ L : List (ℚ × ℚ), pieces (realL L)
    = (pieces L).map fun e => (((e.1.1 : ℝ), (e.1.2 : ℝ)), ((e.2.1 : ℝ), (e.2.2 : ℝ)))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := pieces_realL (b :: l)
    simp only [realL, List.map_cons, pieces] at ih ⊢
    rw [ih]

/-- Everything `unitOK` says about the function on one unit interval. -/
structure UnitFacts (m k : ℕ) (lo hi : ℚ) (prev cur next : List (ℚ × ℚ)) : Prop where
  grid : Grid (realL cur)
  below : ∀ e ∈ pieces (realL cur), Below e (realL cur)
  sign : ∀ n ∈ cur, 0 < n.2 ∨ (n.2 = 0 ∧ ((k = 0 ∧ n.1 = 0) ∨ (k + 1 = m ∧ n.1 = 1)))
  start : k = 0 → cur.head?.map Prod.snd = some 0
  stop : k + 1 = m → cur.getLast?.map Prod.snd = some 0
  glue : k + 1 ≠ m → cur.getLast?.map Prod.snd = next.head?.map Prod.snd
  plan : ∀ n ∈ cur, ∃ Q, planOK m k hi prev cur next n Q = true
  line : ∀ e ∈ pieces cur, ∃ l, lineOK m k lo prev cur next e l = true

theorem unitFacts {m k : ℕ} {lo hi : ℚ} {prev cur next : List (ℚ × ℚ)} {U : UnitQ}
    (h : unitOK m k lo hi prev cur next U = true) : UnitFacts m k lo hi prev cur next := by
  simp only [unitOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, h5, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_,
    exists_of_all2 h8, exists_of_all2 h9⟩
  · intro e he
    rw [pieces_realL] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have := h1 e' he'
    simp only
    exact_mod_cast this
  · rw [realL, List.head?_map]
    rcases hc : cur.head? with _ | a
    · simp [hc] at h2
    · simp only [hc, Option.map_some, Option.some.injEq] at h2 ⊢
      exact_mod_cast h2
  · rw [realL, List.getLast?_map]
    rcases hc : cur.getLast? with _ | a
    · simp [hc] at h3
    · simp only [hc, Option.map_some, Option.some.injEq] at h3 ⊢
      exact_mod_cast h3
  · intro e he a ha
    rw [pieces_realL] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    have h6 := lineBelow_sound (h4 e' he') a' ha'
    have h7 : 0 < e'.2.1 - e'.1.1 := sub_pos.2 (h1 e' he')
    have : (e'.2.2 - e'.1.2) * (a'.1 - e'.1.1) ≤ (a'.2 - e'.1.2) * (e'.2.1 - e'.1.1) := by
      rw [← div_le_iff₀ h7]
      have : (e'.2.2 - e'.1.2) * (a'.1 - e'.1.1) / (e'.2.1 - e'.1.1)
          = (e'.2.2 - e'.1.2) / (e'.2.1 - e'.1.1) * a'.1
            - (e'.2.2 - e'.1.2) / (e'.2.1 - e'.1.1) * e'.1.1 := by ring
      linarith
    simp only
    exact_mod_cast this
  · rcases h6 with h6 | h6
    · exact absurd h0 h6
    · exact h6
  · simpa [h0] using h7
  · simpa [h0] using h7

theorem RateCert.facts {c : RateCert} (h : c.check = true) :
    3 ≤ c.m ∧ 0 < c.lo ∧ c.lo ≤ 1 ∧ 0 ≤ c.hi ∧ ∀ k < c.m,
      UnitFacts c.m k c.lo c.hi (c.nodes (k - 1)) (c.nodes k) (c.nodes (k + 1)) := by
  simp only [check, checkHead, checkUnit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun k hk => ?_⟩
  have := h5 k hk
  rcases hu : c.units[k]? with _ | U
  · simp [hu] at this
  · simp only [hu] at this
    have hn : c.nodes k = U.nodes := by simp [nodes, hu]
    rw [hn]
    exact unitFacts this

theorem head_realL {L : List (ℚ × ℚ)} {y : ℚ} (h : L.head?.map Prod.snd = some y) :
    (realL L).head?.map Prod.snd = some (y : ℝ) := by
  rw [realL, List.head?_map]
  rcases hc : L.head? with _ | a
  · simp [hc] at h
  · simp only [hc, Option.map_some, Option.some.injEq] at h ⊢
    exact_mod_cast h

theorem last_realL {L : List (ℚ × ℚ)} {y : ℚ} (h : L.getLast?.map Prod.snd = some y) :
    (realL L).getLast?.map Prod.snd = some (y : ℝ) := by
  rw [realL, List.getLast?_map]
  rcases hc : L.getLast? with _ | a
  · simp [hc] at h
  · simp only [hc, Option.map_some, Option.some.injEq] at h ⊢
    exact_mod_cast h

theorem mem_realL {L : List (ℚ × ℚ)} {a : ℝ × ℝ} (h : a ∈ realL L) :
    ∃ n ∈ L, a = ((n.1 : ℝ), (n.2 : ℝ)) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
  exact ⟨n, hn, rfl⟩

variable {c : RateCert}

/-- On `I_k` the trial function is the interpolation of the nodes of `I_k`. -/
theorem RateCert.psi_eq (h : c.check = true) {k : ℕ} (hk : k < c.m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : c.psi (k + t) = pl (realL (c.nodes k)) t := by
  obtain ⟨-, -, -, -, hU⟩ := RateCert.facts h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases ht.2.lt_or_eq with h1 | h1
  · have hf : ⌊(k : ℝ) + t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [ht.1])]; constructor <;> linarith [ht.1]
    have hmin : min k (c.m - 1) = k := by omega
    rw [psi, hf, hmin, add_sub_cancel_left]
  · subst h1
    have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [psi, hf]
    by_cases hkm : k + 1 = c.m
    · have hmin : min (k + 1) (c.m - 1) = k := by omega
      rw [hmin, add_sub_cancel_left]
    · have hmin : min (k + 1) (c.m - 1) = k + 1 := by omega
      rw [hmin]; push_cast; rw [sub_self]
      have hg := (hU k hk).glue hkm
      have g1 := (hU k hk).grid
      have g2 := (hU (k + 1) (by omega)).grid
      rcases hy : (c.nodes (k + 1)).head?.map Prod.snd with _ | y
      · exfalso
        have := g2.first
        rw [realL, List.head?_map] at this
        rcases hc : (c.nodes (k + 1)).head? with _ | a
        · simp [hc] at this
        · simp [hc] at hy
      · rw [g2.at_zero (head_realL hy), g1.at_one (last_realL (hg.trans hy))]

/-- **Soundness of the checker.** If the check succeeds, the trial function `ψ` is a Lipschitz
member of `𝒦`, positive inside, with `lo ψ ≤ L ψ ≤ hi ψ`, and `W ≤ C ψ` for some `C`. -/
theorem RateCert.sound (h : c.check = true) :
    InK c.m c.psi ∧ (∃ Λ : ℝ, 0 ≤ Λ ∧ LipOn c.m Λ c.psi) ∧
    (∀ x : ℝ, 0 < x → x < c.m → 0 < c.psi x) ∧
    (∀ k < c.m, ∀ z ∈ Set.Icc (0 : ℝ) 1, (c.lo : ℝ) * c.psi (k + z) ≤ LAt c.m k c.psi z) ∧
    (∀ k < c.m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt c.m k c.psi z ≤ (c.hi : ℝ) * c.psi (k + z)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) c.m, W c.m x ≤ C * c.psi x) := by
  obtain ⟨hm, hlo, hlo1, hhi, hU⟩ := RateCert.facts h
  have hm0 : 0 < c.m := by omega
  have split : ∀ x ∈ Set.Icc (0 : ℝ) c.m, ∃ k < c.m, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = k + t := by
    intro x hx
    obtain ⟨k, hk, h1, h2⟩ := exists_unit hm0 hx
    exact ⟨k, hk, x - k, ⟨by linarith, by linarith⟩, by ring⟩
  -- values at the nodes are non-negative
  have vnn : ∀ k < c.m, ∀ n ∈ c.nodes k, 0 ≤ n.2 := fun k hk n hn => by
    rcases (hU k hk).sign n hn with h1 | h1
    · exact h1.le
    · exact h1.1.ge
  have pnn : ∀ k < c.m, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pl (realL (c.nodes k)) t := by
    intro k hk t ht
    have := (hU k hk).grid.line_le (c := 0) (d := 0) (fun e he => by
      obtain ⟨n, hn, rfl⟩ := mem_realL he
      have := vnn k hk n hn
      simp only [zero_mul, add_zero]; exact_mod_cast this) ht
    linarith
  -- a uniform bound for the slopes
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ k < c.m, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s : ℝ, |s| ≤ S ∧
      ∀ X ∈ Set.Icc (0 : ℝ) 1,
        pl (realL (c.nodes k)) t + s * (X - t) ≤ pl (realL (c.nodes k)) X := by
    have : ∀ n ≤ c.m, ∃ S : ℝ, 0 ≤ S ∧ ∀ k < n, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s : ℝ, |s| ≤ S ∧
        ∀ X ∈ Set.Icc (0 : ℝ) 1,
          pl (realL (c.nodes k)) t + s * (X - t) ≤ pl (realL (c.nodes k)) X := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨0, le_rfl, fun k hk => by omega⟩
      | succ n ih =>
        intro hn
        obtain ⟨S, h0, h1⟩ := ih (by omega)
        obtain ⟨S', h0', h1'⟩ := (hU n (by omega)).grid.support (hU n (by omega)).below
        refine ⟨max S S', h0.trans (le_max_left _ _), fun k hk t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | h2
        · obtain ⟨s, a1, a2⟩ := h1 k h2 t ht
          exact ⟨s, a1.trans (le_max_left _ _), a2⟩
        · subst h2
          obtain ⟨s, a1, a2⟩ := h1' t ht
          exact ⟨s, a1.trans (le_max_right _ _), a2⟩
    exact this c.m le_rfl
  have local_t : ∀ {k : ℕ} {x : ℝ}, x ∈ Set.Icc (k : ℝ) (k + 1) →
      x - k ∈ Set.Icc (0 : ℝ) 1 := fun hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have psi' : ∀ k < c.m, ∀ x ∈ Set.Icc (k : ℝ) (k + 1),
      c.psi x = pl (realL (c.nodes k)) (x - k) := by
    intro k hk x hx
    rw [← RateCert.psi_eq h hk (local_t hx), add_sub_cancel]
  have hLip : LipOn c.m S c.psi := by
    refine LipOn.of_units fun k hk x hx y hy => ?_
    rw [psi' k hk x hx, psi' k hk y hy]
    obtain ⟨s, a1, a2⟩ := hS k hk _ (local_t hx)
    obtain ⟨s', b1, b2⟩ := hS k hk _ (local_t hy)
    have e1 := a2 _ (local_t hy)
    have e2 := b2 _ (local_t hx)
    rw [show y - (k : ℝ) - (x - k) = -(x - y) by ring] at e1
    rw [show x - (k : ℝ) - (y - k) = x - y by ring] at e2
    have f1 : s * (x - y) ≤ S * |x - y| := by
      calc s * (x - y) ≤ |s * (x - y)| := le_abs_self _
        _ = |s| * |x - y| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
    have f2 : -(S * |x - y|) ≤ s' * (x - y) := by
      have : |s' * (x - y)| ≤ S * |x - y| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
      linarith [neg_abs_le (s' * (x - y))]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hK : InK c.m c.psi := by
    refine ⟨hLip.continuousOn, fun x hx => ?_, ?_, ?_, fun k hk => ?_⟩
    · obtain ⟨k, hk, t, ht, rfl⟩ := split x hx
      rw [RateCert.psi_eq h hk ht]; exact pnn k hk t ht
    · have := RateCert.psi_eq h hm0 (t := 0) (by simp)
      rw [Nat.cast_zero, add_zero] at this
      rw [this, (hU 0 hm0).grid.at_zero (head_realL ((hU 0 hm0).start rfl)), Rat.cast_zero]
    · have hk : c.m - 1 < c.m := by omega
      have := RateCert.psi_eq h hk (t := 1) (by simp)
      rw [Nat.cast_sub (by omega : 1 ≤ c.m), Nat.cast_one, sub_add_cancel] at this
      rw [this, (hU _ hk).grid.at_one (last_realL ((hU _ hk).stop (by omega))), Rat.cast_zero]
    · refine convexOn_of_support fun x hx => ?_
      obtain ⟨s, -, a2⟩ := hS k hk _ (local_t hx)
      refine ⟨s, fun X hX => ?_⟩
      rw [psi' k hk x hx, psi' k hk X hX]
      have := a2 _ (local_t hX)
      rwa [show X - (k : ℝ) - (x - k) = X - x by ring] at this
  refine ⟨hK, ⟨S, hS0, hLip⟩, ?_, ?_, ?_, ?_⟩
  · -- positivity
    intro x hx0 hxm
    obtain ⟨k, hk, t, ht, rfl⟩ := split x ⟨hx0.le, hxm.le⟩
    rw [RateCert.psi_eq h hk ht]
    obtain ⟨e, he, h1, h2, h3⟩ := (hU k hk).grid.piece ht
    have hord := (hU k hk).grid.ordered e he
    obtain ⟨p, q, hp, hq, hpq, e1, e2⟩ := piece_mix hord h1 h2
    obtain ⟨m1, m2⟩ := mem_of_pieces he
    obtain ⟨n1, hn1, r1⟩ := mem_realL m1
    obtain ⟨n2, hn2, r2⟩ := mem_realL m2
    have s1 := (hU k hk).sign n1 hn1
    have s2 := (hU k hk).sign n2 hn2
    have v1 : (0 : ℝ) ≤ n1.2 := by exact_mod_cast vnn k hk n1 hn1
    have v2 : (0 : ℝ) ≤ n2.2 := by exact_mod_cast vnn k hk n2 hn2
    rw [h3, e2]
    rw [r1, r2] at e1 hord ⊢
    simp only at e1 hord ⊢
    -- a node with value `0` is `x = 0` or `x = m`, so it does not carry all the weight
    have key : ∀ n ∈ c.nodes k, (n.2 : ℝ) = 0 → (n.1 : ℝ) ≠ t := by
      intro n hn h0 ht'
      rcases (hU k hk).sign n hn with h4 | ⟨-, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩
      · have : (0 : ℝ) < n.2 := by exact_mod_cast h4
        linarith
      · rw [h5] at ht'; subst h4; simp at ht'; simp [← ht'] at hx0
      · rw [h5] at ht'
        have : ((k : ℝ) + 1) = c.m := by exact_mod_cast h4
        simp at ht'; rw [← ht'] at hxm; linarith
    have other : ¬ ((n1.2 : ℝ) = 0 ∧ (n2.2 : ℝ) = 0) := by
      rintro ⟨z1, z2⟩
      rcases s1 with h4 | ⟨-, h4⟩
      · have : (0 : ℝ) < n1.2 := by exact_mod_cast h4
        linarith
      rcases s2 with h5 | ⟨-, h5⟩
      · have : (0 : ℝ) < n2.2 := by exact_mod_cast h5
        linarith
      have hord' : n1.1 < n2.1 := by exact_mod_cast hord
      rcases h4 with ⟨h4, h6⟩ | ⟨h4, h6⟩ <;> rcases h5 with ⟨h5, h7⟩ | ⟨h5, h7⟩
      · rw [h6, h7] at hord'; exact lt_irrefl _ hord'
      · omega
      · omega
      · rw [h6, h7] at hord'; exact lt_irrefl _ hord'
    have hsum : 0 ≤ p * (n1.2 : ℝ) + q * n2.2 := add_nonneg (mul_nonneg hp v1) (mul_nonneg hq v2)
    refine lt_of_le_of_ne hsum fun h0 => ?_
    have z1 : p * (n1.2 : ℝ) = 0 := by linarith [mul_nonneg hp v1, mul_nonneg hq v2]
    have z2 : q * (n2.2 : ℝ) = 0 := by linarith [mul_nonneg hp v1, mul_nonneg hq v2]
    rcases mul_eq_zero.1 z1 with h4 | h4
    · rcases mul_eq_zero.1 z2 with h5 | h5
      · linarith
      · refine key n2 hn2 h5 ?_
        rw [e1, h4, show q = 1 by linarith]; ring
    · rcases mul_eq_zero.1 z2 with h5 | h5
      · refine key n1 hn1 h4 ?_
        rw [e1, h5, show p = 1 by linarith]; ring
      · exact other ⟨h4, h5⟩
  · -- lower end, by weak duality
    intro k hk z hz
    rw [RateCert.psi_eq h hk hz]
    obtain ⟨e, he, h1, h2, h3⟩ := (hU k hk).grid.piece hz
    have hord := (hU k hk).grid.ordered e he
    obtain ⟨p, q, hp, hq, hpq, e1, e2⟩ := piece_mix hord h1 h2
    rw [pieces_realL] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨l, hl⟩ := (hU k hk).line e' he'
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      at hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := hl
    have hD : Mult c.m k c.psi l.l₀ l.l₁ l.a l.b := by
      refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, fun h0 => ?_, fun h0 => ?_,
        fun h0 t ht => ?_, fun t ht => ?_, fun h0 t ht => ?_⟩
      · rcases a3 with a3 | a3
        · exact absurd h0 a3
        · exact_mod_cast a3
      · rcases a4 with a4 | a4
        · exact absurd h0 a4
        · exact_mod_cast a4
      · have hk' : k - 1 < c.m := by omega
        have ht' : t + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := RateCert.psi_eq h hk' ht'
        rw [Nat.cast_sub h0, Nat.cast_one, show (k : ℝ) - 1 + (t + 1) = k + t by ring] at this
        rw [this]
        rcases a5 with a5 | a5
        · omega
        · have := (hU _ hk').grid.line_le (c := l.l₀ - l.l₁ + l.b - l.a) (d := l.l₁ + l.a)
            (fun x hx => by
              obtain ⟨n, hn, rfl⟩ := mem_realL hx
              have h5 : (((l.l₀ - l.l₁ + l.b - l.a) + (l.l₁ + l.a) * n.1 : ℚ) : ℝ) ≤ n.2 := by
                exact_mod_cast lineBelow_sound a5 n hn
              push_cast at h5
              simp only; linarith) ht'
          linarith
      · rw [RateCert.psi_eq h hk ht]
        have := (hU k hk).grid.line_le (c := l.l₀ + l.b) (d := l.l₁ + l.a - l.b)
          (fun x hx => by
            obtain ⟨n, hn, rfl⟩ := mem_realL hx
            have h5 : (((l.l₀ + l.b) + (l.l₁ + l.a - l.b) * n.1 : ℚ) : ℝ) ≤ n.2 := by
              exact_mod_cast lineBelow_sound a6 n hn
            push_cast at h5
            simp only; linarith) ht
        linarith
      · have ht' : t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := RateCert.psi_eq h h0 ht'
        rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + (t - 1) = k + t by ring] at this
        rw [this]
        rcases a7 with a7 | a7
        · omega
        · have := (hU _ h0).grid.line_le (c := l.l₀ + l.l₁) (d := l.l₁ - l.b)
            (fun x hx => by
              obtain ⟨n, hn, rfl⟩ := mem_realL hx
              have h5 : (((l.l₀ + l.l₁) + (l.l₁ - l.b) * n.1 : ℚ) : ℝ) ≤ n.2 := by
                exact_mod_cast lineBelow_sound a7 n hn
              push_cast at h5
              simp only; linarith) ht'
          linarith
    refine le_trans ?_ (hD.le_LAt hk hz)
    have b1 : ((c.lo * e'.1.2 : ℚ) : ℝ) ≤ (l.l₀ + l.l₁ * e'.1.1 : ℚ) := by exact_mod_cast a8
    have b2 : ((c.lo * e'.2.2 : ℚ) : ℝ) ≤ (l.l₀ + l.l₁ * e'.2.1 : ℚ) := by exact_mod_cast a9
    push_cast at b1 b2
    have b3 := mul_le_mul_of_nonneg_left b1 hp
    have b4 := mul_le_mul_of_nonneg_left b2 hq
    simp only at h3 e1 e2
    rw [h3, e2, e1]
    linear_combination b3 + b4 + (l.l₀ : ℝ) * hpq
  · -- upper end, by explicit plans
    intro k hk z hz
    rw [RateCert.psi_eq h hk hz]
    obtain ⟨e, he, h1, h2, h3⟩ := (hU k hk).grid.piece hz
    have hord := (hU k hk).grid.ordered e he
    have hd := sub_pos.2 hord
    -- the certified plan at a node
    have node : ∀ n ∈ c.nodes k, ∃ Q : LPlan c.m k (n.1 : ℝ),
        Q.cost c.psi ≤ (c.hi : ℝ) * (n.2 : ℝ) := by
      intro n hn
      obtain ⟨Q, hQ⟩ := (hU k hk).plan n hn
      simp only [planOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hQ
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, q11⟩, q12⟩, q13⟩, q14⟩,
        q15⟩, q16⟩ := hQ
      have u0 : (0 : ℝ) ≤ Q.u := by exact_mod_cast q4
      have u1 : (Q.u : ℝ) ≤ 1 := by exact_mod_cast q5
      have s0 : (0 : ℝ) ≤ Q.s := by exact_mod_cast q6
      have s1 : (Q.s : ℝ) ≤ 1 := by exact_mod_cast q7
      have v0 : (0 : ℝ) ≤ Q.v := by exact_mod_cast q8
      have v1 : (Q.v : ℝ) ≤ 1 := by exact_mod_cast q9
      have low : k = 0 → (Q.A : ℝ) = 0 := fun h0 => by
        rcases q14 with h4 | h4
        · exact absurd h0 h4
        · exact_mod_cast h4
      have high : k + 1 = c.m → (Q.C : ℝ) = 0 := fun h0 => by
        rcases q15 with h4 | h4
        · exact absurd h0 h4
        · exact_mod_cast h4
      refine ⟨{ A := Q.A, B := Q.B, C := Q.C, u := Q.u, s := Q.s, v := Q.v
                A_nonneg := by exact_mod_cast q1, B_nonneg := by exact_mod_cast q2
                C_nonneg := by exact_mod_cast q3, u_mem := ⟨u0, u1⟩, s_mem := ⟨s0, s1⟩
                v_mem := ⟨v0, v1⟩, sum := by exact_mod_cast q10, mean := by exact_mod_cast q11
                P1 := by exact_mod_cast q12, P2 := by exact_mod_cast q13
                low := low, high := high }, ?_⟩
      have c1 : (Q.A : ℝ) * c.psi (k - Q.u) = Q.A * (pl (c.nodes (k - 1)) (1 - Q.u) : ℚ) := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [low h0]; ring
        · have := RateCert.psi_eq h (by omega : k - 1 < c.m) (t := 1 - Q.u)
            ⟨by linarith, by linarith⟩
          rw [Nat.cast_sub h0, Nat.cast_one, show (k : ℝ) - 1 + (1 - Q.u) = k - Q.u by ring]
            at this
          rw [this, ← pl_cast]; push_cast; rfl
      have c2 : c.psi (k + Q.s) = (pl (c.nodes k) Q.s : ℚ) := by
        rw [RateCert.psi_eq h hk ⟨s0, s1⟩, ← pl_cast]
      have c3 : (Q.C : ℝ) * c.psi (k + 1 + Q.v) = Q.C * (pl (c.nodes (k + 1)) Q.v : ℚ) := by
        by_cases h0 : k + 1 = c.m
        · rw [high h0]; ring
        · have := RateCert.psi_eq h (by omega : k + 1 < c.m) (t := Q.v) ⟨v0, v1⟩
          rw [Nat.cast_add, Nat.cast_one] at this
          rw [this, ← pl_cast]
      unfold LPlan.cost
      simp only
      rw [c1, c2, c3]
      exact_mod_cast q16
    obtain ⟨m1, m2⟩ := mem_of_pieces he
    obtain ⟨n1, hn1, r1⟩ := mem_realL m1
    obtain ⟨n2, hn2, r2⟩ := mem_realL m2
    obtain ⟨Q1, hQ1⟩ := node n1 hn1
    obtain ⟨Q2, hQ2⟩ := node n2 hn2
    simp only [r1, r2] at h1 h2 h3 hord hd
    set g : ℝ := ((n2.2 : ℝ) - n1.2) / (n2.1 - n1.1) with hg
    have g1 : g * (n2.1 - n1.1) = n2.2 - n1.2 := by rw [hg]; field_simp
    have := LAt_le_line hK hk (c₀ := c.hi * (n1.2 - g * n1.1)) (c₁ := c.hi * g) Q1 Q2
      (hQ1.trans (le_of_eq (by ring)))
      (hQ2.trans (le_of_eq (by linear_combination (-(c.hi : ℝ)) * g1))) hord ⟨h1, h2⟩
    refine this.trans (le_of_eq ?_)
    rw [h3, hg]; ring
  · -- `W ≤ C ψ`
    have hWnode : ∀ k < c.m, ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∈ c.nodes k,
        wline c.m k (k + (n.1 : ℝ)) ≤ C * (n.2 : ℝ) := by
      intro k hk
      have hs := (hU k hk).sign
      generalize c.nodes k = L at hs
      induction L with
      | nil => exact ⟨0, le_rfl, by simp⟩
      | cons a L ih =>
        obtain ⟨C, hC, hC'⟩ := ih fun n hn => hs n (List.mem_cons_of_mem _ hn)
        rcases hs a List.mem_cons_self with h4 | ⟨h4, h5⟩
        · have h4' : (0 : ℝ) < a.2 := by exact_mod_cast h4
          refine ⟨C + |wline c.m k (k + (a.1 : ℝ))| / a.2,
            add_nonneg hC (div_nonneg (abs_nonneg _) h4'.le), fun n hn => ?_⟩
          rcases List.mem_cons.1 hn with rfl | hn
          · rw [add_mul, div_mul_cancel₀ _ h4'.ne']
            linarith [mul_nonneg hC h4'.le, le_abs_self (wline c.m k (k + (n.1 : ℝ)))]
          · have hn0 : (0 : ℝ) ≤ n.2 := by
              rcases hs n (List.mem_cons_of_mem _ hn) with h6 | h6
              · exact_mod_cast h6.le
              · rw [h6.1]; simp
            rw [add_mul]
            linarith [hC' n hn, mul_nonneg (div_nonneg (abs_nonneg
              (wline c.m k (k + (a.1 : ℝ)))) h4'.le) hn0]
        · refine ⟨C, hC, fun n hn => ?_⟩
          rcases List.mem_cons.1 hn with rfl | hn
          · rw [h4]
            rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
            · subst h5; rw [h6]; unfold wline; simp
            · have : ((k : ℝ) + 1) = c.m := by exact_mod_cast h5
              rw [h6]; unfold wline; push_cast; rw [← this]; ring_nf; exact le_rfl
          · exact hC' n hn
    obtain ⟨C, hC, hC'⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k < c.m, ∀ n ∈ c.nodes k,
        wline c.m k (k + (n.1 : ℝ)) ≤ C * (n.2 : ℝ) := by
      have : ∀ N ≤ c.m, ∃ C : ℝ, 0 ≤ C ∧ ∀ k < N, ∀ n ∈ c.nodes k,
          wline c.m k (k + (n.1 : ℝ)) ≤ C * (n.2 : ℝ) := by
        intro N
        induction N with
        | zero => exact fun _ => ⟨0, le_rfl, fun k hk => by omega⟩
        | succ N ih =>
          intro hN
          obtain ⟨C, h0, h1⟩ := ih (by omega)
          obtain ⟨C', h0', h1'⟩ := hWnode N (by omega)
          refine ⟨C + C', add_nonneg h0 h0', fun k hk n hn => ?_⟩
          have hn0 : (0 : ℝ) ≤ n.2 := by exact_mod_cast vnn k (by omega) n hn
          rw [add_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | h2
          · linarith [h1 k h2 n hn, mul_nonneg h0' hn0]
          · subst h2; linarith [h1' n hn, mul_nonneg h0 hn0]
      exact this c.m le_rfl
    refine ⟨C, hC, fun x hx => ?_⟩
    obtain ⟨k, hk, t, ht, rfl⟩ := split x hx
    rw [RateCert.psi_eq h hk ht]
    refine (W_le_wline c.m k _).trans ?_
    obtain ⟨e, he, h1, h2, h3⟩ := (hU k hk).grid.piece ht
    obtain ⟨p, q, hp, hq, hpq, e1, e2⟩ := piece_mix ((hU k hk).grid.ordered e he) h1 h2
    obtain ⟨m1, m2⟩ := mem_of_pieces he
    obtain ⟨n1, hn1, r1⟩ := mem_realL m1
    obtain ⟨n2, hn2, r2⟩ := mem_realL m2
    have b1 := mul_le_mul_of_nonneg_left (hC' k hk n1 hn1) hp
    have b2 := mul_le_mul_of_nonneg_left (hC' k hk n2 hn2) hq
    rw [h3, e2, e1, r1, r2]
    unfold wline at b1 b2 ⊢
    push_cast at b1 b2 ⊢
    linear_combination b1 + b2 + (-((k * (c.m - k) : ℝ) / 2)) * hpq

/-- **A certificate that passes the check proves a two-sided rate bound**: for some constants
`a, b > 0`, all `n ≥ 1` and all beliefs, `a lo^n ψ ≤ W - V_n ≤ b hi^n ψ`. -/
theorem RateCert.rate (h : c.check = true) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) c.m,
      a * (c.lo : ℝ) ^ n * c.psi x ≤ W c.m x - V c.m n x ∧
      W c.m x - V c.m n x ≤ b * (c.hi : ℝ) ^ n * c.psi x := by
  obtain ⟨hm, hlo, hlo1, hhi, -⟩ := RateCert.facts h
  obtain ⟨hK, ⟨Λ, hΛ, hL⟩, -, hl, hu, C, hC, hW⟩ := RateCert.sound h
  exact two_sided hm hK hΛ hL hC hW (by exact_mod_cast hlo) (by exact_mod_cast hlo1)
    (by exact_mod_cast hhi) hl hu

/-- The same with everything about the certificate itself hidden: there is a function `ψ`, positive
inside `(0, m)`, and constants `a, b > 0` with `a lo^n ψ ≤ W - V_n ≤ b hi^n ψ` for all `n ≥ 1`. -/
def RateBetween (m : ℕ) (lo hi : ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, (∀ x : ℝ, 0 < x → x < m → 0 < ψ x) ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
      a * lo ^ n * ψ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ b * hi ^ n * ψ x

theorem RateCert.rateBetween (h : c.check = true) {m : ℕ} (hm : c.m = m) {lo hi : ℝ}
    (hlo : (c.lo : ℝ) = lo) (hhi : (c.hi : ℝ) = hi) : RateBetween m lo hi := by
  subst hm; subst hlo; subst hhi
  exact ⟨c.psi, (RateCert.sound h).2.2.1, RateCert.rate h⟩

end Insider
