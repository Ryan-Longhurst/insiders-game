/-
Exact values of `V_n` (the section "Exact values for few rounds" of the paper).

A certificate lists, for each `n`, some straight lines, each with an opponent strategy that proves
`V_n ≤ line` (Lemma 2), and some kinks, each with an insider plan that proves `V_n(kink) ≥ v`. As
`V_n` is concave, matching lines and kinks give `V_n` on all of `[0,m]`. This file proves that a
certificate that passes the check `levelOK` is right. All numbers in it are exact fractions.
-/
import Insider.Concave

open Finset

namespace Insider

/-! ### Sums and "for all" that the kernel can compute -/

/-- `f 0 + ... + f (n-1)`. -/
def rsum : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => rsum n f + f n

theorem rsum_eq (n : ℕ) (f : ℕ → ℚ) : ((rsum n f : ℚ) : ℝ) = ∑ i : Fin n, ((f i : ℚ) : ℝ) := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, Fin.sum_univ_castSucc]; push_cast; rw [ih]; simp

/-- `p 0 && ... && p (n-1)`. -/
def rall : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => rall n p && p n

theorem rall_spec : ∀ {n : ℕ} {p : ℕ → Bool}, rall n p = true → ∀ i < n, p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, p, h, i, hi => by
    rw [rall, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact rall_spec h.1 i h'
    · exact h.2

/-- `z₀ f(s₀) + z₁ f(s₁) + ...`. -/
def wsum : List ℚ → List (ℚ × ℚ) → (ℚ × ℚ → ℚ) → ℚ
  | z :: zs, s :: ss, f => z * f s + wsum zs ss f
  | _, _, _ => 0

/-! ### Certificates -/

/-- `pay` in exact fractions. -/
def payQ (i j : ℕ) (X : ℚ) : ℚ := if j < i then X - i else if i < j then j - X else 0

theorem payQ_cast (i j : ℕ) (X : ℚ) : ((payQ i j X : ℚ) : ℝ) = pay i j (X : ℝ) := by
  unfold payQ pay
  split_ifs <;> push_cast <;> rfl

/-- The line with height `l.1` at `0` and `l.2` at `m`. -/
def linQ (m : ℕ) (l : ℚ × ℚ) (X : ℚ) : ℚ := l.1 + (l.2 - l.1) / m * X

/-- The same line, for real `X`. -/
noncomputable def lin (m : ℕ) (l : ℚ × ℚ) (X : ℝ) : ℝ := (l.1 : ℝ) + ((l.2 : ℝ) - l.1) / m * X

theorem linQ_cast (m : ℕ) (l : ℚ × ℚ) (X : ℚ) : ((linQ m l X : ℚ) : ℝ) = lin m l X := by
  unfold linQ lin; push_cast; rfl

/-- An opponent strategy: a mix `y` over the first bid and, after each insider bid `i`, a mix
`z i` over the lines (that is, the strategies behind them) for one round fewer. -/
structure Reply where
  y : List ℚ
  z : List (List ℚ)

/-- An insider plan at belief `x` that earns at least `v`. After bid `i` the belief is `X i`, which
lies in piece number `seg i` of the previous value. -/
structure Kink where
  x : ℚ
  v : ℚ
  w : List ℚ
  X : List ℚ
  seg : List ℕ

/-- A piece `[l, r]` on which the value is given by `line`. -/
structure Piece where
  l : ℚ
  r : ℚ
  line : ℚ × ℚ

/-- What is known about `V_n`: every listed line lies above it, and it equals the line of each
piece on that piece. -/
structure Known (m n : ℕ) (lines : List (ℚ × ℚ)) (ps : List Piece) : Prop where
  above : ∀ l ∈ lines, ∀ X ∈ Set.Icc (0 : ℝ) m, V m n X ≤ lin m l X
  piece : ∀ p ∈ ps, 0 ≤ p.l ∧ p.r ≤ m ∧ ∀ X ∈ Set.Icc (p.l : ℝ) p.r, V m n X = lin m p.line X

/-- Does the reply prove that `line` lies above the next value? -/
def replyOK (m : ℕ) (lines : List (ℚ × ℚ)) (line : ℚ × ℚ) (R : Reply) : Bool :=
  rall m (fun j => decide (0 ≤ R.y.getD j 0)) && decide (rsum m (fun j => R.y.getD j 0) = 1) &&
  rall m fun i =>
    (R.z.getD i []).all (fun c => decide (0 ≤ c)) &&
    decide (wsum (R.z.getD i []) lines (fun _ => 1) = 1) &&
    decide (rsum m (fun j => R.y.getD j 0 * payQ i j 0) + wsum (R.z.getD i []) lines Prod.fst
      ≤ line.1) &&
    decide (rsum m (fun j => R.y.getD j 0 * payQ i j m) + wsum (R.z.getD i []) lines Prod.snd
      ≤ line.2)

/-- Does the plan prove that the next value is at least `v` at `x`? -/
def kinkOK (m : ℕ) (ps : List Piece) (K : Kink) : Bool :=
  let q : ℕ → Piece := fun i => ps.getD (K.seg.getD i 0) ⟨0, 0, (0, 0)⟩
  let w : ℕ → ℚ := fun i => K.w.getD i 0
  let X : ℕ → ℚ := fun i => K.X.getD i 0
  rall m (fun i => decide (0 ≤ w i) && decide (0 ≤ X i) && decide (X i ≤ m) &&
    decide (K.seg.getD i 0 < ps.length) && decide ((q i).l ≤ X i) && decide (X i ≤ (q i).r)) &&
  decide (rsum m w = 1) && decide (rsum m (fun i => w i * X i) = K.x) &&
  rall m fun j => decide (K.v ≤ rsum m (fun i => w i * payQ i j (X i)) +
    rsum m (fun i => w i * linQ m (q i).line (X i)))

/-- Is the value at `x` known to be at least that of `line`, from an end of `[0,m]` or a kink? -/
def endOK (m : ℕ) (Ks : List Kink) (line : ℚ × ℚ) (x : ℚ) : Bool :=
  (decide (x = 0) && decide (line.1 ≤ 0)) || (decide (x = m) && decide (line.2 ≤ 0)) ||
  Ks.any fun K => decide (K.x = x) && decide (linQ m line x ≤ K.v)

/-- One step of the check, from `n` rounds to `n+1`. -/
def levelOK (m : ℕ) (lines : List (ℚ × ℚ)) (ps : List Piece) (lines' : List (ℚ × ℚ))
    (Rs : List Reply) (Ks : List Kink) (ps' : List Piece) : Bool :=
  decide (lines'.length = Rs.length) &&
  (lines'.zip Rs).all (fun e => replyOK m lines e.1 e.2) && Ks.all (kinkOK m ps) &&
  ps'.all fun p => decide (0 ≤ p.l) && decide (p.l ≤ p.r) && decide (p.r ≤ m) &&
    lines'.any (fun l => decide (l = p.line)) && endOK m Ks p.line p.l && endOK m Ks p.line p.r

/-! ### The check is right -/

variable {m n : ℕ} {lines lines' : List (ℚ × ℚ)} {ps ps' : List Piece}

theorem known_zero (m : ℕ) : Known m 0 [(0, 0)] [⟨0, m, (0, 0)⟩] where
  above l hl X _ := by
    obtain rfl := List.mem_singleton.1 hl
    simp [V, lin]
  piece p hp := by
    obtain rfl := List.mem_singleton.1 hp
    refine ⟨le_rfl, le_rfl, fun X _ => ?_⟩
    simp [V, lin]

/-- A mix of lines above a number `v` gives a line above `v`. -/
theorem le_wsum {v X : ℝ} : ∀ {zs : List ℚ} {ls : List (ℚ × ℚ)}, (∀ c ∈ zs, 0 ≤ c) →
    (∀ l ∈ ls, v ≤ lin m l X) → ((wsum zs ls (fun _ => 1) : ℚ) : ℝ) * v ≤
      lin m (wsum zs ls Prod.fst, wsum zs ls Prod.snd) X
  | [], ls, _, _ => by simp [wsum, lin]
  | z :: zs, [], _, _ => by simp [wsum, lin]
  | z :: zs, l :: ls, hz, hl => by
    have h1 := le_wsum (fun c hc => hz c (List.mem_cons_of_mem _ hc))
      (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    have h2 : (z : ℝ) * v ≤ z * lin m l X :=
      mul_le_mul_of_nonneg_left (hl l List.mem_cons_self)
        (by exact_mod_cast hz z List.mem_cons_self)
    simp only [wsum, lin] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    calc _ = (z : ℝ) * v + (wsum zs ls (fun _ => 1) : ℝ) * v := by ring
      _ ≤ _ := add_le_add h2 h1
      _ = _ := by ring

theorem pay_split (hm : 0 < m) (i j : ℕ) (X : ℝ) :
    pay i j X = (1 - X / m) * pay i j 0 + X / m * pay i j m := by
  have : (m : ℝ) ≠ 0 := by positivity
  unfold pay
  split_ifs <;> field_simp <;> ring

/-- A reply that passes the check proves `V_{n+1} ≤ line`. -/
theorem reply_sound (hm : 0 < m) (hK : Known m n lines ps) {line : ℚ × ℚ} {R : Reply}
    (h : replyOK m lines line R = true) :
    ∀ X ∈ Set.Icc (0 : ℝ) m, V m (n + 1) X ≤ lin m line X := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [replyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro x hx
  refine lemma2 (y := fun j => ((R.y.getD j 0 : ℚ) : ℝ)) hm (fun j => ?_) ?_ (fun i X hX => ?_) hx
  · exact_mod_cast of_decide_eq_true (rall_spec h0 j j.2)
  · rw [← rsum_eq m fun j => R.y.getD j 0, h1, Rat.cast_one]
  · have h3 := rall_spec h2 i i.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨⟨hz, hz1⟩, ha⟩, hb⟩ := h3
    have hV := le_wsum (m := m) (X := X) hz fun l hl => hK.above l hl X hX
    rw [hz1, Rat.cast_one, one_mul] at hV
    have ha' : ((rsum m (fun j => R.y.getD j 0 * payQ i j 0) : ℚ) : ℝ)
        + (wsum (R.z.getD i []) lines Prod.fst : ℚ) ≤ line.1 := by exact_mod_cast ha
    have hb' : ((rsum m (fun j => R.y.getD j 0 * payQ i j m) : ℚ) : ℝ)
        + (wsum (R.z.getD i []) lines Prod.snd : ℚ) ≤ line.2 := by exact_mod_cast hb
    rw [rsum_eq] at ha' hb'
    have hh : h m (fun j => ((R.y.getD j 0 : ℚ) : ℝ)) i X
        = (1 - X / m) * ∑ j : Fin m, ((R.y.getD j 0 * payQ i j 0 : ℚ) : ℝ)
          + X / m * ∑ j : Fin m, ((R.y.getD j 0 * payQ i j m : ℚ) : ℝ) := by
      rw [h_eq, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [pay_split hm]
      push_cast [payQ_cast]
      ring
    have t0 : 0 ≤ X / m := div_nonneg hX.1 hm'.le
    have t1 : 0 ≤ 1 - X / m := by rw [sub_nonneg, div_le_one hm']; exact hX.2
    have e1 := mul_le_mul_of_nonneg_left ha' t1
    have e2 := mul_le_mul_of_nonneg_left hb' t0
    rw [hh]
    have e3 : lin m (wsum (R.z.getD i []) lines Prod.fst, wsum (R.z.getD i []) lines Prod.snd) X
        = (1 - X / m) * (wsum (R.z.getD i []) lines Prod.fst : ℚ)
          + X / m * (wsum (R.z.getD i []) lines Prod.snd : ℚ) := by unfold lin; ring
    rw [e3] at hV
    calc _ ≤ (1 - X / m) * (line.1 : ℝ) + X / m * line.2 := by linarith
      _ = _ := by ring

/-- A plan that passes the check proves `v ≤ V_{n+1}(x)`. -/
theorem kink_sound (hm : 0 < m) (hK : Known m n lines ps) {K : Kink}
    (h : kinkOK m ps K = true) : (K.v : ℝ) ≤ V m (n + 1) K.x := by
  simp only [kinkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' := fun i (hi : i < m) => rall_spec h1 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
  let P : Plan m (K.x : ℝ) :=
    { w := fun i => ((K.w.getD i 0 : ℚ) : ℝ)
      X := fun i => ((K.X.getD i 0 : ℚ) : ℝ)
      w_nonneg := fun i => by exact_mod_cast (h1' i i.2).1.1.1.1.1
      X_mem := fun i => ⟨by exact_mod_cast (h1' i i.2).1.1.1.1.2,
        by exact_mod_cast (h1' i i.2).1.1.1.2⟩
      w_sum := by rw [← rsum_eq m fun i => K.w.getD i 0, h2, Rat.cast_one]
      mean := by
        have := rsum_eq m fun i => K.w.getD i 0 * K.X.getD i 0
        rw [h3] at this
        rw [this]
        push_cast
        rfl }
  refine le_trans ?_ (P.value_le_T (V_bdd hm n))
  have hV : ∑ i, P.w i * V m n (P.X i) = ((rsum m (fun i => K.w.getD i 0 *
      linQ m (ps.getD (K.seg.getD i 0) ⟨0, 0, (0, 0)⟩).line (K.X.getD i 0)) : ℚ) : ℝ) := by
    rw [rsum_eq]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨⟨⟨_, hs⟩, hl⟩, hr⟩ := h1' i i.2
    have hmem : ps.getD (K.seg.getD i 0) ⟨0, 0, (0, 0)⟩ ∈ ps := by
      rw [← List.getElem_eq_getD (h := hs)]; exact List.getElem_mem hs
    have := (hK.piece _ hmem).2.2 ((K.X.getD i 0 : ℚ) : ℝ)
      ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    rw [Rat.cast_mul, linQ_cast, ← this]
  unfold Plan.value
  rw [hV]
  have hg : ∀ j, (K.v : ℝ) - ((rsum m (fun i => K.w.getD i 0 *
      linQ m (ps.getD (K.seg.getD i 0) ⟨0, 0, (0, 0)⟩).line (K.X.getD i 0)) : ℚ) : ℝ) ≤ P.g j := by
    intro j
    have h5 := of_decide_eq_true (rall_spec h4 j j.2)
    have h6 : P.g j = ((rsum m (fun i => K.w.getD i 0 * payQ i j (K.X.getD i 0)) : ℚ) : ℝ) := by
      rw [rsum_eq, Plan.g_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [Rat.cast_mul, payQ_cast]
    rw [h6, sub_le_iff_le_add]
    exact_mod_cast h5
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  linarith [P.le_iInf_g hg]

theorem end_sound (hm : 0 < m) (hK : Known m n lines ps) {Ks : List Kink}
    (hKs : ∀ K ∈ Ks, kinkOK m ps K = true) {line : ℚ × ℚ} {x : ℚ}
    (h : endOK m Ks line x = true) : lin m line x ≤ V m (n + 1) x := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [endOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨K, hKm, hx, hv⟩
  · rw [Rat.cast_zero, V_zero hm]
    have : (line.1 : ℝ) ≤ 0 := by exact_mod_cast h
    simpa [lin] using this
  · rw [Rat.cast_natCast, V_top hm]
    have h' : (line.2 : ℝ) ≤ 0 := by exact_mod_cast h
    have : lin m line m = line.2 := by unfold lin; field_simp; ring
    rw [this]; exact h'
  · subst hx
    have h1 : ((linQ m line K.x : ℚ) : ℝ) ≤ K.v := by exact_mod_cast hv
    rw [linQ_cast] at h1
    exact h1.trans (kink_sound hm hK (hKs K hKm))

/-- **The check is right**: one step from `n` rounds to `n+1`. -/
theorem level_sound (hm : 0 < m) (hK : Known m n lines ps) {Rs : List Reply} {Ks : List Kink}
    (h : levelOK m lines ps lines' Rs Ks ps' = true) : Known m (n + 1) lines' ps' := by
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hR⟩, hKs⟩, hP⟩ := h
  have above : ∀ l ∈ lines', ∀ X ∈ Set.Icc (0 : ℝ) m, V m (n + 1) X ≤ lin m l X := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < (lines'.zip Rs).length := by simp [List.length_zip, ← hlen, hi]
    have := hR _ (List.getElem_mem hi')
    rw [List.getElem_zip] at this
    exact reply_sound hm hK this
  refine ⟨above, fun p hp => ?_⟩
  obtain ⟨⟨⟨⟨⟨h0, hlr⟩, hr⟩, hl⟩, e1⟩, e2⟩ := hP p hp
  refine ⟨h0, hr, fun X hX => ?_⟩
  have h0' : (0 : ℝ) ≤ p.l := by exact_mod_cast h0
  have hr' : (p.r : ℝ) ≤ m := by exact_mod_cast hr
  have hlr' : (p.l : ℝ) ≤ p.r := by exact_mod_cast hlr
  have hX' : X ∈ Set.Icc (0 : ℝ) m := ⟨h0'.trans hX.1, hX.2.trans hr'⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl1, hl2⟩ := List.any_eq_true.1 hl
    rw [← of_decide_eq_true hl2]
    exact above l hl1 X hX'
  · have v1 := end_sound hm hK hKs e1
    have v2 := end_sound hm hK hKs e2
    rcases hlr'.eq_or_lt with heq | hlt
    · have : X = p.l := le_antisymm (heq ▸ hX.2) hX.1
      rw [this]; exact v1
    · have hd : (0 : ℝ) < p.r - p.l := sub_pos.2 hlt
      have ml : (p.l : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨h0', hlr'.trans hr'⟩
      have mr : (p.r : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨h0'.trans hlr', hr'⟩
      have hc := (V_concave hm (n + 1)).2 ml mr
        (show 0 ≤ (p.r - X) / (p.r - p.l) from div_nonneg (sub_nonneg.2 hX.2) hd.le)
        (show 0 ≤ (X - p.l) / (p.r - p.l) from div_nonneg (sub_nonneg.2 hX.1) hd.le)
        (by field_simp; ring)
      simp only [smul_eq_mul] at hc
      have hXe : (p.r - X) / (p.r - p.l) * (p.l : ℝ) + (X - p.l) / (p.r - p.l) * p.r = X := by
        field_simp; ring
      rw [hXe] at hc
      refine le_trans ?_ hc
      have a1 := mul_le_mul_of_nonneg_left v1 (div_nonneg (sub_nonneg.2 hX.2) hd.le)
      have a2 := mul_le_mul_of_nonneg_left v2 (div_nonneg (sub_nonneg.2 hX.1) hd.le)
      refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
      unfold lin
      field_simp
      ring

/-! ### Reading off values -/

/-- Do the pieces cover `[a, b]`, in order from left to right? -/
def covers : List Piece → ℚ → ℚ → Bool
  | [], a, b => decide (a = b)
  | p :: ps, a, b => decide (p.l = a) && covers ps p.r b

theorem covers_spec : ∀ {ps : List Piece} {a b : ℚ}, covers ps a b = true → ∀ X : ℝ,
    (a : ℝ) ≤ X → X < b → ∃ p ∈ ps, X ∈ Set.Icc (p.l : ℝ) p.r
  | [], a, b, h, X, h1, h2 => by
    rw [covers, decide_eq_true_eq] at h
    subst h
    exact absurd h2 h1.not_gt
  | p :: ps, a, b, h, X, h1, h2 => by
    rw [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt X p.r with h3 | h3
    · exact ⟨p, List.mem_cons_self, by rw [h.1]; exact h1, h3⟩
    · obtain ⟨q, hq, hX⟩ := covers_spec h.2 X h3.le h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hX⟩

/-- `V_n` is the lowest of the listed lines at **every** belief: it lies below all of them and is
equal to one of them. -/
def IsLowest (m n : ℕ) (lines : List (ℚ × ℚ)) : Prop :=
  ∀ X ∈ Set.Icc (0 : ℝ) m, (∀ l ∈ lines, V m n X ≤ lin m l X) ∧ ∃ l ∈ lines, V m n X = lin m l X

theorem Known.isLowest (hm : 0 < m) (hK : Known m n lines ps) (hc : covers ps 0 m = true)
    (hl : ps.all (fun p => lines.any fun l => decide (l = p.line)) = true)
    (hm1 : lines.any (fun l => decide (l.2 = 0)) = true) : IsLowest m n lines := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  intro X hX
  refine ⟨fun l h => hK.above l h X hX, ?_⟩
  rcases hX.2.eq_or_lt with rfl | h
  · obtain ⟨l, h1, h2⟩ := List.any_eq_true.1 hm1
    refine ⟨l, h1, ?_⟩
    rw [V_top hm, lin, of_decide_eq_true h2]
    field_simp
    simp
  · obtain ⟨p, hp, hpX⟩ := covers_spec hc X (by simpa using hX.1) (by simpa using h)
    obtain ⟨l, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 hl p hp)
    exact ⟨l, h1, by rw [of_decide_eq_true h2]; exact (hK.piece p hp).2.2 X hpX⟩

/-- The value at a rational belief, in exact fractions. -/
theorem Known.eval (hK : Known m n lines ps) (x v : ℚ)
    (h : ps.any (fun p => decide (p.l ≤ x) && decide (x ≤ p.r) && decide (linQ m p.line x = v))
      = true) : V m n (x : ℝ) = v := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [(hK.piece p hp).2.2 x ⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩, ← linQ_cast, h.2]

end Insider
