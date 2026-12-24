/-
The actual repeated game of Section 1, with strategies, and the proof that its value is `V_n`.

A reader should compare the definitions `Mix`, `Strategy`, `total` and `profit` below with the
description of the game in the paper.
-/
import Insider.Concave
import Mathlib.Analysis.LocallyConvex.Separation

open Finset

namespace Insider

/-- A mixed bid: a chance for each of the bids `0, ..., m-1`. -/
structure Mix (m : ℕ) where
  y : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ y i
  sum : ∑ i, y i = 1

/-- A strategy of one player: a mixed bid for every history. A history is the list of the pairs
(insider's bid, opponent's bid) of the rounds already played, oldest first. Both bids are
announced after every round, so both players know the history. -/
abbrev Strategy (m : ℕ) := List (Fin m × Fin m) → Mix m

/-- What a player's strategy becomes after a first round with bids `a = (i, j)`. -/
def Strategy.after {m : ℕ} (σ : Strategy m) (a : Fin m × Fin m) : Strategy m :=
  fun history => σ (a :: history)

/-- The insider's expected total profit over `n` rounds when the share is worth `c`, the insider
plays `σ` and the opponent plays `τ`. In each round the higher bidder buys one share from the
other at their own bid (`pay i j c` is the insider's profit), and equal bids mean no trade. -/
noncomputable def total {m : ℕ} (c : ℝ) : ℕ → Strategy m → Strategy m → ℝ
  | 0, _, _ => 0
  | n + 1, σ, τ => ∑ i, ∑ j, (σ []).y i * (τ []).y j *
      (pay i j c + total c n (σ.after (i, j)) (τ.after (i, j)))

/-- The insider's expected total profit when the share is worth `m` with probability `p` and `0`
otherwise. The insider knows which, so they have one strategy for each case; the opponent does
not, so they have a single strategy. -/
noncomputable def profit {m : ℕ} (p : ℝ) (n : ℕ) (σhigh σlow τ : Strategy m) : ℝ :=
  p * total m n σhigh τ + (1 - p) * total 0 n σlow τ

variable {m : ℕ} {f : ℝ → ℝ}

theorem sum_div (s : Finset (Fin m)) (v : Fin m → ℝ) (a : ℝ) :
    (∑ i ∈ s, v i) / a = ∑ i ∈ s, v i / a := by
  simp_rw [div_eq_mul_inv]; exact sum_mul _ _ _

/-- `pay i j X` is affine in `X`. -/
theorem pay_affine (i j : ℕ) {a b c d : ℝ} (hab : a + b = 1) :
    a * pay i j c + b * pay i j d = pay i j (a * c + b * d) := by
  unfold pay
  split_ifs
  · linear_combination (-(i : ℝ)) * hab
  · linear_combination (j : ℝ) * hab
  · ring

/-- The pure bid `k`. -/
def Mix.pure (k : Fin m) : Mix m where
  y i := if i = k then 1 else 0
  nonneg i := by split_ifs <;> norm_num
  sum := by simp

/-! ### The insider can guarantee `V_n` -/

/-- Beliefs after each bid, turned back into a mixed bid for one state of the world. -/
theorem exists_mix (hm : 0 < m) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (s : ℝ) (hs : ∑ i, v i = s) :
    ∃ M : Mix m, ∀ i, s * M.y i = v i := by
  rcases (hs ▸ sum_nonneg fun i _ => hv i : 0 ≤ s).eq_or_lt with h | h
  · subst h
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => hv i).1 hs
    exact ⟨Mix.pure ⟨0, hm⟩, fun i => by rw [h0 i (mem_univ i), zero_mul]⟩
  · refine ⟨⟨fun i => v i / s, fun i => div_nonneg (hv i) h.le, ?_⟩, fun i => ?_⟩
    · rw [← sum_div, hs, div_self h.ne']
    · field_simp

theorem insider_guarantee (hm : 0 < m) (n : ℕ) : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    ∃ σhigh σlow : Strategy m, ∀ τ : Strategy m, V m n (m * p) ≤ profit p n σhigh σlow τ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  induction n with
  | zero => exact fun p _ => ⟨fun _ => Mix.pure ⟨0, hm⟩, fun _ => Mix.pure ⟨0, hm⟩, fun τ => by
      simp [profit, total, V]⟩
  | succ n ih =>
    intro p hp
    have hx : (m * p : ℝ) ∈ Set.Icc (0 : ℝ) m :=
      ⟨mul_nonneg hm'.le hp.1, mul_le_of_le_one_right hm'.le hp.2⟩
    obtain ⟨P, hP⟩ := V_attained hm n hx
    -- the probability of a high share after bid `i`
    have hq : ∀ i, P.X i / m ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨div_nonneg (P.X_mem i).1 hm'.le, (div_le_one hm').2 (P.X_mem i).2⟩
    choose S₁ S₀ hS using fun i => ih (P.X i / m) (hq i)
    have hmean : ∑ i, P.w i * (P.X i / m) = p := by
      simp_rw [← mul_div_assoc]
      rw [← sum_div, P.mean]; field_simp
    obtain ⟨M₁, hM₁⟩ := exists_mix hm (fun i => P.w i * (P.X i / m))
      (fun i => mul_nonneg (P.w_nonneg i) (hq i).1) p hmean
    obtain ⟨M₀, hM₀⟩ := exists_mix hm (fun i => P.w i * (1 - P.X i / m))
      (fun i => mul_nonneg (P.w_nonneg i) (sub_nonneg.2 (hq i).2)) (1 - p)
      (by simp_rw [mul_sub, mul_one, sum_sub_distrib]; rw [P.w_sum, hmean])
    refine ⟨fun | [] => M₁ | a :: h => S₁ a.1 h, fun | [] => M₀ | a :: h => S₀ a.1 h, fun τ => ?_⟩
    -- expand the first round
    have e : profit p (n + 1) (fun | [] => M₁ | a :: h => S₁ a.1 h)
        (fun | [] => M₀ | a :: h => S₀ a.1 h) τ
        = ∑ i, ∑ j, (τ []).y j * (P.w i * (pay i j (P.X i)
          + profit (P.X i / m) n (S₁ i) (S₀ i) (τ.after (i, j)))) := by
      simp only [profit, total, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have a1 := hM₁ i
      have a0 := hM₀ i
      have a2 := pay_affine i j (a := P.X i / m) (b := 1 - P.X i / m) (c := m) (d := 0) (by ring)
      rw [div_mul_cancel₀ _ hm'.ne', mul_zero, add_zero] at a2
      have b1 : Strategy.after (fun | [] => M₁ | a :: h => S₁ a.1 h : Strategy m) (i, j)
        = S₁ i := rfl
      have b0 : Strategy.after (fun | [] => M₀ | a :: h => S₀ a.1 h : Strategy m) (i, j)
        = S₀ i := rfl
      rw [b1, b0, ← a2]
      linear_combination
        ((τ []).y j * (pay i j m + total m n (S₁ i) (τ.after (i, j)))) * a1
        + ((τ []).y j * (pay i j 0 + total 0 n (S₀ i) (τ.after (i, j)))) * a0
    rw [e, ← hP, sum_comm]
    have hτ := (τ []).sum
    calc P.value (V m n) = ∑ j, (τ []).y j * P.value (V m n) := by rw [← sum_mul, hτ, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((τ []).nonneg j)
    have h1 := P.iInf_g_le j
    rw [P.g_eq] at h1
    have h2 : ∑ i, P.w i * V m n (P.X i)
        ≤ ∑ i, P.w i * profit (P.X i / m) n (S₁ i) (S₀ i) (τ.after (i, j)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg i)
      have := hS i (τ.after (i, j))
      rwa [mul_div_cancel₀ _ hm'.ne'] at this
    unfold Plan.value
    simp_rw [mul_add, sum_add_distrib]
    linarith

/-! ### The opponent can hold the insider to `V_n` -/

/-- The converse of Lemma 2: if `T f ≤ ℓ` on `[0,m]` and `f` is concave, some mix of the opponent
proves it. -/
theorem lemma2_converse (hm : 0 < m) (hf : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) f) {B : ℝ}
    (hB : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ B) {c₀ c₁ : ℝ}
    (hℓ : ∀ x ∈ Set.Icc (0 : ℝ) m, T m f x ≤ c₀ + c₁ * x) :
    ∃ M : Mix m, ∀ i : Fin m, ∀ X ∈ Set.Icc (0 : ℝ) m,
      ∑ j, M.y j * pay i j X + f X ≤ c₀ + c₁ * X := by
  let gain : ∀ x, Plan m x → ℝ := fun x P => ∑ i, P.w i * f (P.X i) - (c₀ + c₁ * x)
  let O : Set (Fin m → ℝ) := {v | ∃ x, ∃ P : Plan m x, ∀ j, v j < P.g j + gain x P}
  have hO : IsOpen O := by
    have : O = ⋃ x, ⋃ P : Plan m x, ⋂ j, {v : Fin m → ℝ | v j < P.g j + gain x P} := by
      ext v; simp [O]
    rw [this]
    exact isOpen_iUnion fun x => isOpen_iUnion fun P => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_apply j) continuous_const
  have hOc : Convex ℝ O := by
    rintro v ⟨x, P, hP⟩ v' ⟨x', P', hP'⟩ p q hp hq hpq
    obtain ⟨R, h1, h2⟩ := P.mix hf hp hq hpq P'
    refine ⟨_, R, fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : p * v j + q * v' j < p * (P.g j + gain x P) + q * (P'.g j + gain x' P') := by
      rcases hp.eq_or_lt with h0 | h0
      · obtain rfl : q = 1 := by linarith
        rw [← h0]; linarith [hP' j]
      · have := mul_lt_mul_of_pos_left (hP j) h0
        have := mul_le_mul_of_nonneg_left (hP' j).le hq
        linarith
    refine h3.trans_le ?_
    simp only [gain]
    rw [h1]
    linear_combination h2 + (-c₀) * hpq
  have hO0 : (0 : Fin m → ℝ) ∉ O := by
    rintro ⟨x, P, hP⟩
    obtain ⟨j, hj⟩ := P.exists_g_eq
    have h1 := hP j
    have h2 := (P.value_le_T hB).trans (hℓ x P.mem_Icc)
    simp only [Pi.zero_apply, gain] at h1
    unfold Plan.value at h2
    linarith
  obtain ⟨F, hF⟩ := geometric_hahn_banach_open_point hOc hO hO0
  rw [map_zero] at hF
  let y : Fin m → ℝ := fun j => F (Pi.single j 1)
  have hFv : ∀ v : Fin m → ℝ, F v = ∑ j, y j * v j := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- every pure bid at every belief gives points of `O`
  have key : ∀ i : Fin m, ∀ X ∈ Set.Icc (0 : ℝ) m, ∀ δ : Fin m → ℝ, (∀ j, 0 < δ j) →
      ∑ j, y j * (pay i j X + f X - (c₀ + c₁ * X) - δ j) < 0 := by
    intro i X hX δ hδ
    rw [← hFv]
    refine hF _ ⟨X, Plan.stayAt i hX, fun j => ?_⟩
    have h1 : (Plan.stayAt i hX).g j = pay i j X := by
      rw [Plan.g_eq]; simp [Plan.stayAt]
    have h2 : gain X (Plan.stayAt i hX) = f X - (c₀ + c₁ * X) := by simp [gain, Plan.stayAt]
    rw [h1, h2]; linarith [hδ j]
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg m⟩
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    by_contra hneg
    push Not at hneg
    set K := ∑ j', y j' * (pay (⟨0, hm⟩ : Fin m) j' 0 + f 0 - (c₀ + c₁ * 0) - 1) with hK
    have h1 := key ⟨0, hm⟩ 0 h0m (fun j' => 1 + if j' = j then |K| / (-y j) else 0) fun j' => by
      split_ifs
      · have : 0 ≤ |K| / (-y j) := div_nonneg (abs_nonneg _) (by linarith)
        linarith
      · norm_num
    have h2 : ∑ j', y j' * (pay (⟨0, hm⟩ : Fin m) j' 0 + f 0 - (c₀ + c₁ * 0)
        - (1 + if j' = j then |K| / (-y j) else 0)) = K - y j * (|K| / (-y j)) := by
      rw [hK]
      have : ∀ j', y j' * (pay (⟨0, hm⟩ : Fin m) j' 0 + f 0 - (c₀ + c₁ * 0)
          - (1 + if j' = j then |K| / (-y j) else 0))
          = y j' * (pay (⟨0, hm⟩ : Fin m) j' 0 + f 0 - (c₀ + c₁ * 0) - 1)
            - if j' = j then y j * (|K| / (-y j)) else 0 := by
        intro j'
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl fun j' _ => this j', sum_sub_distrib, sum_ite_eq' univ j,
        ite_eq_left (mem_univ j)]
    rw [h2] at h1
    have h3 : y j * (|K| / (-y j)) = -|K| := by
      have := hneg.ne
      field_simp
    rw [h3] at h1
    linarith [neg_abs_le K]
  have hs : 0 < ∑ j, y j := by
    rcases (sum_nonneg fun j (_ : j ∈ univ) => hy j).eq_or_lt with h | h
    · have h0 := (sum_eq_zero_iff_of_nonneg fun j _ => hy j).1 h.symm
      have h1 := key ⟨0, hm⟩ 0 h0m (fun _ => 1) (fun _ => one_pos)
      rw [sum_eq_zero fun j hj => by rw [h0 j hj, zero_mul]] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h
  refine ⟨⟨fun j => y j / ∑ j, y j, fun j => div_nonneg (hy j) hs.le, by
    rw [← sum_div, div_self hs.ne']⟩, fun i X hX => ?_⟩
  -- let the slack `δ` tend to zero
  have h1 : ∑ j, y j * pay i j X + (∑ j, y j) * (f X - (c₀ + c₁ * X)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := key i X hX (fun _ => δ / ∑ j, y j) (fun _ => div_pos hδ hs)
    have e : ∑ j, y j * (pay i j X + f X - (c₀ + c₁ * X) - δ / ∑ j, y j)
        = ∑ j, y j * pay i j X + (∑ j, y j) * (f X - (c₀ + c₁ * X)) - δ := by
      have : ∀ j, y j * (pay i j X + f X - (c₀ + c₁ * X) - δ / ∑ j, y j)
          = y j * pay i j X + y j * (f X - (c₀ + c₁ * X) - δ / ∑ j, y j) := fun j => by ring
      simp_rw [this]
      rw [sum_add_distrib, ← sum_mul]
      field_simp
      ring
    rw [e] at this
    linarith
  have h2 : ∑ j, y j / (∑ j, y j) * pay i j X = (∑ j, y j * pay i j X) / ∑ j, y j := by
    rw [sum_div]; exact sum_congr rfl fun j _ => by ring
  simp only
  rw [h2]
  have h3 : (∑ j, y j * pay i j X) / ∑ j, y j ≤ -(f X - (c₀ + c₁ * X)) := by
    rw [div_le_iff₀ hs]; linarith
  linarith

/-- If the line `ℓ` lies above `V_n`, one strategy of the opponent holds the insider to `ℓ(0)` when
the share is worthless and to `ℓ(m)` when it is worth `m`. -/
theorem opponent_line (hm : 0 < m) (n : ℕ) : ∀ c₀ c₁ : ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) m, V m n x ≤ c₀ + c₁ * x) →
    ∃ τ : Strategy m, ∀ σ : Strategy m, ∀ c ∈ ({0, (m : ℝ)} : Set ℝ),
      total c n σ τ ≤ c₀ + c₁ * c := by
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmem : ∀ c ∈ ({0, (m : ℝ)} : Set ℝ), c ∈ Set.Icc (0 : ℝ) m := by
    rintro c (rfl | rfl)
    · exact ⟨le_rfl, hm'⟩
    · exact ⟨hm', le_rfl⟩
  induction n with
  | zero =>
    intro c₀ c₁ h
    exact ⟨fun _ => Mix.pure ⟨0, hm⟩, fun σ c hc => by simpa [total, V] using h c (hmem c hc)⟩
  | succ n ih =>
    intro c₀ c₁ h
    obtain ⟨M, hM⟩ := lemma2_converse hm (V_concave hm n) (V_bdd hm n) h
    -- after bid `i` the opponent continues with the line `ℓ - h_i`
    have hline : ∀ i : Fin m, ∃ d₀ d₁ : ℝ, ∀ X, ∑ j, M.y j * pay i j X = d₀ + d₁ * X := by
      intro i
      refine ⟨∑ j, M.y j * pay i j 0, ∑ j, M.y j * (pay i j 1 - pay i j 0), fun X => ?_⟩
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := pay_affine i j (a := X) (b := 1 - X) (c := 1) (d := 0) (by ring)
      rw [mul_one, mul_zero, add_zero] at this
      rw [← this]; ring
    choose d₀ d₁ hd using hline
    choose τ' hτ' using fun i => ih (c₀ - d₀ i) (c₁ - d₁ i) fun X hX => by
      have := hM i X hX
      rw [hd] at this
      linarith
    refine ⟨fun | [] => M | a :: h => τ' a.1 h, fun σ c hc => ?_⟩
    have b1 : ∀ i j, Strategy.after (fun | [] => M | a :: h => τ' a.1 h : Strategy m) (i, j)
        = τ' i := fun _ _ => rfl
    simp only [total, b1]
    calc ∑ i, ∑ j, (σ []).y i * M.y j * (pay i j c + total c n (σ.after (i, j)) (τ' i))
        ≤ ∑ i, (σ []).y i * (c₀ + c₁ * c) := sum_le_sum fun i _ => ?_
      _ = c₀ + c₁ * c := by rw [← sum_mul, (σ []).sum, one_mul]
    simp_rw [mul_assoc]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((σ []).nonneg i)
    calc ∑ j, M.y j * (pay i j c + total c n (σ.after (i, j)) (τ' i))
        ≤ ∑ j, M.y j * (pay i j c + ((c₀ - d₀ i) + (c₁ - d₁ i) * c)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (hτ' i _ c hc)) (M.nonneg j)
      _ = c₀ + c₁ * c := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, M.sum]
          rw [hd]; ring

/-- A concave Lipschitz function on `[0,m]` has a line of support at every point. -/
theorem exists_support (hf : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) f) {Λ : ℝ} (hL : LipOn m Λ f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    ∃ s : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) m, f y ≤ f x + s * (y - x) := by
  -- the slopes of `f` to the right of `x`, together with `-Λ`
  let A : Set ℝ := {s | s = -Λ ∨ ∃ z ∈ Set.Icc (0 : ℝ) m, x < z ∧ s = (f z - f x) / (z - x)}
  have left : ∀ y ∈ Set.Icc (0 : ℝ) m, y < x → ∀ s ∈ A, s ≤ (f x - f y) / (x - y) := by
    rintro y hy hyx s (rfl | ⟨z, hz, hxz, rfl⟩)
    · rw [le_div_iff₀ (sub_pos.2 hyx)]
      have := (abs_le.1 (hL x hx y hy)).1
      rw [abs_of_pos (sub_pos.2 hyx)] at this
      linarith
    · exact hf.slope_anti_adjacent hy hz hyx hxz
  have bdd : BddAbove A := by
    refine ⟨|Λ|, ?_⟩
    rintro s (rfl | ⟨z, hz, hxz, rfl⟩)
    · exact neg_le_abs Λ
    · rw [div_le_iff₀ (sub_pos.2 hxz)]
      have h1 := (abs_le.1 (hL z hz x hx)).2
      rw [abs_of_pos (sub_pos.2 hxz)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) (sub_pos.2 hxz).le)
  refine ⟨sSup A, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · have h1 : sSup A ≤ (f x - f y) / (x - y) := csSup_le ⟨-Λ, Or.inl rfl⟩ (left y hy h)
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 : (f y - f x) / (y - x) ≤ sSup A := le_csSup bdd (Or.inr ⟨y, hy, h, rfl⟩)
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

theorem opponent_guarantee (hm : 0 < m) (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ τ : Strategy m, ∀ σhigh σlow : Strategy m, profit p n σhigh σlow τ ≤ V m n (m * p) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (m * p : ℝ) ∈ Set.Icc (0 : ℝ) m :=
    ⟨mul_nonneg hm'.le hp.1, mul_le_of_le_one_right hm'.le hp.2⟩
  obtain ⟨s, hs⟩ := exists_support (V_concave hm n) (V_lip hm n) hx
  obtain ⟨τ, hτ⟩ := opponent_line hm n (V m n (m * p) - s * (m * p)) s fun X hX => by
    linarith [hs X hX]
  refine ⟨τ, fun σ₁ σ₀ => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hτ σ₁ m (by simp)) hp.1
  have h0 := mul_le_mul_of_nonneg_left (hτ σ₀ 0 (by simp)) (sub_nonneg.2 hp.2)
  unfold profit
  linarith

/-- **The value of the repeated game is `V_n`.** For every number of rounds `n` and every
probability `p`, the insider has strategies that earn at least `V_n(m p)` against every strategy
of the opponent, and the opponent has a strategy that holds the insider to at most `V_n(m p)`. -/
theorem repeated_game_value (hm : 0 < m) (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∃ σhigh σlow : Strategy m, ∀ τ, V m n (m * p) ≤ profit p n σhigh σlow τ) ∧
    (∃ τ : Strategy m, ∀ σhigh σlow, profit p n σhigh σlow τ ≤ V m n (m * p)) :=
  ⟨insider_guarantee hm n p hp, opponent_guarantee hm n hp⟩

end Insider
