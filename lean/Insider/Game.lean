/-
The bidding game, as defined in Sections 1 and 2 of the paper.

Everything a reader has to compare with the paper by eye is in this file
(and in `Insider/Lossless.lean`, `Insider/Repeated.lean` for later sections).
Beliefs are measured by `x = m * p`, so they run from `0` to `m`.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open Finset

namespace Insider

/-- The line that agrees with `W` on the unit interval `[j, j+1]`: height `j (m-j) / 2` at `j`
and slope `(m - 2j - 1) / 2`. In the paper this is `ℓ_j`. -/
noncomputable def wline (m : ℕ) (j : ℤ) (X : ℝ) : ℝ :=
  (j * (m - j) : ℝ) / 2 + (X - j) * ((m - 2 * j - 1 : ℝ) / 2)

/-- The limit value `W`, equation (1) of the paper: `k (m-k) / 2` at whole numbers `k`, and
linear in between. See `W_int` and `W_eq_wline`. -/
noncomputable def W (m : ℕ) (x : ℝ) : ℝ := wline m ⌊x⌋ x

/-- A plan at belief `x`: chances `w i` for the bids `i = 0, ..., m-1` and beliefs `X i` in
`[0, m]`, with `∑ w i = 1` and `∑ w i * X i = x`. -/
structure Plan (m : ℕ) (x : ℝ) where
  w : Fin m → ℝ
  X : Fin m → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  X_mem : ∀ i, X i ∈ Set.Icc (0 : ℝ) m
  w_sum : ∑ i, w i = 1
  mean : ∑ i, w i * X i = x

/-- The insider's expected profit this round if the opponent bids `j`:
`g_j = ∑_{i > j} w_i (X_i - i) + ∑_{i < j} w_i (j - X_i)`. -/
def Plan.g {m : ℕ} {x : ℝ} (P : Plan m x) (j : Fin m) : ℝ :=
  ∑ i ∈ Ioi j, P.w i * (P.X i - (i : ℕ)) + ∑ i ∈ Iio j, P.w i * ((j : ℕ) - P.X i)

/-- The bracket in equation (3): `min_j g_j + ∑ w_i f(X_i)`. -/
noncomputable def Plan.value {m : ℕ} {x : ℝ} (P : Plan m x) (f : ℝ → ℝ) : ℝ :=
  (⨅ j, P.g j) + ∑ i, P.w i * f (P.X i)

/-- The one-round operator, equation (3). It is written as a supremum; `Insider/Concave.lean`
proves that the supremum is a maximum in every case the paper uses. -/
noncomputable def T (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ⨆ P : Plan m x, P.value f

/-- The value of the `n`-round game: `V_0 = 0` and `V_{n+1} = T V_n`.
`Insider/Repeated.lean` proves that this is the value of the actual repeated game. -/
noncomputable def V (m : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => T m (V m n)

/-! ### The limit value `W` is the lowest of its lines -/

/-- `W` lies below each of its lines, so it is concave. -/
theorem W_le_wline (m : ℕ) (j : ℤ) (x : ℝ) : W m x ≤ wline m j x := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  unfold W
  generalize hn : ⌊x⌋ = n at h1 h2
  have key : wline m j x - wline m n x = ((j : ℝ) - n) * (((j : ℝ) - n + 1) / 2 - (x - n)) := by
    unfold wline; ring
  have : 0 ≤ wline m j x - wline m n x := by
    rw [key]
    rcases lt_trichotomy j n with h | h | h
    · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
    · subst h; simp
    · have : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
      apply mul_nonneg <;> linarith
  linarith

/-- `W` agrees with the line `ℓ_k` on `[k, k+1]`. -/
theorem W_eq_wline (m : ℕ) (k : ℤ) {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1) :
    W m x = wline m k x := by
  rcases h2.lt_or_eq with h | h
  · have : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨h1, h⟩
    simp [W, this]
  · have : ⌊x⌋ = k + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [W, this, h]; unfold wline; push_cast; ring

/-- `W(k) = k (m-k) / 2` at whole numbers. -/
theorem W_int (m : ℕ) (k : ℤ) : W m k = (k : ℝ) * (m - k) / 2 := by
  rw [W_eq_wline m k le_rfl (by linarith)]; unfold wline; ring

/-! ### Profit from one pair of bids -/

/-- What the insider earns by bidding `i` against `j` when the belief after bid `i` is `X`. -/
def pay (i j : ℕ) (X : ℝ) : ℝ := if j < i then X - i else if i < j then j - X else 0

variable {m : ℕ} {x : ℝ}

theorem Plan.g_eq (P : Plan m x) (j : Fin m) : P.g j = ∑ i, P.w i * pay i j (P.X i) := by
  unfold Plan.g
  rw [← filter_lt_eq_Ioi, ← filter_gt_eq_Iio, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold pay
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, Fin.lt_def.1 h, (Fin.lt_def.1 h).not_gt]
  · simp [h]
  · simp [h, h.not_gt, Fin.lt_def.1 h]

theorem Plan.pos (P : Plan m x) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simpa using P.w_sum
  · exact h

theorem Plan.iInf_g_le (P : Plan m x) (j : Fin m) : ⨅ j, P.g j ≤ P.g j :=
  ciInf_le (Set.finite_range _).bddBelow j

theorem Plan.le_iInf_g (P : Plan m x) {c : ℝ} (h : ∀ j, c ≤ P.g j) : c ≤ ⨅ j, P.g j :=
  have : Nonempty (Fin m) := ⟨⟨0, P.pos⟩⟩
  le_ciInf h

/-- The smallest `g_j` is attained by some bid `j`. -/
theorem Plan.exists_g_eq (P : Plan m x) : ∃ j, P.g j = ⨅ j, P.g j :=
  have : Nonempty (Fin m) := ⟨⟨0, P.pos⟩⟩
  exists_eq_ciInf_of_finite

/-- The plan that always bids `k` and gives nothing away. -/
def Plan.stayAt (k : Fin m) (hx : x ∈ Set.Icc (0 : ℝ) m) : Plan m x where
  w i := if i = k then 1 else 0
  X _ := x
  w_nonneg i := by split_ifs <;> norm_num
  X_mem _ := hx
  w_sum := by simp
  mean := by simp

/-- Always bid `0`. Used only to know that plans exist. -/
def Plan.stay (hm : 0 < m) (hx : x ∈ Set.Icc (0 : ℝ) m) : Plan m x := Plan.stayAt ⟨0, hm⟩ hx

theorem Plan.mem_Icc (P : Plan m x) : x ∈ Set.Icc (0 : ℝ) m := by
  rw [← P.mean]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (P.w_nonneg i) (P.X_mem i).1
  · calc ∑ i, P.w i * P.X i ≤ ∑ i, P.w i * (m : ℝ) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P.X_mem i).2 (P.w_nonneg i)
      _ = m := by rw [← sum_mul, P.w_sum, one_mul]

/-! ### Lemma 2 of the paper -/

/-- `h^y_i(X)`: what bid `i` at belief `X` earns the insider when the opponent mixes with
chances `y`. -/
def h (m : ℕ) (y : Fin m → ℝ) (i : Fin m) (X : ℝ) : ℝ :=
  ∑ j ∈ Iio i, y j * (X - (i : ℕ)) + ∑ j ∈ Ioi i, y j * ((j : ℕ) - X)

theorem h_eq (y : Fin m → ℝ) (i : Fin m) (X : ℝ) : h m y i X = ∑ j, y j * pay i j X := by
  unfold h
  rw [← filter_lt_eq_Ioi, ← filter_gt_eq_Iio, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold pay
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, Fin.lt_def.1 h, (Fin.lt_def.1 h).not_gt]
  · simp [h]
  · simp [h, h.not_gt, Fin.lt_def.1 h]

/-- The pure bid `k`, written `e_k` in the paper. -/
theorem h_pure (k i : Fin m) (X : ℝ) : h m (fun j => if j = k then 1 else 0) i X = pay i k X := by
  rw [h_eq]; simp

/-- Lemma 2, for a single plan. -/
theorem Plan.value_le_of_cert (P : Plan m x) {f : ℝ → ℝ} {y : Fin m → ℝ} {c₀ c₁ : ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1)
    (hc : ∀ i, ∀ X ∈ Set.Icc (0 : ℝ) m, h m y i X + f X ≤ c₀ + c₁ * X) :
    P.value f ≤ c₀ + c₁ * x := by
  have h1 : ⨅ j, P.g j ≤ ∑ j, y j * P.g j := by
    calc ⨅ j, P.g j = ∑ j, y j * ⨅ j, P.g j := by rw [← sum_mul, hy1, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (P.iInf_g_le j) (hy j)
  have h2 : ∑ j, y j * P.g j = ∑ i, P.w i * h m y i (P.X i) := by
    simp_rw [P.g_eq, h_eq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, P.w i * h m y i (P.X i) + ∑ i, P.w i * f (P.X i)
      ≤ ∑ i, P.w i * (c₀ + c₁ * P.X i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hc i _ (P.X_mem i)) (P.w_nonneg i)
  have h4 : ∑ i, P.w i * (c₀ + c₁ * P.X i) = c₀ + c₁ * x := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, P.w_sum, mul_left_comm _ c₁, ← mul_sum, P.mean]
    ring
  unfold Plan.value
  linarith

/-- **Lemma 2.** If the affine function `ℓ(X) = c₀ + c₁ X` satisfies
`ℓ(X) ≥ h^y_i(X) + f(X)` for some mix `y`, all `i` and all `X ∈ [0,m]`, then `T f ≤ ℓ` on
`[0,m]`. -/
theorem lemma2 (hm : 0 < m) {f : ℝ → ℝ} {y : Fin m → ℝ} {c₀ c₁ : ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1)
    (hc : ∀ i, ∀ X ∈ Set.Icc (0 : ℝ) m, h m y i X + f X ≤ c₀ + c₁ * X)
    (hx : x ∈ Set.Icc (0 : ℝ) m) : T m f x ≤ c₀ + c₁ * x :=
  have : Nonempty (Plan m x) := ⟨Plan.stay hm hx⟩
  ciSup_le fun P => P.value_le_of_cert hy hy1 hc

end Insider
