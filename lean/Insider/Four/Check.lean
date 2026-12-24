/-
The finite check of the section "Four bids". The function `φ` has ten corners and nine pieces. On
every piece the opponent uses the weights `a, b` and the line `λ` below. `node_ok` states the
paper's inequalities for every piece, every bid and every corner, at the largest allowed `ε = 2/5`.
The strict ones are decided by the interval calculator, the 40 ties by the exact identities in
`Insider/Four/Algebra.lean`.
-/
import Insider.Four.Algebra
import Insider.OneRound

namespace Insider.Four

open Ex

set_option linter.unusedSimpArgs false

/-- The ten corners `0, 1, A, B, 2, C, D, E, 3, 4`. -/
noncomputable def nX : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => pA
  | 3 => pB
  | 4 => 2
  | 5 => pC
  | 6 => pD
  | 7 => pE
  | 8 => 3
  | 9 => 4
  | _ => 0

/-- The values of `φ` at the corners. -/
noncomputable def nF : ℕ → ℝ
  | 0 => 0
  | 1 => f1
  | 2 => 1
  | 3 => fB
  | 4 => f2
  | 5 => fC
  | 6 => fD
  | 7 => fE
  | 8 => f3
  | 9 => 0
  | _ => 0

/-- Piece `p` runs from corner `p` to corner `p+1` and lies in `[un p, un p + 1]`. -/
def un : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 3
  | _ => 3

/-- The line `λ(X) = pc0 + pc1 X` on each piece, and the weights `a, b` of Lemma 7. -/
noncomputable def pc0 : ℕ → ℝ
  | 0 => 0
  | 1 => a1
  | 2 => fC-sg*pC-2*b2
  | 3 => f1-ta+a3-2*b3
  | 4 => f1-mu+2*a4
  | 5 => f1-ta+2*a5-b5
  | 6 => 1-tb*pA+2*a6-b6
  | 7 => fB-rh*pB-b7
  | 8 => 2*f2
  | _ => 0

noncomputable def pc1 : ℕ → ℝ
  | 0 => ia
  | 1 => ia-a1
  | 2 => sg+b2
  | 3 => ta-a3+b3
  | 4 => mu-a4
  | 5 => ta-a5
  | 6 => tb-a6
  | 7 => rh
  | 8 => 0-h2
  | _ => 0

noncomputable def pa : ℕ → ℝ
  | 0 => 0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | 7 => 0
  | 8 => 0
  | _ => 0

noncomputable def pb : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => b2
  | 3 => b3
  | 4 => 0
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => 0
  | _ => 0

def xE : ℕ → Ex
  | 0 => c 0
  | 1 => c 1
  | 2 => v 1
  | 3 => v 6
  | 4 => c 2
  | 5 => v 4
  | 6 => v 5
  | 7 => v 7
  | 8 => c 3
  | 9 => c 4
  | _ => c 0

def gE : ℕ → Ex
  | 0 => c 0
  | 1 => v 8
  | 2 => c 1
  | 3 => v 18
  | 4 => v 19
  | 5 => v 9
  | 6 => v 13
  | 7 => v 23
  | 8 => v 24
  | 9 => c 0
  | _ => c 0

def l0E : ℕ → Ex
  | 0 => c 0
  | 1 => v 30
  | 2 => v 9-v 25*v 4-c 2*v 32
  | 3 => v 8-v 26+v 34-c 2*v 33
  | 4 => v 8-v 27+c 2*v 35
  | 5 => v 8-v 26+c 2*v 37-v 36
  | 6 => c 1-v 28*v 1+c 2*v 39-v 38
  | 7 => v 18-v 29*v 6-v 40
  | 8 => c 2*v 19
  | _ => c 0

def l1E : ℕ → Ex
  | 0 => v 41
  | 1 => v 41-v 30
  | 2 => v 25+v 32
  | 3 => v 26-v 34+v 33
  | 4 => v 27-v 35
  | 5 => v 26-v 37
  | 6 => v 28-v 39
  | 7 => v 29
  | 8 => c 0-v 42
  | _ => c 0

def aE : ℕ → Ex
  | 0 => c 0
  | 1 => v 30
  | 2 => v 31
  | 3 => v 34
  | 4 => v 35
  | 5 => v 37
  | 6 => v 39
  | 7 => c 0
  | 8 => c 0
  | _ => c 0

def bE : ℕ → Ex
  | 0 => c 0
  | 1 => c 0
  | 2 => v 32
  | 3 => v 33
  | 4 => c 0
  | 5 => v 36
  | 6 => v 38
  | 7 => v 40
  | 8 => c 0
  | _ => c 0

theorem val_0 : val 0 = w := rfl
theorem val_1 : val 1 = pA := rfl
theorem val_2 : val 2 = r := rfl
theorem val_3 : val 3 = pN := rfl
theorem val_4 : val 4 = pC := rfl
theorem val_5 : val 5 = pD := rfl
theorem val_6 : val 6 = pB := rfl
theorem val_7 : val 7 = pE := rfl
theorem val_8 : val 8 = f1 := rfl
theorem val_9 : val 9 = fC := rfl
theorem val_10 : val 10 = dA := rfl
theorem val_11 : val 11 = d4 := rfl
theorem val_12 : val 12 = dC := rfl
theorem val_13 : val 13 = fD := rfl
theorem val_14 : val 14 = aD := rfl
theorem val_15 : val 15 = aA := rfl
theorem val_16 : val 16 = bC := rfl
theorem val_17 : val 17 = bA := rfl
theorem val_18 : val 18 = fB := rfl
theorem val_19 : val 19 = f2 := rfl
theorem val_20 : val 20 = eB := rfl
theorem val_21 : val 21 = e4 := rfl
theorem val_22 : val 22 = eC := rfl
theorem val_23 : val 23 = fE := rfl
theorem val_24 : val 24 = f3 := rfl
theorem val_25 : val 25 = sg := rfl
theorem val_26 : val 26 = ta := rfl
theorem val_27 : val 27 = mu := rfl
theorem val_28 : val 28 = tb := rfl
theorem val_29 : val 29 = rh := rfl
theorem val_30 : val 30 = a1 := rfl
theorem val_31 : val 31 = a2 := rfl
theorem val_32 : val 32 = b2 := rfl
theorem val_33 : val 33 = b3 := rfl
theorem val_34 : val 34 = a3 := rfl
theorem val_35 : val 35 = a4 := rfl
theorem val_36 : val 36 = b5 := rfl
theorem val_37 : val 37 = a5 := rfl
theorem val_38 : val 38 = b6 := rfl
theorem val_39 : val 39 = a6 := rfl
theorem val_40 : val 40 = b7 := rfl
theorem val_41 : val 41 = ia := rfl
theorem val_42 : val 42 = h2 := rfl

local macro "ev" : tactic => `(tactic| simp only [xE, gE, l0E, l1E, aE, bE, nX, nF, pc0, pc1, pa, pb,
  eval_c, eval_v, eval_add, eval_sub, eval_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
  val_0, val_1, val_2, val_3, val_4, val_5, val_6, val_7, val_8, val_9, val_10, val_11, val_12, val_13, val_14, val_15, val_16, val_17, val_18, val_19, val_20, val_21, val_22, val_23, val_24, val_25, val_26, val_27, val_28, val_29, val_30, val_31, val_32, val_33, val_34, val_35, val_36, val_37, val_38, val_39, val_40, val_41, val_42])

theorem xE_eval : ∀ j, (xE j).eval val = nX j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | 9 => by ev
  | _ + 10 => by ev

theorem gE_eval : ∀ j, (gE j).eval val = nF j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | 9 => by ev
  | _ + 10 => by ev

theorem l0E_eval : ∀ j, (l0E j).eval val = pc0 j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | _ + 9 => by ev

theorem l1E_eval : ∀ j, (l1E j).eval val = pc1 j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | _ + 9 => by ev

theorem aE_eval : ∀ j, (aE j).eval val = pa j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | _ + 9 => by ev

theorem bE_eval : ∀ j, (bE j).eval val = pb j
  | 0 => by ev
  | 1 => by ev
  | 2 => by ev
  | 3 => by ev
  | 4 => by ev
  | 5 => by ev
  | 6 => by ev
  | 7 => by ev
  | 8 => by ev
  | _ + 9 => by ev

def payE (i j : ℕ) (x : Ex) : Ex := if j < i then x - c i else if i < j then c j - x else c 0

theorem payE_eval (i j : ℕ) (x : Ex) : (payE i j x).eval val = pay i j (x.eval val) := by
  unfold payE pay
  split_ifs
  · rw [eval_sub, eval_c]
  · rw [eval_sub, eval_c]
  · rw [eval_c, Nat.cast_zero]

/-- Twice the line `ℓ_k`. -/
def wlE (k : ℕ) (x : Ex) : Ex := c (k * (4 - k)) + ((x - c k) * c 3 - (x - c k) * c (2 * k))

theorem wlE_eval {k : ℕ} (hk : k < 4) (x : Ex) :
    (wlE k x).eval val = 2 * wline 4 k (x.eval val) := by
  have h : ((4 - k : ℕ) : ℝ) = 4 - (k : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  simp only [wlE, wline, eval_add, eval_sub, eval_mul, eval_c, Nat.cast_mul, h, Nat.cast_ofNat,
    Int.cast_natCast]
  ring

/-- The room in the constraint for bid `i` on piece `p`, at belief `X` where `φ(X) = f`. For bids
`k-1, k, k+1` this is the room in (D-), (D0), (D+) of Lemma 7. -/
noncomputable def slk (p i : ℕ) (X f : ℝ) : ℝ :=
  f - pc0 p - pc1 p * X - pa p * (pay i (un p - 1) X - pay i (un p) X)
    - pb p * (pay i (un p + 1) X - pay i (un p) X)

/-- `10 (ℓ_k - W - h) + 4 slk`, at corner `j`. -/
def SE (p i j : ℕ) : Ex :=
  c 5 * (wlE (un p) (xE j) - wlE (un j) (xE j) - c 2 * payE i (un p) (xE j))
    + c 4 * (gE j - l0E p - l1E p * xE j - aE p * (payE i (un p - 1) (xE j) - payE i (un p) (xE j))
      - bE p * (payE i (un p + 1) (xE j) - payE i (un p) (xE j)))

theorem un_lt : ∀ j, un j < 4
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | 8 => by decide
  | _ + 9 => by simp only [un]; omega

theorem SE_eval (p i j : ℕ) : (SE p i j).eval val
    = 5 * (2 * wline 4 (un p) (nX j) - 2 * wline 4 (un j) (nX j) - 2 * pay i (un p) (nX j))
      + 4 * slk p i (nX j) (nF j) := by
  simp only [SE, slk, eval_add, eval_sub, eval_mul, eval_c, wlE_eval (un_lt _), payE_eval, xE_eval,
    gE_eval, l0E_eval, l1E_eval, aE_eval, bE_eval, Nat.cast_ofNat]

/-- The ties: (piece, bid, corner). -/
def ties : List (ℕ × ℕ × ℕ) := [
  (0, 1, 2), (1, 0, 0), (1, 1, 2), (1, 2, 6), (2, 0, 0), (2, 1, 2), (2, 2, 5), (2, 2, 6),
  (3, 0, 0), (3, 0, 1), (3, 1, 1), (3, 1, 2), (3, 2, 5), (4, 0, 1), (4, 1, 1), (4, 2, 5),
  (4, 3, 9), (5, 0, 1), (5, 1, 1), (5, 1, 2), (5, 2, 5), (5, 3, 9), (6, 1, 2), (6, 1, 3),
  (6, 2, 5), (6, 3, 9), (7, 0, 3), (7, 0, 4), (7, 1, 3), (7, 1, 4), (7, 2, 4), (7, 2, 5),
  (7, 3, 9), (8, 0, 4), (8, 0, 5), (8, 1, 4), (8, 1, 5), (8, 2, 4), (8, 2, 5), (8, 3, 9)]

theorem check1 : ∀ p < 9, ∀ i < 4, ∀ j < 10,
    (ties.elem (p, i, j) || (SE p i j).nn β 43) = true := by
  decide +kernel

theorem pay_00 (X : ℝ) : pay 0 0 X = 0 := by simp [pay]
theorem pay_01 (X : ℝ) : pay 0 1 X = 1 - X := by simp [pay]
theorem pay_02 (X : ℝ) : pay 0 2 X = 2 - X := by simp [pay]
theorem pay_03 (X : ℝ) : pay 0 3 X = 3 - X := by simp [pay]
theorem pay_04 (X : ℝ) : pay 0 4 X = 4 - X := by simp [pay]
theorem pay_10 (X : ℝ) : pay 1 0 X = X - 1 := by simp [pay]
theorem pay_11 (X : ℝ) : pay 1 1 X = 0 := by simp [pay]
theorem pay_12 (X : ℝ) : pay 1 2 X = 2 - X := by simp [pay]
theorem pay_13 (X : ℝ) : pay 1 3 X = 3 - X := by simp [pay]
theorem pay_14 (X : ℝ) : pay 1 4 X = 4 - X := by simp [pay]
theorem pay_20 (X : ℝ) : pay 2 0 X = X - 2 := by simp [pay]
theorem pay_21 (X : ℝ) : pay 2 1 X = X - 2 := by simp [pay]
theorem pay_22 (X : ℝ) : pay 2 2 X = 0 := by simp [pay]
theorem pay_23 (X : ℝ) : pay 2 3 X = 3 - X := by simp [pay]
theorem pay_24 (X : ℝ) : pay 2 4 X = 4 - X := by simp [pay]
theorem pay_30 (X : ℝ) : pay 3 0 X = X - 3 := by simp [pay]
theorem pay_31 (X : ℝ) : pay 3 1 X = X - 3 := by simp [pay]
theorem pay_32 (X : ℝ) : pay 3 2 X = X - 3 := by simp [pay]
theorem pay_33 (X : ℝ) : pay 3 3 X = 0 := by simp [pay]
theorem pay_34 (X : ℝ) : pay 3 4 X = 4 - X := by simp [pay]

theorem tie_ok (p i j : ℕ) (h : (p, i, j) ∈ ties) : slk p i (nX j) (nF j) = 0 := by
  simp only [ties, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t012
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t100
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t112
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t126
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t200
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t212
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t225
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t226
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t300
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t301
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t311
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t312
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t325
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t401
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t411
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t425
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t439
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t501
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t511
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t512
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t525
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t539
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t612
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t613
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t625
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t639
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t703
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t704
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t713
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t714
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t724
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t725
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t739
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t804
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t805
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t814
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t815
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t824
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t825
  · simp only [slk, un, nX, nF, pc0, pc1, pa, pb, Nat.reduceSub, Nat.reduceAdd,
      pay_00, pay_01, pay_02, pay_03, pay_04, pay_10, pay_11, pay_12, pay_13, pay_14, pay_20, pay_21, pay_22, pay_23, pay_24, pay_30, pay_31, pay_32, pay_33, pay_34]
    linear_combination t839

/-! ### The other checks: order, convexity, the two constants, and the weights -/

def st : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 8
  | _ => 9

/-- Piece `j`, continued as a line, lies below `φ` at corner `i`. -/
def cvE (j i : ℕ) : Ex :=
  gE i * (xE (j + 1) - xE j) - (gE j * (xE (j + 1) - xE j) + (gE (j + 1) - gE j) * (xE i - xE j))

theorem check2' : ∀ k < 4, ∀ j < 9, ∀ i < 10,
    (!(decide (st k ≤ j) && decide (j < st (k + 1)) && decide (st k ≤ i) && decide (i ≤ st (k + 1)))
      || decide (i = j) || decide (i = j + 1) || (cvE j i).nn β 43) = true := by
  decide +kernel

theorem check2 (k : ℕ) (hk : k < 4) (j : ℕ) (hj : j < 9) (i : ℕ) (hi : i < 10) (h1 : st k ≤ j)
    (h2 : j < st (k + 1)) (h3 : st k ≤ i) (h4 : i ≤ st (k + 1)) :
    i = j ∨ i = j + 1 ∨ (cvE j i).nn β 43 = true := by
  have h := check2' k hk j hj i hi
  simp only [h1, h2, h3, h4, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  exact or_assoc.1 h

/-- `2.06 φ - W`, times 200. -/
def upE (p j : ℕ) : Ex := c 412 * gE j - c 100 * wlE (un p) (xE j)

/-- `W - 0.605 r φ - (3/4) min(X, 4 - X)`, times 1000. -/
def startE (p j : ℕ) : Ex := c 500 * wlE (un p) (xE j) - c 605 * (v 2 * gE j)
  - c 750 * (if p < 4 then xE j else c 4 - xE j)

theorem check3 : ∀ p < 9, ((upE p p).nn β 43 && (upE p (p + 1)).nn β 43 &&
    (startE p p).nn β 43 && (startE p (p + 1)).nn β 43 &&
    (aE p).nn β 43 && (bE p).nn β 43 && (c 5 - c 2 * (aE p + bE p)).nn β 43) = true := by
  decide +kernel

end Insider.Four
