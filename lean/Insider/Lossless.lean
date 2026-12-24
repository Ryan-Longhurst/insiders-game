/-
Section 3 of the paper: the class `K`, lossless plans, the operator `L`, and Lemma 5.
-/
import Insider.OneRound
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.ContinuousOn

open Finset

namespace Insider

/-- The class `𝒦`: continuous `φ ≥ 0` on `[0,m]` that vanish at `0` and `m` and are convex on each
unit interval `I_k = [k, k+1]`. -/
structure InK (m : ℕ) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Set.Icc 0 m)
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ x
  zero : φ 0 = 0
  top : φ m = 0
  convex : ∀ k : ℕ, k < m → ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) φ

/-- A lossless plan at `x = k + z` (Definition 4): chances `A, B, C` for the bids `k-1, k, k+1`
and beliefs `k - u`, `k + s`, `k + 1 + v` with `u, s, v ∈ [0,1]`, average belief `x`, and the
constraints (P1) and (P2). A bid that does not exist has chance `0`. -/
structure LPlan (m k : ℕ) (z : ℝ) where
  A : ℝ
  B : ℝ
  C : ℝ
  u : ℝ
  s : ℝ
  v : ℝ
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  C_nonneg : 0 ≤ C
  u_mem : u ∈ Set.Icc (0 : ℝ) 1
  s_mem : s ∈ Set.Icc (0 : ℝ) 1
  v_mem : v ∈ Set.Icc (0 : ℝ) 1
  sum : A + B + C = 1
  mean : -A * u + B * s + C * (1 + v) = z
  P1 : C * (1 + v) ≤ z
  P2 : A * u ≤ 1 - z
  low : k = 0 → A = 0
  high : k + 1 = m → C = 0

/-- The expected value of `φ` at the next belief. -/
def LPlan.cost {m k : ℕ} {z : ℝ} (Q : LPlan m k z) (φ : ℝ → ℝ) : ℝ :=
  Q.A * φ (k - Q.u) + Q.B * φ (k + Q.s) + Q.C * φ (k + 1 + Q.v)

/-- `L φ (k + z)`, computed with lossless plans of the interval `I_k`. It is written as an
infimum; `LAt_attained` (in `Insider/Concave.lean`) shows it is a minimum. -/
noncomputable def LAt (m k : ℕ) (φ : ℝ → ℝ) (z : ℝ) : ℝ := ⨅ Q : LPlan m k z, Q.cost φ

variable {m k : ℕ} {z : ℝ}

/-- When `k = 0` there is no bid `k-1`, so `A = 0`, and (P1) and (P2) follow from the other
conditions, as the paper says below Definition 4. -/
theorem P1_P2_of_low {A B C u s v z : ℝ} (hA : A = 0) (hB : 0 ≤ B) (hs : 0 ≤ s) (hz : z ≤ 1)
    (mean : -A * u + B * s + C * (1 + v) = z) : C * (1 + v) ≤ z ∧ A * u ≤ 1 - z := by
  subst hA
  have := mul_nonneg hB hs
  constructor <;> linarith

/-- The same for `k = m-1`, where there is no bid `k+1`, so `C = 0`. -/
theorem P1_P2_of_high {A B C u s v z : ℝ} (hC : C = 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : s ≤ 1)
    (hz : 0 ≤ z) (sum : A + B + C = 1) (mean : -A * u + B * s + C * (1 + v) = z) :
    C * (1 + v) ≤ z ∧ A * u ≤ 1 - z := by
  subst hC
  have := mul_le_mul_of_nonneg_left hs hB
  constructor <;> linarith

/-- Staying put is lossless. -/
def LPlan.stay (hz : z ∈ Set.Icc (0 : ℝ) 1) : LPlan m k z where
  A := 0
  B := 1
  C := 0
  u := 0
  s := z
  v := 0
  A_nonneg := le_rfl
  B_nonneg := zero_le_one
  C_nonneg := le_rfl
  u_mem := by simp
  s_mem := hz
  v_mem := by simp
  sum := by ring
  mean := by ring
  P1 := by simpa using hz.1
  P2 := by simpa using hz.2
  low _ := rfl
  high _ := rfl

/-! ### Three-point sums over the bids -/

/-- Chances `A, B, C` on the bids `k-1, k, k+1`. -/
def three (k : ℕ) (A B C : ℝ) (i : ℕ) : ℝ :=
  if i + 1 = k then A else if i = k then B else if i = k + 1 then C else 0

theorem sum_three (hk : k < m) {A B C : ℝ} (hA : k = 0 → A = 0) (hC : k + 1 = m → C = 0)
    (F : ℕ → ℝ) :
    ∑ i : Fin m, three k A B C i * F i = A * F (k - 1) + B * F k + C * F (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => three k A B C i * F i) m]
  have split : ∀ i, three k A B C i * F i = (if i + 1 = k then A * F (k - 1) else 0)
      + (if i = k then B * F k else 0) + (if i = k + 1 then C * F (k + 1) else 0) := by
    intro i
    unfold three
    by_cases h1 : i + 1 = k
    · have : i = k - 1 := by omega
      have h2 : i ≠ k := by omega
      have h3 : i ≠ k + 1 := by omega
      simp only [h1, h2, h3, ite_true, ite_false]; rw [this]; ring
    · by_cases h2 : i = k
      · subst h2; simp
      · by_cases h3 : i = k + 1
        · subst h3; simp [h1]
        · simp [h1, h2, h3]
  simp_rw [split, sum_add_distrib]
  have e2 : ∑ i ∈ range m, (if i = k then B * F k else 0) = B * F k := by
    rw [sum_ite_eq' (range m) k (fun _ => B * F k)]; simp [hk]
  have e3 : ∑ i ∈ range m, (if i = k + 1 then C * F (k + 1) else 0) = C * F (k + 1) := by
    rw [sum_ite_eq' (range m) (k + 1) (fun _ => C * F (k + 1))]
    by_cases h : k + 1 = m
    · simp [h, hC h]
    · simp [show k + 1 < m by omega]
  have e1 : ∑ i ∈ range m, (if i + 1 = k then A * F (k - 1) else 0) = A * F (k - 1) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h, hA h]
    · have : ∀ i, (i + 1 = k) ↔ (i = k - 1) := fun i => by omega
      simp_rw [this]
      rw [sum_ite_eq' (range m) (k - 1) (fun _ => A * F (k - 1))]
      simp [show k - 1 < m by omega]
  rw [e1, e2, e3]

/-! ### Lemma 5 -/

/-- The belief after each bid of a lossless plan. -/
noncomputable def LPlan.belief (Q : LPlan m k z) (i : ℕ) : ℝ :=
  if i + 1 = k then k - Q.u else if i = k + 1 then k + 1 + Q.v else k + Q.s

/-- A lossless plan is a plan. -/
noncomputable def LPlan.toPlan (Q : LPlan m k z) (hk : k < m) : Plan m (k + z) where
  w i := three k Q.A Q.B Q.C i
  X i := Q.belief i
  w_nonneg i := by
    unfold three
    split_ifs
    exacts [Q.A_nonneg, Q.B_nonneg, Q.C_nonneg, le_rfl]
  X_mem i := by
    have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨u0, u1⟩ := Q.u_mem
    obtain ⟨s0, s1⟩ := Q.s_mem
    obtain ⟨v0, v1⟩ := Q.v_mem
    unfold LPlan.belief
    split_ifs with h1 h2
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      constructor <;> linarith
    · have : (k : ℝ) + 2 ≤ m := by exact_mod_cast (by have := i.2; omega : k + 2 ≤ m)
      constructor <;> linarith
    · constructor <;> linarith
  w_sum := by
    have := sum_three hk Q.low Q.high (B := Q.B) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Q.sum]
  mean := by
    rw [sum_three hk Q.low Q.high (B := Q.B) Q.belief]
    have h2 : Q.belief k = k + Q.s := by simp [LPlan.belief]
    have h3 : Q.belief (k + 1) = k + 1 + Q.v := by
      simp [LPlan.belief, show k + 1 + 1 ≠ k by omega]
    have h1 : Q.A * Q.belief (k - 1) = Q.A * (k - Q.u) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [Q.low h]
      · simp [LPlan.belief, show k - 1 + 1 = k by omega]
    rw [h1, h2, h3]
    linear_combination (k : ℝ) * Q.sum + Q.mean

theorem LPlan.sum_toPlan (Q : LPlan m k z) (hk : k < m) (F : ℕ → ℝ → ℝ) :
    ∑ i, (Q.toPlan hk).w i * F i ((Q.toPlan hk).X i)
      = Q.A * F (k - 1) (k - Q.u) + Q.B * F k (k + Q.s) + Q.C * F (k + 1) (k + 1 + Q.v) := by
  have := sum_three hk Q.low Q.high (B := Q.B) (fun i => F i (Q.belief i))
  simp only [LPlan.toPlan]
  rw [this]
  have h2 : Q.belief k = k + Q.s := by simp [LPlan.belief]
  have h3 : Q.belief (k + 1) = k + 1 + Q.v := by
      simp [LPlan.belief, show k + 1 + 1 ≠ k by omega]
  rw [h2, h3]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [Q.low h]
  · have h1 : Q.belief (k - 1) = k - Q.u := by
      simp [LPlan.belief, show k - 1 + 1 = k by omega]
    rw [h1]

/-- Every bid of the opponent gives the insider at least `g_k = A u + C v`. -/
theorem LPlan.g_ge (Q : LPlan m k z) (hk : k < m) (j : Fin m) :
    Q.A * Q.u + Q.C * Q.v ≤ (Q.toPlan hk).g j := by
  rw [Plan.g_eq, Q.sum_toPlan hk (fun i X => pay i j X)]
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have hsum := Q.sum
  have hmean := Q.mean
  have hP1 := Q.P1
  have hP2 := Q.P2
  have a1 := mul_nonneg Q.A_nonneg (sub_nonneg.2 u1)
  have a2 := mul_nonneg Q.C_nonneg (sub_nonneg.2 v1)
  have a3 := mul_nonneg Q.C_nonneg v0
  have hA := Q.A_nonneg
  have hB := Q.B_nonneg
  have hC := Q.C_nonneg
  obtain ⟨j, hj⟩ := j
  simp only
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · -- no bid below `k`
    have hA0 := Q.low h0
    subst h0
    simp only [hA0, zero_mul, neg_zero, zero_add] at *
    rcases Nat.lt_or_ge j 1 with h | h
    · obtain rfl : j = 0 := by omega
      simp [pay]
    · rcases Nat.lt_or_ge j 2 with h' | h'
      · obtain rfl : j = 1 := by omega
        simp [pay]; linarith
      · have h2 : (2 : ℝ) ≤ j := by exact_mod_cast h'
        have e1 : pay 0 j (0 + Q.s) = j - Q.s := by simp [pay, show 0 < j by omega]
        have e2 : pay 1 j (0 + 1 + Q.v) = j - (1 + Q.v) := by
          simp [pay, show 1 < j by omega, show ¬ j < 1 by omega]
        simp only [Nat.cast_zero, zero_add] at e1 e2 ⊢
        rw [e1, e2]
        have : (j : ℝ) * (Q.B + Q.C) = j := by rw [hsum, mul_one]
        nlinarith
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    have case := lt_trichotomy j i
    rcases case with h | h | h
    · have e1 : pay i j ((i : ℝ) + 1 - Q.u) = 1 - Q.u := by simp [pay, h]; ring
      have e2 : pay (i + 1) j ((i : ℝ) + 1 + Q.s) = Q.s := by
        simp [pay, show j < i + 1 by omega]
      have e3 : pay (i + 1 + 1) j ((i : ℝ) + 1 + 1 + Q.v) = Q.v := by
        simp [pay, show j < i + 1 + 1 by omega]
      rw [e1, e2, e3]; linarith
    · subst h
      have e1 : pay j j ((j : ℝ) + 1 - Q.u) = 0 := by simp [pay]
      have e2 : pay (j + 1) j ((j : ℝ) + 1 + Q.s) = Q.s := by simp [pay]
      have e3 : pay (j + 1 + 1) j ((j : ℝ) + 1 + 1 + Q.v) = Q.v := by
        simp [pay, show j < j + 1 + 1 by omega]
      rw [e1, e2, e3]; linarith
    · rcases Nat.lt_or_ge j (i + 2) with h' | h'
      · obtain rfl : j = i + 1 := by omega
        have e1 : pay i (i + 1) ((i : ℝ) + 1 - Q.u) = Q.u := by simp [pay]
        have e2 : pay (i + 1) (i + 1) ((i : ℝ) + 1 + Q.s) = 0 := by simp [pay]
        have e3 : pay (i + 1 + 1) (i + 1) ((i : ℝ) + 1 + 1 + Q.v) = Q.v := by simp [pay]
        rw [e1, e2, e3]; linarith
      · rcases Nat.lt_or_ge j (i + 3) with h'' | h''
        · obtain rfl : j = i + 2 := by omega
          have e1 : pay i (i + 2) ((i : ℝ) + 1 - Q.u) = 1 + Q.u := by simp [pay]; ring
          have e2 : pay (i + 1) (i + 2) ((i : ℝ) + 1 + Q.s) = 1 - Q.s := by simp [pay]; ring
          have e3 : pay (i + 1 + 1) (i + 2) ((i : ℝ) + 1 + 1 + Q.v) = 0 := by simp [pay]
          rw [e1, e2, e3]; linarith
        · have h3 : (i : ℝ) + 3 ≤ j := by exact_mod_cast h''
          have e1 : pay i j ((i : ℝ) + 1 - Q.u) = j - (i + 1 - Q.u) := by
            simp [pay, show i < j by omega, show ¬ j < i by omega]
          have e2 : pay (i + 1) j ((i : ℝ) + 1 + Q.s) = j - (i + 1 + Q.s) := by
            simp [pay, show i + 1 < j by omega, show ¬ j < i + 1 by omega]
          have e3 : pay (i + 1 + 1) j ((i : ℝ) + 1 + 1 + Q.v) = j - (i + 1 + 1 + Q.v) := by
            simp [pay, show i + 1 + 1 < j by omega, show ¬ j < i + 1 + 1 by omega]
          rw [e1, e2, e3]
          have : ((j : ℝ) - i - 1) * (Q.A + Q.B + Q.C) = j - i - 1 := by rw [hsum, mul_one]
          nlinarith

/-- A lossless plan loses nothing against `W`: it earns `W(x)` minus its cost. -/
theorem LPlan.value_ge (Q : LPlan m k z) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ → ℝ) :
    W m (k + z) - Q.cost φ ≤ (Q.toPlan hk).value (fun X => W m X - φ X) := by
  have hg : Q.A * Q.u + Q.C * Q.v ≤ ⨅ j, (Q.toPlan hk).g j := Plan.le_iInf_g _ (Q.g_ge hk)
  have hs := Q.sum_toPlan hk (fun _ X => W m X - φ X)
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have w0 : W m (k + z) = wline m k (k + z) :=
    W_eq_wline m k (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])
  have w1 : W m (k - Q.u) = wline m (k - 1 : ℤ) (k - Q.u) :=
    W_eq_wline m _ (by push_cast; linarith) (by push_cast; linarith)
  have w2 : W m (k + Q.s) = wline m k (k + Q.s) :=
    W_eq_wline m k (by push_cast; linarith) (by push_cast; linarith)
  have w3 : W m (k + 1 + Q.v) = wline m (k + 1 : ℤ) (k + 1 + Q.v) :=
    W_eq_wline m _ (by push_cast; linarith) (by push_cast; linarith)
  unfold Plan.value LPlan.cost
  rw [hs, w0, w1, w2, w3]
  have key : wline m k (k + z) = (Q.A * Q.u + Q.C * Q.v) + (Q.A * wline m (k - 1 : ℤ) (k - Q.u)
      + Q.B * wline m k (k + Q.s) + Q.C * wline m (k + 1 : ℤ) (k + 1 + Q.v)) := by
    unfold wline; push_cast
    linear_combination (-(k * (m - k) : ℝ) / 2) * Q.sum - ((m - 2 * k - 1 : ℝ) / 2) * Q.mean
  linarith

/-- **Lemma 5**, for one lossless plan: `T(W - φ)(x) ≥ W(x) - cost`. -/
theorem lemma5_plan (Q : LPlan m k z) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) :
    W m (k + z) - Q.cost φ ≤ T m (fun X => W m X - φ X) (k + z) :=
  (Q.value_ge hk hz φ).trans <| (Q.toPlan hk).value_le_T (B := (m : ℝ) * m) fun X hX => by
    linarith [W_le_bound m X hX, hφ X hX]

/-- **Lemma 5.** `T(W - φ) ≥ W - L φ` for every `φ` in `𝒦` (only `φ ≥ 0` is used). -/
theorem lemma5 (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) :
    W m (k + z) - LAt m k φ z ≤ T m (fun X => W m X - φ X) (k + z) := by
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  have : W m (k + z) - T m (fun X => W m X - φ X) (k + z) ≤ LAt m k φ z :=
    le_ciInf fun Q => by linarith [lemma5_plan Q hk hz hφ]
  linarith

end Insider
