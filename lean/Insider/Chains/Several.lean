/-
The remark after Definition 4 of the paper: letting a bid lead to several beliefs in its own
interval does not change `L`. Also tools for building such plans.
-/
import Insider.Chains.Defs
import Insider.Concave
import Insider.Rates

open Finset

namespace Insider

variable {m k : ℕ} {x z : ℝ} {S : Finset ℝ} {φ : ℝ → ℝ}

/-! ### Building plans -/

/-- `f` gives chances to points of `S ∩ I`, with total `A` and with `∑ f(X) X = M`. -/
structure Spread (S : Finset ℝ) (I : Set ℝ) (A M : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ X ∈ S, 0 ≤ f X
  mem : ∀ X ∈ S, f X ≠ 0 → X ∈ I
  sum : ∑ X ∈ S, f X = A
  mean : ∑ X ∈ S, f X * X = M

/-- All of the chance `A` on the point `Y`. -/
noncomputable def bump (A Y : ℝ) (X : ℝ) : ℝ := if X = Y then A else 0

theorem sum_bump {A Y : ℝ} (h : A ≠ 0 → Y ∈ S) (g : ℝ → ℝ) :
    ∑ X ∈ S, bump A Y X * g X = A * g Y := by
  unfold bump
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq' S Y fun X => A * g X]
  by_cases hA : A = 0
  · simp [hA]
  · simp [h hA]

theorem Spread.bump {I : Set ℝ} {A Y : ℝ} (hA : 0 ≤ A) (h : A ≠ 0 → Y ∈ S)
    (hI : A ≠ 0 → Y ∈ I) : Spread S I A (A * Y) (bump A Y) where
  nonneg X _ := by unfold Insider.bump; split_ifs <;> simp [hA]
  mem X _ hX := by
    unfold Insider.bump at hX
    split_ifs at hX with e
    · rw [e]; exact hI hX
    · exact absurd rfl hX
  sum := by simpa using sum_bump h fun _ => 1
  mean := sum_bump h fun X => X

theorem Spread.add {I : Set ℝ} {A B M N : ℝ} {f g : ℝ → ℝ} (hf : Spread S I A M f)
    (hg : Spread S I B N g) : Spread S I (A + B) (M + N) (fun X => f X + g X) where
  nonneg X hX := add_nonneg (hf.nonneg X hX) (hg.nonneg X hX)
  mem X hX h := by
    by_cases h1 : f X = 0
    · refine hg.mem X hX fun h2 => h ?_
      simp [h1, h2]
    · exact hf.mem X hX h1
  sum := by rw [sum_add_distrib, hf.sum, hg.sum]
  mean := by simp_rw [add_mul]; rw [sum_add_distrib, hf.mean, hg.mean]

theorem Spread.eq_zero {I : Set ℝ} {A M : ℝ} {f : ℝ → ℝ} (hf : Spread S I A M f) (hA : A = 0) :
    ∀ X ∈ S, f X = 0 :=
  (sum_eq_zero_iff_of_nonneg hf.nonneg).1 (hf.sum.trans hA)

/-- A plan from the chances of each of the three bids. -/
noncomputable def SPlan.ofSpreads {A B C MA MB MC : ℝ} {a b c : ℝ → ℝ} (hk : k < m)
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) (ha : Spread S (Set.Icc ((k : ℝ) - 1) k) A MA a)
    (hb : Spread S (Set.Icc (k : ℝ) (k + 1)) B MB b)
    (hc : Spread S (Set.Icc ((k : ℝ) + 1) (k + 2)) C MC c)
    (sum : A + B + C = 1) (mean : MA + MB + MC = x) (P1 : MC - k * C ≤ x - k)
    (P2 : k * A - MA ≤ 1 - (x - k)) (low : k = 0 → A = 0) (high : k + 1 = m → C = 0) :
    SPlan m k x S where
  a := a
  b := b
  c := c
  k_lt := hk
  x_mem := hx
  a_nonneg := ha.nonneg
  b_nonneg := hb.nonneg
  c_nonneg := hc.nonneg
  a_mem := ha.mem
  b_mem := hb.mem
  c_mem := hc.mem
  sum := by rw [sum_add_distrib, sum_add_distrib, ha.sum, hb.sum, hc.sum, sum]
  mean := by
    simp_rw [add_mul]
    rw [sum_add_distrib, sum_add_distrib, ha.mean, hb.mean, hc.mean, mean]
  P1 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hc.sum, hc.mean, mul_comm C]; exact P1
  P2 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ha.sum, ha.mean, mul_comm A]; exact P2
  low := fun h => ha.eq_zero (low h)
  high := fun h => hc.eq_zero (high h)

theorem SPlan.cost_eq (Q : SPlan m k x S) (φ : ℝ → ℝ) :
    Q.cost φ = ∑ X ∈ S, Q.a X * φ X + ∑ X ∈ S, Q.b X * φ X + ∑ X ∈ S, Q.c X * φ X := by
  unfold SPlan.cost SPlan.w
  simp_rw [add_mul]
  rw [sum_add_distrib, sum_add_distrib]

theorem SPlan.w_nonneg (Q : SPlan m k x S) {X : ℝ} (hX : X ∈ S) : 0 ≤ Q.w X :=
  add_nonneg (add_nonneg (Q.a_nonneg X hX) (Q.b_nonneg X hX)) (Q.c_nonneg X hX)

/-- A plan with one belief per bid. -/
noncomputable def SPlan.ofThree {A B C XA XB XC : ℝ} (hk : k < m)
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (sA : A ≠ 0 → XA ∈ S) (sB : B ≠ 0 → XB ∈ S) (sC : C ≠ 0 → XC ∈ S)
    (iA : A ≠ 0 → XA ∈ Set.Icc ((k : ℝ) - 1) k) (iB : B ≠ 0 → XB ∈ Set.Icc (k : ℝ) (k + 1))
    (iC : C ≠ 0 → XC ∈ Set.Icc ((k : ℝ) + 1) (k + 2))
    (sum : A + B + C = 1) (mean : A * XA + B * XB + C * XC = x) (P1 : C * (XC - k) ≤ x - k)
    (P2 : A * (k - XA) ≤ 1 - (x - k)) (low : k = 0 → A = 0) (high : k + 1 = m → C = 0) :
    SPlan m k x S :=
  SPlan.ofSpreads hk hx (Spread.bump hA sA iA) (Spread.bump hB sB iB) (Spread.bump hC sC iC)
    sum mean (by linarith) (by linarith) low high

theorem SPlan.cost_ofThree {A B C XA XB XC : ℝ} (hk : k < m)
    (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (sA : A ≠ 0 → XA ∈ S) (sB : B ≠ 0 → XB ∈ S) (sC : C ≠ 0 → XC ∈ S)
    (iA : A ≠ 0 → XA ∈ Set.Icc ((k : ℝ) - 1) k) (iB : B ≠ 0 → XB ∈ Set.Icc (k : ℝ) (k + 1))
    (iC : C ≠ 0 → XC ∈ Set.Icc ((k : ℝ) + 1) (k + 2))
    (sum : A + B + C = 1) (mean : A * XA + B * XB + C * XC = x) (P1 : C * (XC - k) ≤ x - k)
    (P2 : A * (k - XA) ≤ 1 - (x - k)) (low : k = 0 → A = 0) (high : k + 1 = m → C = 0) :
    (SPlan.ofThree hk hx hA hB hC sA sB sC iA iB iC sum mean P1 P2 low high).cost φ
      = A * φ XA + B * φ XB + C * φ XC := by
  rw [SPlan.cost_eq]
  exact congrArg₂ _ (congrArg₂ _ (sum_bump sA φ) (sum_bump sB φ)) (sum_bump sC φ)

/-! ### Joining the beliefs of one bid -/

theorem merge_sum {f w : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f) (hI : I.Nonempty)
    (S : Finset ℝ) (h0 : ∀ X ∈ S, 0 ≤ w X) (hw : ∀ X ∈ S, w X ≠ 0 → X ∈ I) :
    ∃ Z ∈ I, (∑ X ∈ S, w X) * Z = ∑ X ∈ S, w X * X ∧
      (∑ X ∈ S, w X) * f Z ≤ ∑ X ∈ S, w X * f X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Z, hZ⟩ := hI
    exact ⟨Z, hZ, by simp, by simp⟩
  | insert X S hX ih =>
    obtain ⟨Z, hZ, e1, e2⟩ := ih (fun Y hY => h0 Y (mem_insert_of_mem hY))
      fun Y hY => hw Y (mem_insert_of_mem hY)
    simp_rw [sum_insert hX]
    by_cases hX0 : w X = 0
    · exact ⟨Z, hZ, by rw [hX0]; linarith, by rw [hX0]; linarith⟩
    · obtain ⟨Y, hY, e3, e4⟩ := merge hf (h0 X (mem_insert_self _ _))
        (sum_nonneg fun Y hY => h0 Y (mem_insert_of_mem hY)) (hw X (mem_insert_self _ _) hX0) hZ
      exact ⟨Y, hY, by linarith, by linarith⟩

theorem zero_sums {w : ℝ → ℝ} (h : ∀ X ∈ S, w X = 0) (g : ℝ → ℝ) : ∑ X ∈ S, w X * g X = 0 :=
  sum_eq_zero fun X hX => by rw [h X hX, zero_mul]

/-- Replace all beliefs of one bid by their average. The plan stays lossless and, by convexity, the
cost does not rise. -/
theorem SPlan.exists_LPlan (hφ : InK m φ) (Q : SPlan m k x S) (hx : x = k + z) :
    ∃ R : LPlan m k z, R.cost φ ≤ Q.cost φ := by
  have hk := Q.k_lt
  obtain ⟨Z₁, hZ₁, a1, a2⟩ : ∃ Z ∈ Set.Icc ((k : ℝ) - 1) k,
      (∑ X ∈ S, Q.a X) * Z = ∑ X ∈ S, Q.a X * X ∧
      (∑ X ∈ S, Q.a X) * φ Z ≤ ∑ X ∈ S, Q.a X * φ X := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have h1 := Q.low h0
      refine ⟨k, ⟨by linarith, le_rfl⟩, ?_, ?_⟩ <;>
        rw [sum_eq_zero h1, zero_sums h1, zero_mul]
    · exact merge_sum (hφ.convex_down hk h0) ⟨k, by linarith, le_rfl⟩ S Q.a_nonneg Q.a_mem
  obtain ⟨Z₂, hZ₂, b1, b2⟩ := merge_sum (hφ.convex k hk) ⟨k, le_rfl, by linarith⟩ S Q.b_nonneg
    Q.b_mem
  obtain ⟨Z₃, hZ₃, c1, c2⟩ : ∃ Z ∈ Set.Icc ((k : ℝ) + 1) (k + 1 + 1),
      (∑ X ∈ S, Q.c X) * Z = ∑ X ∈ S, Q.c X * X ∧
      (∑ X ∈ S, Q.c X) * φ Z ≤ ∑ X ∈ S, Q.c X * φ X := by
    by_cases h0 : k + 1 = m
    · have h1 := Q.high h0
      refine ⟨k + 1, ⟨le_rfl, by linarith⟩, ?_, ?_⟩ <;>
        rw [sum_eq_zero h1, zero_sums h1, zero_mul]
    · refine merge_sum (hφ.convex_up (by omega)) ⟨k + 1, le_rfl, by linarith⟩ S Q.c_nonneg
        fun X hX h => ?_
      have := Q.c_mem X hX h
      exact ⟨this.1, by linarith [this.2]⟩
  have hsum := Q.sum
  have hmean := Q.mean
  have hP1 := Q.P1
  have hP2 := Q.P2
  rw [sum_add_distrib, sum_add_distrib] at hsum
  simp_rw [add_mul] at hmean
  rw [sum_add_distrib, sum_add_distrib] at hmean
  simp_rw [mul_sub] at hP1 hP2
  rw [sum_sub_distrib, ← sum_mul] at hP1 hP2
  have hA := sum_nonneg Q.a_nonneg
  have hB := sum_nonneg Q.b_nonneg
  have hC := sum_nonneg Q.c_nonneg
  have hlow : k = 0 → ∑ X ∈ S, Q.a X = 0 := fun h => sum_eq_zero (Q.low h)
  have hhigh : k + 1 = m → ∑ X ∈ S, Q.c X = 0 := fun h => sum_eq_zero (Q.high h)
  rw [Q.cost_eq]
  generalize ∑ X ∈ S, Q.a X = A at *
  generalize ∑ X ∈ S, Q.b X = B at *
  generalize ∑ X ∈ S, Q.c X = C at *
  refine ⟨{ A := A, B := B, C := C, u := k - Z₁, s := Z₂ - k, v := Z₃ - (k + 1)
            A_nonneg := hA, B_nonneg := hB, C_nonneg := hC
            u_mem := ⟨by linarith [hZ₁.2], by linarith [hZ₁.1]⟩
            s_mem := ⟨by linarith [hZ₂.1], by linarith [hZ₂.2]⟩
            v_mem := ⟨by linarith [hZ₃.1], by linarith [hZ₃.2]⟩
            sum := hsum
            mean := by linear_combination a1 + b1 + c1 + hmean + hx - (k : ℝ) * hsum
            P1 := by
              have e : C * (1 + (Z₃ - (k + 1))) = C * Z₃ - C * k := by ring
              rw [e, c1]; linarith
            P2 := by rw [mul_sub, a1]; linarith
            low := hlow
            high := hhigh }, ?_⟩
  unfold LPlan.cost
  simp only
  rw [show (k : ℝ) - (k - Z₁) = Z₁ by ring, show (k : ℝ) + (Z₂ - k) = Z₂ by ring,
    show (k : ℝ) + 1 + (Z₃ - (k + 1)) = Z₃ by ring]
  linarith

theorem SPlan.LAt_le (hφ : InK m φ) (Q : SPlan m k x S) (hx : x = k + z) :
    LAt m k φ z ≤ Q.cost φ := by
  obtain ⟨R, hR⟩ := Q.exists_LPlan hφ hx
  exact (LAt_le_cost Q.k_lt hφ.nonneg R).trans hR

/-- A plan of Definition 4 is a plan of this kind, with the same cost. -/
theorem LPlan.exists_SPlan (Q : LPlan m k z) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (φ : ℝ → ℝ) : ∃ (S : Finset ℝ) (R : SPlan m k (k + z) S), R.cost φ = Q.cost φ := by
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  exact ⟨{(k : ℝ) - Q.u, (k : ℝ) + Q.s, (k : ℝ) + 1 + Q.v}, _,
    SPlan.cost_ofThree (A := Q.A) (B := Q.B) (C := Q.C) hk
      ⟨by linarith [hz.1], by linarith [hz.2]⟩ Q.A_nonneg Q.B_nonneg Q.C_nonneg
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ => ⟨by linarith, by linarith⟩) (fun _ => ⟨by linarith, by linarith⟩)
      (fun _ => ⟨by linarith, by linarith⟩) Q.sum
      (by linear_combination (k : ℝ) * Q.sum + Q.mean)
      (by linarith [Q.P1]) (by linarith [Q.P2]) Q.low Q.high⟩

/-- **The remark after Definition 4.** `L φ (k + z)` is also the minimum over the lossless plans in
which a bid may lead to several beliefs in its own interval. -/
theorem several_beliefs (hφ : InK m φ) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast {t : ℝ | ∃ (S : Finset ℝ) (Q : SPlan m k (k + z) S), t = Q.cost φ} (LAt m k φ z) := by
  constructor
  · obtain ⟨Q, hQ⟩ := LAt_attained hφ hk hz
    obtain ⟨S, R, hR⟩ := Q.exists_SPlan hk hz φ
    exact ⟨S, R, by rw [hR, hQ]⟩
  · rintro t ⟨S, Q, rfl⟩
    exact Q.LAt_le hφ rfl

end Insider
