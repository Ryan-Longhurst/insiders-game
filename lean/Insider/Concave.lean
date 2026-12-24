/-
`V_n` is concave and Lipschitz, and the maximum in the definition of `T` is attained.
-/
import Insider.Start
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

open Finset

namespace Insider

variable {m : ℕ} {x y : ℝ} {f : ℝ → ℝ}

/-- Mixing two plans, when `f` is concave: the profits `g_j` are averaged exactly, and the
expected value of `f` at the next belief is at least the average. -/
theorem Plan.mix (hf : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) f) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (P : Plan m x) (Q : Plan m y) :
    ∃ R : Plan m (p * x + q * y), (∀ j, R.g j = p * P.g j + q * Q.g j) ∧
      p * ∑ i, P.w i * f (P.X i) + q * ∑ i, Q.w i * f (Q.X i) ≤ ∑ i, R.w i * f (R.X i) := by
  have := fun i => merge hf.neg (mul_nonneg hp (P.w_nonneg i)) (mul_nonneg hq (Q.w_nonneg i))
    (P.X_mem i) (Q.X_mem i)
  choose Z hZ hZe hZc using this
  refine ⟨{ w := fun i => p * P.w i + q * Q.w i, X := Z
            w_nonneg := fun i => add_nonneg (mul_nonneg hp (P.w_nonneg i))
              (mul_nonneg hq (Q.w_nonneg i))
            X_mem := hZ
            w_sum := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, P.w_sum, Q.w_sum]; linarith
            mean := by
              simp_rw [hZe, sum_add_distrib, mul_assoc, ← mul_sum, P.mean, Q.mean] }, ?_, ?_⟩
  · intro j
    rw [Plan.g_eq]
    change ∑ i : Fin m, (p * P.w i + q * Q.w i) * pay i j (Z i) = _
    rw [P.g_eq, Q.g_eq, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 := hZe i
    unfold pay
    split_ifs
    · linear_combination h1
    · linear_combination -h1
    · ring
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hZc i
    simp only [Pi.neg_apply] at this ⊢
    linarith

/-- `T` preserves concavity. -/
theorem T_concave (hm : 0 < m) (hf : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) f) {B : ℝ}
    (hB : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ B) : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) (T m f) := by
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  have n1 : Nonempty (Plan m x) := ⟨Plan.stay hm hx⟩
  have n2 : Nonempty (Plan m y) := ⟨Plan.stay hm hy⟩
  simp only [smul_eq_mul]
  have key : ∀ (P : Plan m x) (Q : Plan m y),
      p * P.value f + q * Q.value f ≤ T m f (p * x + q * y) := by
    intro P Q
    obtain ⟨R, h1, h2⟩ := P.mix hf hp hq hpq Q
    refine le_trans ?_ (R.value_le_T hB)
    have h3 : p * (⨅ j, P.g j) + q * (⨅ j, Q.g j) ≤ ⨅ j, R.g j := R.le_iInf_g fun j => by
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (P.iInf_g_le j) hp)
        (mul_le_mul_of_nonneg_left (Q.iInf_g_le j) hq)
    unfold Plan.value
    linarith
  have h1 : ∀ Q : Plan m y, p * T m f x ≤ T m f (p * x + q * y) - q * Q.value f := by
    intro Q
    unfold T
    rw [Real.mul_iSup_of_nonneg hp]
    exact ciSup_le fun P => by have := key P Q; unfold T at this; linarith
  have h2 : q * T m f y ≤ T m f (p * x + q * y) - p * T m f x := by
    conv_lhs => unfold T
    rw [Real.mul_iSup_of_nonneg hq]
    exact ciSup_le fun Q => by linarith [h1 Q]
  linarith

/-- Each `V_n` is concave on `[0,m]`. -/
theorem V_concave (hm : 0 < m) (n : ℕ) : ConcaveOn ℝ (Set.Icc 0 (m : ℝ)) (V m n) := by
  induction n with
  | zero => exact concaveOn_const _ (convex_Icc _ _)
  | succ n ih => exact T_concave hm ih (V_bdd hm n)

theorem V_zero (hm : 0 < m) (n : ℕ) : V m n 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg m⟩
  have h1 := V_le_W hm n 0 h0
  have h2 := W_int m 0
  simp only [Int.cast_zero, zero_mul, zero_div] at h2
  exact le_antisymm (by linarith) (V_nonneg hm n 0 h0)

theorem V_top (hm : 0 < m) (n : ℕ) : V m n m = 0 := by
  have h0 : (m : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨Nat.cast_nonneg m, le_rfl⟩
  have h1 := V_le_W hm n m h0
  have h2 := W_int m m
  simp only [Int.cast_natCast, sub_self, mul_zero, zero_div] at h2
  exact le_antisymm (by linarith) (V_nonneg hm n m h0)

/-- Each `V_n` has Lipschitz constant `(m-1)/2`. -/
theorem V_lip (hm : 0 < m) (n : ℕ) : LipOn m ((m - 1 : ℝ) / 2) (V m n) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := V_concave hm n
  have b1 : ∀ X ∈ Set.Icc (0 : ℝ) m, V m n X ≤ (m - 1 : ℝ) / 2 * X := fun X hX => by
    have h1 := V_le_W hm n X hX
    have h2 := W_le_wline m 0 X
    unfold wline at h2; push_cast at h2; linarith
  have b2 : ∀ X ∈ Set.Icc (0 : ℝ) m, V m n X ≤ (m - 1 : ℝ) / 2 * (m - X) := fun X hX => by
    have h1 := V_le_W hm n X hX
    have h2 := W_le_wline m (m - 1) X
    unfold wline at h2; push_cast at h2; linarith
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, by linarith⟩
  have hmm : (m : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨by linarith, le_rfl⟩
  have main : ∀ x ∈ Set.Icc (0 : ℝ) m, ∀ y ∈ Set.Icc (0 : ℝ) m, x < y →
      |V m n x - V m n y| ≤ (m - 1 : ℝ) / 2 * |x - y| := by
    intro x hx y hy hxy
    rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 hxy), abs_sub_comm]
    have hd := sub_pos.2 hxy
    refine abs_le.2 ⟨?_, ?_⟩
    · rcases hy.2.eq_or_lt with h | h
      · subst h; rw [V_top hm n]; linarith [b2 x hx]
      · have h1 := hc.slope_anti_adjacent hx hmm hxy h
        rw [V_top hm n, zero_sub] at h1
        have hd' := sub_pos.2 h
        have h2 : -((m - 1 : ℝ) / 2) ≤ -V m n y / (m - y) := by
          rw [le_div_iff₀ hd']; linarith [b2 y hy]
        have h3 := (le_div_iff₀ hd).1 (h2.trans h1)
        linarith
    · rcases hx.1.eq_or_lt with h | h
      · subst h; rw [V_zero hm n]; linarith [b1 y hy]
      · have h1 := hc.slope_anti_adjacent h0m hy h hxy
        rw [V_zero hm n, sub_zero, sub_zero] at h1
        have h2 : V m n x / x ≤ (m - 1 : ℝ) / 2 := by
          rw [div_le_iff₀ h]; exact b1 x hx
        have h3 := (div_le_iff₀ hd).1 (h1.trans h2)
        linarith
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · exact main x hx y hy h
  · subst h; simp
  · rw [abs_sub_comm, abs_sub_comm x y]; exact main y hy x hx h

/-! ### The maximum is attained -/

/-- Clamp to `[0,m]`. -/
noncomputable def clamp (m : ℕ) (X : ℝ) : ℝ := max 0 (min m X)

theorem clamp_mem (X : ℝ) : clamp m X ∈ Set.Icc (0 : ℝ) m :=
  ⟨le_max_left _ _, max_le (Nat.cast_nonneg m) (min_le_left _ _)⟩

theorem clamp_eq {X : ℝ} (hX : X ∈ Set.Icc (0 : ℝ) m) : clamp m X = X := by
  unfold clamp; rw [min_eq_right hX.2, max_eq_right hX.1]

theorem continuous_clamp (hf : ContinuousOn f (Set.Icc 0 (m : ℝ))) :
    Continuous fun X => f (clamp m X) :=
  hf.comp_continuous (by unfold clamp; fun_prop) clamp_mem

theorem continuous_pay (i j : ℕ) : Continuous (pay i j) := by
  unfold pay; split_ifs <;> fun_prop

/-- **The maximum in equation (3) is attained** whenever `f` is continuous on `[0,m]`. -/
theorem T_attained (hm : 0 < m) (hf : ContinuousOn f (Set.Icc 0 (m : ℝ)))
    (hx : x ∈ Set.Icc (0 : ℝ) m) : ∃ P : Plan m x, P.value f = T m f x := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (fun _ => (m : ℝ))) ∩
      ({q | ∑ i, q.1 i = 1} ∩ {q | ∑ i, q.1 i * q.2 i = x})
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  let toPlan : ∀ q ∈ S, Plan m x := fun q hq =>
    { w := q.1, X := q.2, w_nonneg := fun i => hq.1.1.1 i
      X_mem := fun i => ⟨hq.1.2.1 i, hq.1.2.2 i⟩, w_sum := hq.2.1, mean := hq.2.2 }
  let G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun q =>
    (univ.inf' univ_nonempty fun j : Fin m => ∑ i : Fin m, q.1 i * pay i j (q.2 i))
      + ∑ i, q.1 i * f (clamp m (q.2 i))
  have hG : Continuous G := by
    have c1 : ∀ i, Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.1 i := fun i => by fun_prop
    have c2 : ∀ i, Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => q.2 i := fun i => by fun_prop
    have h1 : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        univ.inf' univ_nonempty fun j : Fin m => ∑ i : Fin m, q.1 i * pay i j (q.2 i) :=
      Continuous.finset_inf'_apply univ_nonempty fun j _ => continuous_finsetSum _ fun i _ =>
        (c1 i).mul ((continuous_pay i j).comp (c2 i))
    have h2 : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
        ∑ i, q.1 i * f (clamp m (q.2 i)) := continuous_finsetSum _ fun i _ =>
      (c1 i).mul ((continuous_clamp hf).comp (c2 i))
    exact h1.add h2
  have hval : ∀ P : Plan m x, P.value f = G (P.w, P.X) := by
    intro P
    unfold Plan.value
    simp only [G, inf'_univ_eq_ciInf]
    congr 1
    · exact iInf_congr fun j => P.g_eq j
    · exact sum_congr rfl fun i _ => by rw [clamp_eq (P.X_mem i)]
  have hmem : ∀ P : Plan m x, (P.w, P.X) ∈ S := fun P =>
    ⟨⟨⟨P.w_nonneg, fun i => by
        rw [Pi.one_apply, ← P.w_sum]
        exact single_le_sum (fun i _ => P.w_nonneg i) (mem_univ i)⟩,
      ⟨fun i => (P.X_mem i).1, fun i => (P.X_mem i).2⟩⟩, P.w_sum, P.mean⟩
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn ⟨_, hmem (Plan.stay hm hx)⟩ hG.continuousOn
  have hn : Nonempty (Plan m x) := ⟨Plan.stay hm hx⟩
  have hbd : ∀ P : Plan m x, P.value f ≤ (toPlan q hq).value f := fun P => by
    rw [hval, hval]; exact hmax (hmem P)
  exact ⟨toPlan q hq, le_antisymm (le_ciSup ⟨_, by rintro _ ⟨P, rfl⟩; exact hbd P⟩ _)
    (ciSup_le hbd)⟩

/-- In particular the maximum that defines `V_{n+1}` is attained. -/
theorem V_attained (hm : 0 < m) (n : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) m) :
    ∃ P : Plan m x, P.value (V m n) = V m (n + 1) x :=
  T_attained hm (V_lip hm n).continuousOn hx

/-- **The minimum in Definition 4 is attained** for every `φ ∈ 𝒦`. -/
theorem LAt_attained {k : ℕ} {z : ℝ} {φ : ℝ → ℝ} (hφ : InK m φ) (hk : k < m)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : ∃ Q : LPlan m k z, Q.cost φ = LAt m k φ z := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := Set.Icc 0 1 ∩
    ({q | q.1.1 + q.1.2.1 + q.1.2.2 = 1} ∩
     ({q | -q.1.1 * q.2.1 + q.1.2.1 * q.2.2.1 + q.1.2.2 * (1 + q.2.2.2) = z} ∩
      ({q | q.1.2.2 * (1 + q.2.2.2) ≤ z} ∩ ({q | q.1.1 * q.2.1 ≤ 1 - z} ∩
       ({q | k = 0 → q.1.1 = 0} ∩ {q | k + 1 = m → q.1.2.2 = 0})))))
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · by_cases h : k = 0
      · simp only [h, true_imp_iff]; exact isClosed_eq (by fun_prop) continuous_const
      · simp [h]
    · by_cases h : k + 1 = m
      · simp only [h, true_imp_iff]; exact isClosed_eq (by fun_prop) continuous_const
      · simp [h]
  let G : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun q =>
    q.1.1 * φ (clamp m (k - q.2.1)) + q.1.2.1 * φ (clamp m (k + q.2.2.1))
      + q.1.2.2 * φ (clamp m (k + 1 + q.2.2.2))
  have hG : Continuous G := by
    have hc := continuous_clamp hφ.cont
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact Continuous.mul (by fun_prop) (hc.comp (by fun_prop :
        Continuous fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (k : ℝ) - q.2.1))
    · exact Continuous.mul (by fun_prop) (hc.comp (by fun_prop :
        Continuous fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (k : ℝ) + q.2.2.1))
    · exact Continuous.mul (by fun_prop) (hc.comp (by fun_prop :
        Continuous fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (k : ℝ) + 1 + q.2.2.2))
  let toL : ∀ q ∈ S, LPlan m k z := fun q hq =>
    { A := q.1.1, B := q.1.2.1, C := q.1.2.2, u := q.2.1, s := q.2.2.1, v := q.2.2.2
      A_nonneg := hq.1.1.1.1, B_nonneg := hq.1.1.1.2.1, C_nonneg := hq.1.1.1.2.2
      u_mem := ⟨hq.1.1.2.1, hq.1.2.2.1⟩
      s_mem := ⟨hq.1.1.2.2.1, hq.1.2.2.2.1⟩
      v_mem := ⟨hq.1.1.2.2.2, hq.1.2.2.2.2⟩
      sum := hq.2.1, mean := hq.2.2.1, P1 := hq.2.2.2.1, P2 := hq.2.2.2.2.1
      low := hq.2.2.2.2.2.1, high := hq.2.2.2.2.2.2 }
  let pt : LPlan m k z → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun Q => ((Q.A, Q.B, Q.C), (Q.u, Q.s, Q.v))
  have hmem : ∀ Q, pt Q ∈ S := fun Q => by
    have h1 := Q.sum
    have hA := Q.A_nonneg
    have hB := Q.B_nonneg
    have hC := Q.C_nonneg
    exact ⟨⟨⟨⟨hA, hB, hC⟩, Q.u_mem.1, Q.s_mem.1, Q.v_mem.1⟩,
      ⟨⟨show Q.A ≤ 1 by linarith, show Q.B ≤ 1 by linarith, show Q.C ≤ 1 by linarith⟩,
        Q.u_mem.2, Q.s_mem.2, Q.v_mem.2⟩⟩, Q.sum, Q.mean, Q.P1, Q.P2, Q.low, Q.high⟩
  have hval : ∀ Q : LPlan m k z, Q.cost φ = G (pt Q) := by
    intro Q
    obtain ⟨u0, u1⟩ := Q.u_mem
    obtain ⟨s0, s1⟩ := Q.s_mem
    obtain ⟨v0, v1⟩ := Q.v_mem
    have e1 : Q.A * φ (k - Q.u) = Q.A * φ (clamp m (k - Q.u)) := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [Q.low h]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        rw [clamp_eq ⟨by linarith, by linarith⟩]
    have e2 : φ (k + Q.s) = φ (clamp m (k + Q.s)) := by
      rw [clamp_eq ⟨by linarith, by linarith⟩]
    have e3 : Q.C * φ (k + 1 + Q.v) = Q.C * φ (clamp m (k + 1 + Q.v)) := by
      rcases Nat.lt_or_ge (k + 1) m with h | h
      · have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h
        rw [clamp_eq ⟨by linarith, by linarith⟩]
      · simp [Q.high (by omega)]
    simp only [LPlan.cost, G, pt]
    rw [e1, e2, e3]
  obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn ⟨_, hmem (LPlan.stay hz)⟩ hG.continuousOn
  have hn : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  have hbd : ∀ Q : LPlan m k z, (toL q hq).cost φ ≤ Q.cost φ := fun Q => by
    rw [hval, hval]; exact hmin (hmem Q)
  exact ⟨toL q hq, le_antisymm (le_ciInf hbd) (LAt_le_cost hk hφ.nonneg _)⟩

end Insider
