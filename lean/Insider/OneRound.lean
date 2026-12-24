/-
Lemma 3 of the paper, boundedness and monotonicity of `T`, and `V_n ≤ W`.
-/
import Insider.Game
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Finset

namespace Insider

variable {m : ℕ} {x : ℝ}

/-- Distance from `X` to the unit interval `I_i = [i, i+1]`. -/
noncomputable def distI (i : ℤ) (X : ℝ) : ℝ := max (max (i - X) (X - (i + 1))) 0

theorem distI_nonneg (i : ℤ) (X : ℝ) : 0 ≤ distI i X := le_max_right _ _

/-- `distI` is the usual distance to the set `[i, i+1]`. -/
theorem distI_eq_infDist (i : ℤ) (X : ℝ) :
    distI i X = Metric.infDist X (Set.Icc (i : ℝ) (i + 1)) := by
  have hne : (Set.Icc (i : ℝ) (i + 1)).Nonempty := ⟨(i : ℝ), le_rfl, by linarith⟩
  apply le_antisymm
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [Real.dist_eq]
    rw [distI]
    refine max_le (max_le ?_ ?_) (abs_nonneg _)
    · linarith [neg_abs_le (X - y), hy.1]
    · linarith [le_abs_self (X - y), hy.2]
  · rcases le_total X i with h | h
    · refine (Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.2 (by linarith))).trans ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    · rcases le_total X (i + 1) with h' | h'
      · rw [Metric.infDist_zero_of_mem (Set.mem_Icc.2 ⟨h, h'⟩)]; exact distI_nonneg _ _
      · refine (Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.2 (by linarith))).trans ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact le_trans (le_max_right _ _) (le_max_left _ _)

theorem distI_le {i : ℤ} {X d : ℝ} (h1 : (i : ℝ) - X ≤ d) (h2 : X - (i + 1) ≤ d) (h3 : 0 ≤ d) :
    distI i X ≤ d := max_le (max_le h1 h2) h3

theorem wline_sub (m : ℕ) (k j : ℤ) (X : ℝ) :
    wline m k X - wline m j X = ((k : ℝ) - j) * ((k + j + 1) / 2 - X) := by
  unfold wline; ring

/-- The function `D = ℓ_k - W` of Lemma 3. -/
noncomputable def D (m k : ℕ) (X : ℝ) : ℝ := wline m k X - W m X

theorem D_ge (m k : ℕ) (j : ℤ) (X : ℝ) : ((k : ℝ) - j) * ((k + j + 1) / 2 - X) ≤ D m k X := by
  have h1 := W_le_wline m j X
  have h2 := wline_sub m k j X
  push_cast at h2
  unfold D; linarith

theorem D_ge' (m k : ℕ) (X : ℝ) :
    0 ≤ D m k X ∧ X - (k + 1) ≤ D m k X ∧ (k : ℝ) - X ≤ D m k X ∧
      2 * X - 2 * k - 3 ≤ D m k X ∧ 2 * k - 1 - 2 * X ≤ D m k X := by
  have h0 := D_ge m k k X
  have h1 := D_ge m k (k + 1) X
  have h2 := D_ge m k (k - 1) X
  have h3 := D_ge m k (k + 2) X
  have h4 := D_ge m k (k - 2) X
  push_cast at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Lemma 3(a)**, bid `k`. -/
theorem lemma3a_mid (m k : ℕ) (X : ℝ) : distI k X ≤ D m k X - pay k k X := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := D_ge' m k X
  simp only [pay, lt_irrefl, ite_false]
  apply distI_le <;> push_cast <;> linarith

/-- **Lemma 3(a)**, bid `k+1`. -/
theorem lemma3a_up (m k : ℕ) (X : ℝ) :
    distI (k + 1 : ℕ) X ≤ D m k X - pay (k + 1) k X := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := D_ge' m k X
  simp only [pay, Nat.lt_succ_self, ite_true]
  apply distI_le <;> push_cast <;> linarith

/-- **Lemma 3(a)**, bid `k-1`. Here `k = i + 1`. -/
theorem lemma3a_down (m i : ℕ) (X : ℝ) :
    distI i X ≤ D m (i + 1) X - pay i (i + 1) X := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := D_ge' m (i + 1) X
  simp only [pay, Nat.lt_succ_self, ite_true, (Nat.lt_succ_self i).not_gt, ite_false]
  push_cast at *
  apply distI_le <;> push_cast <;> linarith

/-- The equality in **Lemma 3(a)**: for `i ∈ {k-1, k, k+1}` the difference is `0` on `I_i`. -/
theorem lemma3a_eq (m k i : ℕ) (h1 : k ≤ i + 1) (h2 : i ≤ k + 1) {X : ℝ}
    (hX1 : (i : ℝ) ≤ X) (hX2 : X ≤ i + 1) : D m k X - pay i k X = 0 := by
  have hW : W m X = wline m i X := W_eq_wline m i (by simpa using hX1) (by simpa using hX2)
  have hs := wline_sub m k i X
  push_cast at hs
  rw [D, hW, hs]
  unfold pay
  rcases lt_trichotomy i k with h | h | h
  · obtain rfl : k = i + 1 := by omega
    simp only [h, h.not_gt, ite_true, ite_false]; push_cast; ring
  · subst h; simp
  · obtain rfl : i = k + 1 := by omega
    simp only [h, ite_true]; push_cast; ring

/-- **Lemma 3(b)**: bids `i ≤ k-2`. Here `k = i' + 1` and `i < i'`. -/
theorem lemma3b (m i i' : ℕ) (hi : i < i') (X : ℝ) :
    distI i' X ≤ D m (i' + 1) X - pay i (i' + 1) X := by
  have h := lemma3a_down m i' X
  have e : pay i (i' + 1) X = pay i' (i' + 1) X := by
    have h1 : i < i' + 1 := by omega
    simp [pay, h1, h1.not_gt]
  rwa [e]

/-- **Lemma 3(c)**: bids `i ≥ k+2`. -/
theorem lemma3c (m k i : ℕ) (hi : k + 2 ≤ i) (X : ℝ) :
    1 + distI (k + 1 : ℕ) X ≤ D m k X - pay i k X := by
  have h := lemma3a_up m k X
  have h1 : k < i := by omega
  have h2 : ((k : ℝ) + 2) ≤ i := by exact_mod_cast hi
  simp only [pay, Nat.lt_succ_self, h1, ite_true] at h ⊢
  push_cast at h ⊢
  linarith

/-- The pure bid `k` proves the line `ℓ_k`: `h^{e_k}_i + W ≤ ℓ_k`. -/
theorem pay_add_W_le (m i k : ℕ) (X : ℝ) : pay i k X + W m X ≤ wline m k X := by
  have key : 0 ≤ D m k X - pay i k X := by
    rcases lt_trichotomy i k with h | h | h
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact (distI_nonneg _ _).trans (lemma3b m i k' h' X)
      · subst h'; exact (distI_nonneg _ _).trans (lemma3a_down m i X)
    · subst h; exact (distI_nonneg _ _).trans (lemma3a_mid m i X)
    · rcases Nat.lt_or_ge (k + 1) i with h' | h'
      · linarith [distI_nonneg (k + 1 : ℕ) X, lemma3c m k i h' X]
      · obtain rfl : i = k + 1 := by omega
        exact (distI_nonneg _ _).trans (lemma3a_up m k X)
  unfold D at key; linarith

/-! ### Boundedness and monotonicity of `T` -/

theorem pay_le {i j : ℕ} (hj : j < m) {X : ℝ} (hX : X ∈ Set.Icc (0 : ℝ) m) :
    pay i j X ≤ m := by
  have h1 : (j : ℝ) ≤ m := by exact_mod_cast hj.le
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold pay
  split_ifs <;> linarith [hX.1, hX.2]

theorem Plan.value_le (P : Plan m x) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ B) : P.value f ≤ m + B := by
  have hj := P.iInf_g_le ⟨0, P.pos⟩
  have h1 : P.g ⟨0, P.pos⟩ ≤ m := by
    rw [P.g_eq]
    calc _ ≤ ∑ i, P.w i * (m : ℝ) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pay_le P.pos (P.X_mem i)) (P.w_nonneg i)
      _ = m := by rw [← sum_mul, P.w_sum, one_mul]
  have h2 : ∑ i, P.w i * f (P.X i) ≤ B := by
    calc _ ≤ ∑ i, P.w i * B :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf _ (P.X_mem i)) (P.w_nonneg i)
      _ = B := by rw [← sum_mul, P.w_sum, one_mul]
  unfold Plan.value; linarith

theorem bddAbove_value {f : ℝ → ℝ} {B : ℝ} (hf : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ B) :
    BddAbove (Set.range fun P : Plan m x => P.value f) :=
  ⟨m + B, by rintro _ ⟨P, rfl⟩; exact P.value_le hf⟩

theorem Plan.value_le_T (P : Plan m x) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ B) : P.value f ≤ T m f x :=
  le_ciSup (bddAbove_value hf) P

theorem Plan.value_mono (P : Plan m x) {f g : ℝ → ℝ}
    (hfg : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ g X) : P.value f ≤ P.value g :=
  add_le_add le_rfl <| sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hfg _ (P.X_mem i)) (P.w_nonneg i)

/-- `T` is monotone. (The upper bound on `g` only says that the maximum is finite.) -/
theorem T_mono {f g : ℝ → ℝ} {B : ℝ} (hg : ∀ X ∈ Set.Icc (0 : ℝ) m, g X ≤ B)
    (hfg : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ g X) (hm : 0 < m) (hx : x ∈ Set.Icc (0 : ℝ) m) :
    T m f x ≤ T m g x :=
  have : Nonempty (Plan m x) := ⟨Plan.stay hm hx⟩
  ciSup_le fun P => (P.value_mono hfg).trans (P.value_le_T hg)

theorem wline_affine (m : ℕ) (k : ℤ) (X : ℝ) :
    wline m k X = wline m k 0 + ((m - 2 * k - 1 : ℝ) / 2) * X := by unfold wline; ring

/-- Every belief lies in some `I_k` with `k < m`. -/
theorem exists_unit (hm : 0 < m) (hx : x ∈ Set.Icc (0 : ℝ) m) :
    ∃ k : ℕ, k < m ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  rcases hx.2.lt_or_eq with h | h
  · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).2 h, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
  · refine ⟨m - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hm, h] <;> push_cast <;> linarith

theorem W_nonneg (hx : x ∈ Set.Icc (0 : ℝ) m) : 0 ≤ W m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    have := W_int 0 0; simp at this; simp [this]
  · obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
    rw [W_eq_wline m k (by simpa using h1) (by simpa using h2)]
    have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold wline; push_cast
    have e : (k * (m - k) : ℝ) / 2 + (x - k) * ((m - 2 * k - 1 : ℝ) / 2)
        = (k * (m - k) * (k + 1 - x) + (k + 1) * (m - k - 1) * (x - k)) / 2 := by ring
    rw [e]
    have a1 : 0 ≤ (k : ℝ) * (m - k) * (k + 1 - x) :=
      mul_nonneg (mul_nonneg hk0 (by linarith)) (by linarith)
    have a2 : 0 ≤ ((k : ℝ) + 1) * (m - k - 1) * (x - k) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

/-- `W` is bounded above. -/
theorem W_le_bound (m : ℕ) : ∀ X ∈ Set.Icc (0 : ℝ) m, W m X ≤ (m : ℝ) * m := by
  intro X hX
  have := W_le_wline m 0 X
  unfold wline at this; push_cast at this
  nlinarith [hX.1, hX.2, W_nonneg hX]

/-- `T W ≤ W`: the consequence of Lemmas 2 and 3 stated after Lemma 3. -/
theorem T_le_W (hm : 0 < m) {f : ℝ → ℝ} (hf : ∀ X ∈ Set.Icc (0 : ℝ) m, f X ≤ W m X)
    (hx : x ∈ Set.Icc (0 : ℝ) m) : T m f x ≤ W m x := by
  obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
  rw [W_eq_wline m k (by simpa using h1) (by simpa using h2), wline_affine]
  refine lemma2 hm (y := fun j => if j = ⟨k, hk⟩ then 1 else 0)
    (fun j => by split_ifs <;> norm_num) (by simp) (fun i X hX => ?_) hx
  rw [h_pure, ← wline_affine]
  linarith [pay_add_W_le m i k X, hf X hX]

theorem TW_le_W (hm : 0 < m) (hx : x ∈ Set.Icc (0 : ℝ) m) : T m (W m) x ≤ W m x :=
  T_le_W hm (fun _ _ => le_rfl) hx

/-- `V_n ≤ W` for all `n`. -/
theorem V_le_W (hm : 0 < m) (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) m, V m n x ≤ W m x := by
  induction n with
  | zero => exact fun x hx => W_nonneg hx
  | succ n ih => exact fun x hx => T_le_W hm ih hx

theorem V_bdd (hm : 0 < m) (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) m, V m n x ≤ (m : ℝ) * m :=
  fun x hx => (V_le_W hm n x hx).trans (W_le_bound m x hx)

/-- `V_n ≥ 0`. -/
theorem V_nonneg (hm : 0 < m) (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) m, 0 ≤ V m n x := by
  induction n with
  | zero => exact fun x _ => le_rfl
  | succ n ih =>
    intro x hx
    obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
    refine le_trans ?_ ((Plan.stayAt ⟨k, hk⟩ hx).value_le_T (V_bdd hm n))
    refine add_nonneg (Plan.le_iInf_g _ fun j => ?_) ?_
    · rw [Plan.g_eq]
      refine sum_nonneg fun i _ => ?_
      simp only [Plan.stayAt]
      split_ifs with h
      · subst h
        rw [one_mul]
        unfold pay
        split_ifs with h3 h4
        · simpa using h1
        · have : (k : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h4
          linarith
        · exact le_rfl
      · simp
    · exact sum_nonneg fun i _ => mul_nonneg (Plan.w_nonneg _ i) (ih _ (Plan.X_mem _ i))

end Insider
