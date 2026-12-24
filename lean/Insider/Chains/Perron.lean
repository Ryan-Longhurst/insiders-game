/-
The top eigenvalue of a finite matrix with entries `≥ 0` (Perron and Frobenius), proved from
compactness only.

* `topEig_spec`: the largest modulus of a complex eigenvalue is itself an eigenvalue, with an
  eigenvector `≥ 0`.
* `le_topEig`: if `t y ≤ A y` for some `y ≥ 0`, `y ≠ 0`, then `t ≤ topEig A`.
* `topEig_le`: if `A ψ ≤ β ψ` for some `ψ > 0`, then `topEig A ≤ β`.
-/
import Insider.Chains.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open Finset

namespace Insider

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ}

/-- `A y`, written as a sum. -/
def act (A : Matrix n n ℝ) (y : n → ℝ) (i : n) : ℝ := ∑ j, A i j * y j

theorem act_mono (hA : ∀ i j, 0 ≤ A i j) {y y' : n → ℝ} (h : ∀ j, y j ≤ y' j) (i : n) :
    act A y i ≤ act A y' i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j)

theorem act_nonneg (hA : ∀ i j, 0 ≤ A i j) {y : n → ℝ} (h : ∀ j, 0 ≤ y j) (i : n) :
    0 ≤ act A y i :=
  sum_nonneg fun j _ => mul_nonneg (hA i j) (h j)

theorem act_div (y : n → ℝ) (S : ℝ) (i : n) : act A (fun j => y j / S) i = act A y i / S := by
  unfold act
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  show A i j * (y j / S) = A i j * y j * S⁻¹
  ring

theorem continuous_act (A : Matrix n n ℝ) (i : n) :
    Continuous fun p : ℝ × (n → ℝ) => act A p.2 i := by
  unfold act
  fun_prop

/-- Vectors with entries `≥ 0` and sum `1`. -/
def simplex (n : Type*) [Fintype n] : Set (n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}

theorem isCompact_simplex : IsCompact (simplex n) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : n → ℝ)) (b := 1)) ?_ ?_
  · refine IsClosed.inter (s₁ := {y : n → ℝ | ∀ i, 0 ≤ y i})
      (s₂ := {y : n → ℝ | ∑ i, y i = 1}) ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · refine fun y hy => ⟨fun i => hy.1 i, fun i => ?_⟩
    rw [Pi.one_apply, ← hy.2]
    exact single_le_sum (fun i _ => hy.1 i) (mem_univ i)

/-- The sum of all entries. -/
def total' (A : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j

theorem le_total' (hA : ∀ i j, 0 ≤ A i j) {t : ℝ} {y : n → ℝ} (hy : y ∈ simplex n)
    (h : ∀ i, t * y i ≤ act A y i) : t ≤ total' A := by
  have h1 : ∀ j, y j ≤ 1 := fun j => by
    rw [← hy.2]; exact single_le_sum (fun i _ => hy.1 i) (mem_univ j)
  calc t = ∑ i, t * y i := by rw [← mul_sum, hy.2, mul_one]
    _ ≤ ∑ i, act A y i := sum_le_sum fun i _ => h i
    _ ≤ total' A := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left (h1 j) (hA i j)
        rwa [mul_one] at this

theorem exists_pos_of_ne {y : n → ℝ} (h0 : ∀ i, 0 ≤ y i) (hy : y ≠ 0) : ∃ i, 0 < y i := by
  by_contra! h
  exact hy (funext fun i => le_antisymm (h i) (h0 i))

theorem ne_zero_of_simplex {y : n → ℝ} (hy : y ∈ simplex n) : y ≠ 0 := by
  rintro rfl
  have := hy.2
  simp at this

theorem normalise {y : n → ℝ} (h0 : ∀ i, 0 ≤ y i) (hy : y ≠ 0) :
    0 < ∑ i, y i ∧ (fun i => y i / ∑ j, y j) ∈ simplex n := by
  obtain ⟨i, hi⟩ := exists_pos_of_ne h0 hy
  have hS : 0 < ∑ i, y i := sum_pos' (fun i _ => h0 i) ⟨i, mem_univ i, hi⟩
  refine ⟨hS, fun i => div_nonneg (h0 i) hS.le, ?_⟩
  show ∑ i, y i / ∑ j, y j = 1
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, mul_inv_cancel₀ hS.ne']

/-- Among the numbers `s` with `s w ≤ A w` for some `w ≥ 0`, `w ≠ 0`, there is a largest. -/
theorem exists_max_sub [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    ∃ s, 0 ≤ s ∧ ∃ w ∈ simplex n, (∀ i, s * w i ≤ act A w i) ∧
      ∀ (t : ℝ) (y : n → ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → (∀ i, t * y i ≤ act A y i) → t ≤ s := by
  classical
  have hK : IsCompact ((Set.Icc 0 (total' A) ×ˢ simplex n) ∩
      {p : ℝ × (n → ℝ) | ∀ i, p.1 * p.2 i ≤ act A p.2 i}) := by
    refine (isCompact_Icc.prod (isCompact_simplex (n := n))).inter_right ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (continuous_act A i)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hw₀ : (Pi.single i₀ 1 : n → ℝ) ∈ simplex n := ⟨fun i => by by_cases h : i = i₀ <;> simp [h], by simp⟩
  have hT : 0 ≤ total' A := sum_nonneg fun i _ => sum_nonneg fun j _ => hA i j
  obtain ⟨⟨s, w⟩, ⟨⟨hs, hw⟩, hsw⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, Pi.single i₀ 1), ⟨⟨le_rfl, hT⟩, hw₀⟩, fun i => by
      simpa using act_nonneg hA hw₀.1 i⟩ continuous_fst.continuousOn
  refine ⟨s, hs.1, w, hw, hsw, fun t y h0 hy h => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact ht.trans hs.1
  · obtain ⟨hS, hy1⟩ := normalise h0 hy
    have h1 : ∀ i, t * (y i / ∑ j, y j) ≤ act A (fun j => y j / ∑ j, y j) i := fun i => by
      rw [act_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h i) hS.le
    exact isMaxOn_iff.1 hmax (t, fun i => y i / ∑ j, y j) ⟨⟨⟨ht, le_total' hA hy1 h1⟩, hy1⟩, h1⟩

/-- If all entries are positive, the largest `s` belongs to an eigenvector. -/
theorem eig_of_pos (hA : ∀ i j, 0 < A i j) {s : ℝ} {w : n → ℝ} (hw : w ∈ simplex n)
    (hsw : ∀ i, s * w i ≤ act A w i)
    (hmax : ∀ (t : ℝ) (y : n → ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → (∀ i, t * y i ≤ act A y i) → t ≤ s)
    (i : n) : act A w i = s * w i := by
  by_contra hcon
  have hlt : 0 < act A w i - s * w i := sub_pos.2 (lt_of_le_of_ne (hsw i) (Ne.symm hcon))
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_ne hw.1 (ne_zero_of_simplex hw)
  obtain ⟨y, hy⟩ : ∃ y : n → ℝ, y = act A w := ⟨_, rfl⟩
  have y0 : ∀ k, 0 < y k := fun k => by
    rw [hy]
    exact sum_pos' (fun j _ => mul_nonneg (hA k j).le (hw.1 j))
      ⟨j₀, mem_univ _, mul_pos (hA k j₀) hj₀⟩
  have hd : ∀ k, 0 < act A y k - s * y k := fun k => by
    have e : act A y k - s * y k = ∑ j, A k j * (y j - s * w j) := by
      have e1 : y k = ∑ j, A k j * w j := by rw [hy]; rfl
      rw [e1, mul_sum]
      unfold act
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine sum_pos' (fun j _ => mul_nonneg (hA k j).le ?_) ⟨i, mem_univ _, mul_pos (hA k i) ?_⟩
    · rw [hy]; exact sub_nonneg.2 (hsw j)
    · rw [hy]; exact hlt
  obtain ⟨i₁, -, h₁⟩ := exists_min_image univ (fun k => (act A y k - s * y k) / y k)
    ⟨i, mem_univ _⟩
  have hδ : 0 < (act A y i₁ - s * y i₁) / y i₁ := div_pos (hd i₁) (y0 i₁)
  have := hmax (s + (act A y i₁ - s * y i₁) / y i₁) y (fun k => (y0 k).le)
    (fun h => by have := y0 i; rw [h] at this; exact lt_irrefl _ this) fun k => by
      have h2 := h₁ k (mem_univ _)
      rw [le_div_iff₀ (y0 k)] at h2
      linarith
  linarith

/-- **Perron and Frobenius**, the part we need. -/
theorem exists_perron [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    ∃ ρ, 0 ≤ ρ ∧ (∃ w : n → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ ∀ i, act A w i = ρ * w i) ∧
      ∀ (t : ℝ) (y : n → ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → (∀ i, t * y i ≤ act A y i) → t ≤ ρ := by
  obtain ⟨r, hr, w₀, hw₀, hsub, hmax⟩ := exists_max_sub hA
  -- add `ε` to every entry
  have pert : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s w, s ∈ Set.Icc r (total' (Matrix.of fun i j => A i j + 1))
      ∧ w ∈ simplex n ∧ ∀ i, act A w i - s * w i = -ε := by
    intro ε h0 h1
    obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℝ, B = Matrix.of fun i j => A i j + ε := ⟨_, rfl⟩
    have Bij : ∀ i j, B i j = A i j + ε := fun i j => by rw [hB]; rfl
    have B0 : ∀ i j, 0 < B i j := fun i j => by rw [Bij]; linarith [hA i j]
    have Bact : ∀ y ∈ simplex n, ∀ i, act B y i = act A y i + ε := fun y hy i => by
      have : act B y i = act A y i + ε * ∑ j, y j := by
        unfold act
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [Bij]; ring
      rw [this, hy.2, mul_one]
    obtain ⟨s, -, w, hw, hsw, hs⟩ := exists_max_sub fun i j => (B0 i j).le
    have he := eig_of_pos B0 hw hsw hs
    refine ⟨s, w, ⟨?_, ?_⟩, hw, fun i => ?_⟩
    · refine hs r w₀ hw₀.1 (ne_zero_of_simplex hw₀) fun i => ?_
      rw [Bact _ hw₀]; linarith [hsub i]
    · refine (le_total' (fun i j => (B0 i j).le) hw hsw).trans ?_
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [Bij, Matrix.of_apply]; linarith
    · have := he i
      rw [Bact _ hw] at this; linarith
  -- the smallest defect over a compact set is `0`
  have hK := (isCompact_Icc (a := r) (b := total' (Matrix.of fun i j => A i j + 1))).prod
    (isCompact_simplex (n := n))
  obtain ⟨s₁, w₁, hs₁, hw₁, -⟩ := pert 1 one_pos le_rfl
  have hcont : Continuous fun p : ℝ × (n → ℝ) => ∑ i, |act A p.2 i - p.1 * p.2 i| :=
    continuous_finsetSum _ fun i _ => ((continuous_act A i).sub (by fun_prop)).abs
  obtain ⟨⟨s, w⟩, ⟨hs, hw⟩, hmin⟩ := hK.exists_isMinOn ⟨(s₁, w₁), hs₁, hw₁⟩ hcont.continuousOn
  have hN : (0 : ℝ) < Fintype.card n + 1 := by positivity
  have hzero : ∑ i, |act A w i - s * w i| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s', w', hs', hw', h'⟩ := pert (min 1 (ε / (Fintype.card n + 1)))
      (lt_min one_pos (div_pos hε hN)) (min_le_left _ _)
    have h1 := isMinOn_iff.1 hmin (s', w') ⟨hs', hw'⟩
    simp only at h1
    have h2 : ∑ i, |act A w' i - s' * w' i|
        = Fintype.card n * min 1 (ε / (Fintype.card n + 1)) := by
      rw [sum_congr rfl fun i _ => by
        rw [h' i, abs_neg, abs_of_pos (lt_min one_pos (div_pos hε hN))]]
      simp
    have h3 : (Fintype.card n : ℝ) * min 1 (ε / (Fintype.card n + 1)) ≤ ε := by
      have h4 : (Fintype.card n + 1 : ℝ) * (ε / (Fintype.card n + 1)) = ε := by field_simp
      have h5 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (Fintype.card n + 1 : ℝ))) hN.le
      have h6 : (0 : ℝ) < min 1 (ε / (Fintype.card n + 1)) := lt_min one_pos (div_pos hε hN)
      linarith
    linarith
  have heq : ∀ i, act A w i = s * w i := fun i => by
    have h1 : |act A w i - s * w i| ≤ ∑ i, |act A w i - s * w i| :=
      single_le_sum (f := fun i => |act A w i - s * w i|) (fun i _ => abs_nonneg _) (mem_univ i)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (h1.trans hzero))
  exact ⟨s, hr.trans hs.1, ⟨w, hw.1, ne_zero_of_simplex hw, heq⟩,
    fun t y h0 hy h => (hmax t y h0 hy h).trans hs.1⟩

/-- The spectral radius of a matrix with entries `≥ 0` is itself an eigenvalue, with an eigenvector
`≥ 0`, and no other eigenvalue has a larger modulus. -/
theorem topEig_spec [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ topEig A ∧ IsEig A (topEig A : ℂ) ∧ (∀ μ : ℂ, IsEig A μ → ‖μ‖ ≤ topEig A) ∧
      (∃ w : n → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ ∀ i, ∑ j, A i j * w j = topEig A * w i) ∧
      ∀ (t : ℝ) (y : n → ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → (∀ i, t * y i ≤ ∑ j, A i j * y j) →
        t ≤ topEig A := by
  obtain ⟨ρ, h0, ⟨w, w0, wne, hw⟩, hmax⟩ := exists_perron hA
  have eig : IsEig A (ρ : ℂ) := by
    refine ⟨fun i => (w i : ℂ), fun h => wne (funext fun i => ?_), fun i => ?_⟩
    · exact Complex.ofReal_eq_zero.1 (congrFun h i)
    · have := congrArg Complex.ofRealHom (hw i)
      rw [act, map_sum] at this
      simpa using this
  have upper : ∀ μ : ℂ, IsEig A μ → ‖μ‖ ≤ ρ := by
    rintro μ ⟨v, hv, he⟩
    refine hmax ‖μ‖ (fun i => ‖v i‖) (fun i => norm_nonneg _) (fun h => hv (funext fun i => ?_))
      fun i => ?_
    · exact norm_eq_zero.1 (congrFun h i)
    · rw [← Complex.norm_mul, ← he i]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
  have key : topEig A = ρ := by
    refine IsGreatest.csSup_eq ⟨⟨ρ, eig, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg h0]
    · rintro t ⟨μ, hμ, rfl⟩
      exact upper μ hμ
  rw [key]
  exact ⟨h0, eig, upper, ⟨w, w0, wne, hw⟩, hmax⟩

/-- If `t y ≤ A y` with `y ≥ 0`, `y ≠ 0`, then the top eigenvalue is at least `t`. -/
theorem le_topEig [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) {t : ℝ} {y : n → ℝ} (h0 : ∀ i, 0 ≤ y i)
    (hy : y ≠ 0) (h : ∀ i, t * y i ≤ ∑ j, A i j * y j) : t ≤ topEig A :=
  (topEig_spec hA).2.2.2.2 t y h0 hy h

/-- If `A ψ ≤ β ψ` with `ψ > 0`, then the top eigenvalue is at most `β`. -/
theorem topEig_le [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) {β : ℝ} {ψ : n → ℝ} (h0 : ∀ i, 0 < ψ i)
    (h : ∀ i, ∑ j, A i j * ψ j ≤ β * ψ i) : topEig A ≤ β := by
  obtain ⟨-, -, -, ⟨w, w0, wne, hw⟩, -⟩ := topEig_spec hA
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_ne w0 wne
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun k => w k / ψ k) ⟨j₀, mem_univ _⟩
  have hT : 0 < w i / ψ i := (div_pos hj₀ (h0 j₀)).trans_le (hi j₀ (mem_univ _))
  have wi : w i = w i / ψ i * ψ i := (div_mul_cancel₀ _ (h0 i).ne').symm
  have wpos : 0 < w i := by rw [wi]; exact mul_pos hT (h0 i)
  refine le_of_mul_le_mul_right ?_ wpos
  rw [← hw i]
  calc ∑ j, A i j * w j ≤ ∑ j, w i / ψ i * (A i j * ψ j) := sum_le_sum fun j _ => by
        have h1 := (div_le_iff₀ (h0 j)).1 (hi j (mem_univ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (hA i j)
        linarith
    _ = w i / ψ i * ∑ j, A i j * ψ j := by rw [mul_sum]
    _ ≤ w i / ψ i * (β * ψ i) := mul_le_mul_of_nonneg_left (h i) hT.le
    _ = β * w i := by rw [mul_left_comm, ← wi]

end Insider
