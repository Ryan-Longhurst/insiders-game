/-
**Theorem 13**: `L` has an eigenfunction. The proof does not use Schauder's theorem.

For `s > 0` let `φ_0 = 0` and `s φ_{n+1} = L φ_n + e`. This sequence increases. If it is bounded,
its limit solves `s φ = L φ + e`. Let `r` be the infimum of the `s` for which there is a solution.
The solutions for `s` near `r` cannot stay bounded, because a bounded solution for `s` can be
turned into one for a slightly smaller `s`. So after division by their size they converge to a
solution of `r φ = L φ`.
-/
import Insider.Contact
import Insider.Supersolution
import Insider.Start

open Finset Filter Topology

namespace Insider

variable {m : ℕ} {φ ψ : ℝ → ℝ} {s : ℝ}

theorem InK.exists_bound (hφ : InK m φ) : ∃ M : ℝ, ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.cont
  exact ⟨M, fun X hX => (le_abs_self _).trans (hM X hX)⟩

theorem InK.smul (hφ : InK m φ) {c : ℝ} (hc : 0 ≤ c) : InK m fun X => c * φ X :=
  ⟨continuousOn_const.mul hφ.cont, fun x hx => mul_nonneg hc (hφ.nonneg x hx),
    by simp [hφ.zero], by simp [hφ.top], fun k hk => (hφ.convex k hk).smul hc⟩

theorem unit_mem {k : ℕ} (hk : k < m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (k : ℝ) + z ∈ Set.Icc (0 : ℝ) m := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  exact ⟨add_nonneg (Nat.cast_nonneg k) hz.1, by linarith [hz.2]⟩

theorem exists_kz (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    ∃ k < m, ∃ z ∈ Set.Icc (0 : ℝ) 1, x = k + z := by
  obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
  exact ⟨k, hk, x - k, ⟨by linarith, by linarith⟩, by ring⟩

/-- `s φ = L φ + e` has a solution in `𝒦`. -/
def Good (m : ℕ) (s : ℝ) : Prop := 0 < s ∧ ∃ φ, InK m φ ∧ Step m s 1 φ φ

/-! ### The iteration -/

/-- `φ_0 = 0` and `s φ_{n+1} = L φ_n + e`. -/
noncomputable def iter (m : ℕ) (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => (L m (iter m s n) x + trap m x) / s

theorem iter_step (hs : 0 < s) {n : ℕ} (h : InK m (iter m s n)) :
    Step m s 1 (iter m s n) (iter m s (n + 1)) := by
  intro k hk z hz
  simp only [iter]
  rw [L_eq h hk hz]
  field_simp

/-- If `L ψ + e ≤ s ψ` for some bounded `ψ ≥ 0`, there is a solution. -/
theorem good_of_super (hm : 2 ≤ m) (hs : 0 < s) {M : ℝ}
    (h0 : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ ψ X) (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, ψ X ≤ M)
    (h : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k ψ z + trap m (k + z) ≤ s * ψ (k + z)) :
    Good m s := by
  have hm0 : 0 < m := by omega
  have z0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg m⟩
  have hM0 : 0 ≤ M := (h0 0 z0).trans (hM 0 z0)
  have main : ∀ n, Tame m M s (iter m s n) ∧ ∀ X ∈ Set.Icc (0 : ℝ) m, iter m s n X ≤ ψ X := by
    intro n
    induction n with
    | zero => exact ⟨Tame.zero hM0 hs, h0⟩
    | succ n ih =>
      have hst := iter_step hs ih.1.inK
      have hle : ∀ X ∈ Set.Icc (0 : ℝ) m, iter m s (n + 1) X ≤ ψ X := by
        intro X hX
        obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz hm0 hX
        refine le_of_mul_le_mul_left ?_ hs
        rw [hst k hk z hz, one_mul]
        exact (add_le_add (LAt_mono hk ih.1.inK.nonneg ih.2 hz) le_rfl).trans (h k hk z hz)
      exact ⟨ih.1.step hm hst hs le_rfl zero_le_one le_rfl fun X hX => (hle X hX).trans (hM X hX),
        hle⟩
  have mono : ∀ n, ∀ X ∈ Set.Icc (0 : ℝ) m, iter m s n X ≤ iter m s (n + 1) X := by
    intro n
    induction n with
    | zero => exact fun X hX => (main 1).1.inK.nonneg X hX
    | succ n ih =>
      intro X hX
      obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz hm0 hX
      refine le_of_mul_le_mul_left ?_ hs
      rw [iter_step hs (main n).1.inK k hk z hz, iter_step hs (main (n + 1)).1.inK k hk z hz]
      exact add_le_add (LAt_mono hk (main n).1.inK.nonneg ih hz) le_rfl
  obtain ⟨φ, hK, -, -, hU⟩ := exists_limit (hyperfilter ℕ) (φ := iter m s)
    (fun n => (main n).1.inK) (fun n => (main n).1.le) (Lam_nonneg hM0 hs)
    fun n => (main n).1.lip hs
  refine ⟨hs, φ, hK, Step.limit (fun n => iter_step hs (main n).1.inK) hU (fun n => (main n).1.inK)
    hK (fun X hX => ?_) tendsto_const_nhds tendsto_const_nhds⟩
  have h1 := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => mono n X hX)
    ⟨M, by rintro _ ⟨n, rfl⟩; exact (main n).1.le X hX⟩
  have h2 := tendsto_nhds_unique (hU.at hX) (h1.mono_left Nat.hyperfilter_le_atTop)
  rw [h2]
  exact ((tendsto_add_atTop_iff_nat 1).2 h1).mono_left Nat.hyperfilter_le_atTop

/-! ### Bounds for the admissible `s` -/

theorem Good.lower (hm : 3 ≤ m) (h : Good m s) : 1 / 4 < s := by
  obtain ⟨-, φ, hK, hst⟩ := h
  have hm0 : 0 < m := by omega
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∀ X ∈ Set.Icc (0 : ℝ) m, 4 * (n : ℝ) * trap m X ≤ φ X := by
    intro n
    induction n with
    | zero => intro X hX; simpa using hK.nonneg X hX
    | succ n ih =>
      intro X hX
      have hφ := hK.nonneg X hX
      obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz hm0 hX
      have hn : (0 : ℝ) ≤ 4 * n := by positivity
      have h1 := LAt_mono hk (φ := fun X => 4 * (n : ℝ) * trap m X)
        (fun X hX => mul_nonneg hn (trap_nonneg hX)) ih hz
      rw [LAt_smul _ hn] at h1
      have h2 := mul_le_mul_of_nonneg_left (trap_super hm hk hz) hn
      have h3 := hst k hk z hz
      have h4 := mul_le_mul_of_nonneg_right hcon hφ
      push_cast
      linarith
  obtain ⟨M, hM⟩ := hK.exists_bound
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨zero_le_one, by linarith⟩
  have h1 := key n 1 h1m
  have h2 : 1 ≤ trap m 1 := le_trap le_rfl le_rfl (by linarith)
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  linarith [hM 1 h1m]

theorem cos_nonneg_of_three (hm : 3 ≤ m) : 0 ≤ Real.cos (Real.pi / m) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have : 0 ≤ Real.pi / m := div_nonneg hpi.le (by linarith)
    linarith
  · exact div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)

theorem good_above (hm : 3 ≤ m) (hs : Real.cos (Real.pi / m) < s) : Good m s := by
  have hm0 : 0 < m := by omega
  obtain ⟨C, hC, hCσ⟩ := trap_le_sig (m := m) (by omega)
  have hd := sub_pos.2 hs
  have hC' : 0 < C / (s - Real.cos (Real.pi / m)) := div_pos hC hd
  have hK := (sig_inK hm0).smul hC'.le
  obtain ⟨M, hM⟩ := hK.exists_bound
  refine good_of_super (by omega) ((cos_nonneg_of_three hm).trans_lt hs) hK.nonneg hM
    fun k hk z hz => ?_
  rw [LAt_smul _ hC'.le]
  have h1 := mul_le_mul_of_nonneg_left (L_sig_le hm0 hk hz) hC'.le
  have h2 := hCσ _ (unit_mem hk hz)
  have h3 : C / (s - Real.cos (Real.pi / m)) * (s - Real.cos (Real.pi / m)) = C :=
    div_mul_cancel₀ _ hd.ne'
  have h4 : C * sig m (k + z) = C / (s - Real.cos (Real.pi / m)) *
    (s - Real.cos (Real.pi / m)) * sig m (k + z) := by rw [h3]
  linarith

/-! ### The size of a function in `𝒦` -/

/-- The sum of the values at the whole numbers. It is at least the maximum. -/
noncomputable def size (m : ℕ) (φ : ℝ → ℝ) : ℝ := ∑ j ∈ range m, φ (j : ℝ)

theorem InK.le_size (hφ : InK m φ) (hm : 0 < m) : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ size m φ := by
  have nat_mem : ∀ j ≤ m, (j : ℝ) ∈ Set.Icc (0 : ℝ) m := fun j hj =>
    ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩
  have nn : ∀ j ∈ range m, 0 ≤ φ (j : ℝ) := fun j hj =>
    hφ.nonneg _ (nat_mem j (mem_range.1 hj).le)
  have at_nat : ∀ j ≤ m, φ (j : ℝ) ≤ size m φ := by
    intro j hj
    rcases hj.lt_or_eq with h | h
    · exact single_le_sum nn (mem_range.2 h)
    · rw [h, hφ.top]; exact sum_nonneg nn
  intro X hX
  obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz hm hX
  have m1 : (k : ℝ) ∈ Set.Icc (k : ℝ) (k + 1) := ⟨le_rfl, by linarith⟩
  have m2 : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) (k + 1) := ⟨by linarith, le_rfl⟩
  have h1 := (hφ.convex k hk).2 m1 m2 (by linarith [hz.2] : 0 ≤ 1 - z) hz.1 (by ring)
  simp only [smul_eq_mul] at h1
  rw [show (1 - z) * (k : ℝ) + z * (k + 1) = k + z by ring] at h1
  have h2 := at_nat k hk.le
  have h3 := at_nat (k + 1) hk
  push_cast at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith [hz.2] : 0 ≤ 1 - z)
  have h5 := mul_le_mul_of_nonneg_left h3 hz.1
  linarith

/-! ### Solutions grow without bound near the infimum -/

/-- The infimum of the admissible `s`. It turns out to be the rate `r_m`. -/
noncomputable def rInf (m : ℕ) : ℝ := sInf {s | Good m s}

theorem good_bdd (hm : 3 ≤ m) : BddBelow {s | Good m s} := ⟨1 / 4, fun _ h => (Good.lower hm h).le⟩

theorem good_nonempty (hm : 3 ≤ m) : {s | Good m s}.Nonempty :=
  ⟨Real.cos (Real.pi / m) + 1, good_above hm (by linarith)⟩

theorem large_near (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) (M₀ : ℝ) :
    ∃ s φ, rInf m ≤ s ∧ s < rInf m + ε ∧ 1 / 4 < s ∧ InK m φ ∧ Step m s 1 φ φ ∧
      M₀ ≤ size m φ := by
  have hm0 : 0 < m := by omega
  by_contra hcon
  push Not at hcon
  -- otherwise all these solutions have a common Lipschitz constant
  set M := max M₀ 0 with hMdef
  set Λ := Lam m M (1 / 4) with hΛdef
  have hΛ : 0 ≤ Λ := Lam_nonneg (le_max_right _ _) (by norm_num)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hΛm : 0 ≤ Λ * m := mul_nonneg hΛ hm'.le
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 2 * δ * (Λ * m) ≤ 1 := by
    refine ⟨1 / (2 * (Λ * m) + 8), one_div_pos.2 (by linarith), ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt (good_nonempty hm)
    (lt_add_of_pos_right (rInf m) (lt_min hε hδ))
  have hrs : rInf m ≤ s := csInf_le (good_bdd hm) hs
  have hs4 := Good.lower hm hs
  obtain ⟨-, φ, hK, hst⟩ := hs
  have hsize := hcon s φ hrs (hslt.trans_le (by linarith [min_le_left ε δ])) hs4 hK hst
  have hφM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M := fun X hX =>
    (hK.le_size hm0 X hX).trans (hsize.le.trans (le_max_left _ _))
  have hL := (Tame.of_fixed hK hφM hst (by norm_num : (0 : ℝ) < 1 / 4) hs4.le zero_le_one
    le_rfl).lip (by norm_num)
  have hφe : ∀ X ∈ Set.Icc (0 : ℝ) m, 2 * δ * φ X ≤ trap m X := by
    intro X hX
    have h1 := le_min_of_lip hK hL hX
    have h2 := mul_le_mul_of_nonneg_left (min_le_trap hm0 hX) hΛ
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : 0 ≤ 2 * δ)
    have h4 := mul_le_mul_of_nonneg_right hδ2 (trap_nonneg hX)
    linarith
  -- so `2 φ` shows that a smaller `s` is admissible
  have hK2 := hK.smul (c := 2) (by norm_num)
  obtain ⟨M', hM'⟩ := hK2.exists_bound
  have hgood : Good m (s - δ) := good_of_super (by omega) (by linarith) hK2.nonneg hM'
    fun k hk z hz => by
      rw [LAt_smul _ (by norm_num)]
      have h1 := hst k hk z hz
      have h2 := hφe _ (unit_mem hk hz)
      linarith
  have h1 : rInf m ≤ s - δ := csInf_le (good_bdd hm) hgood
  linarith [min_le_right ε δ]

/-! ### The eigenfunction -/

/-- `r` and `φ` as in Theorem 13: `φ` is a Lipschitz member of `𝒦`, positive on `(0,m)`, with
non-zero slopes at `0` and at `m`, and `L φ = r φ`. -/
structure Eigen (m : ℕ) (r : ℝ) (φ : ℝ → ℝ) : Prop where
  inK : InK m φ
  lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ LipOn m Λ φ
  eq : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k φ z = r * φ (k + z)
  pos : ∀ x : ℝ, 0 < x → x < m → 0 < φ x
  slope_zero : ∃ a > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, a * x ≤ φ x
  slope_top : ∃ a > 0, ∀ x ∈ Set.Icc ((m : ℝ) - 1) m, a * (m - x) ≤ φ x

theorem rInf_ge (hm : 3 ≤ m) : 1 / 4 ≤ rInf m :=
  le_csInf (good_nonempty hm) fun _ h => (Good.lower hm h).le

theorem rInf_le (hm : 3 ≤ m) : rInf m ≤ Real.cos (Real.pi / m) :=
  le_of_forall_pos_le_add fun _ hε =>
    csInf_le (good_bdd hm) (good_above hm (lt_add_of_pos_right _ hε))

theorem cos_lt_one_of_three (hm : 3 ≤ m) : Real.cos (Real.pi / m) < 1 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h0 : 0 < Real.pi / m := div_pos hpi (by linarith)
  have h1 : Real.pi / m ≤ Real.pi := div_le_self hpi.le (by linarith)
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  rwa [Real.cos_zero] at this

/-- **Theorem 13.** -/
theorem theorem13 (hm : 3 ≤ m) : ∃ φ, Eigen m (rInf m) φ := by
  have hm0 : 0 < m := by omega
  have hγ := sub_pos.2 (cos_lt_one_of_three hm)
  have hε : ∀ i : ℕ, 0 < min (1 / ((i : ℝ) + 1)) (1 - Real.cos (Real.pi / m)) := fun i =>
    lt_min (by positivity) hγ
  choose s φ h1 h2 h3 hK hst hsz using fun i : ℕ => large_near hm (hε i) ((i : ℝ) + 1)
  have hN : ∀ i, 0 < size m (φ i) := fun i => lt_of_lt_of_le (by positivity) (hsz i)
  -- divide by the size
  let η : ℕ → ℝ := fun i => 1 / size m (φ i)
  let ψ : ℕ → ℝ → ℝ := fun i X => η i * φ i X
  have hη0 : ∀ i, 0 < η i := fun i => one_div_pos.2 (hN i)
  have hη1 : ∀ i, η i ≤ 1 / ((i : ℝ) + 1) := fun i =>
    one_div_le_one_div_of_le (by positivity) (hsz i)
  have hη2 : ∀ i, η i ≤ 1 := fun i => (hη1 i).trans <| by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hψK : ∀ i, InK m (ψ i) := fun i => (hK i).smul (hη0 i).le
  have hψ1 : ∀ i, ∀ X ∈ Set.Icc (0 : ℝ) m, ψ i X ≤ 1 := fun i X hX => by
    have := mul_le_mul_of_nonneg_left ((hK i).le_size hm0 X hX) (hη0 i).le
    rwa [show η i * size m (φ i) = 1 from one_div_mul_cancel (hN i).ne'] at this
  have hψs : ∀ i, Step m (s i) (η i) (ψ i) (ψ i) := fun i k hk z hz => by
    change s i * (η i * φ i (k + z)) = LAt m k (fun X => η i * φ i X) z + _
    rw [LAt_smul _ (hη0 i).le]
    linear_combination η i * hst i k hk z hz
  have hψL : ∀ i, LipOn m (Lam m 1 (1 / 4)) (ψ i) := fun i =>
    (Tame.of_fixed (hψK i) (hψ1 i) (hψs i) (by norm_num) (h3 i).le (hη0 i).le (hη2 i)).lip
      (by norm_num)
  have hΛ : 0 ≤ Lam m 1 (1 / 4) := Lam_nonneg zero_le_one (by norm_num)
  have hchords : ∀ i, ∃ p q t, Chords m (ψ i) p q t := fun i => by
    refine exists_chords (hψK i) fun k hk z hz x0 xm => ?_
    have e1 := hψs i k hk z hz
    have e2 := mul_pos (hη0 i) (trap_pos x0 xm)
    have e3 := (hψK i).nonneg _ (unit_mem hk hz)
    have e4 : s i ≤ 1 := by
      linarith [h2 i, min_le_right (1 / ((i : ℝ) + 1)) (1 - Real.cos (Real.pi / m)), rInf_le hm]
    have e5 := mul_le_mul_of_nonneg_right e4 e3
    linarith
  -- the limit
  obtain ⟨χ, hχK, hχL, -, hU⟩ := exists_limit (hyperfilter ℕ) hψK hψ1 hΛ hψL
  have lim0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have lims : Tendsto s (hyperfilter ℕ) (𝓝 (rInf m)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun i : ℕ => rInf m + 1 / ((i : ℝ) + 1)) ?_ h1 fun i => ?_
    · simpa using lim0.const_add (rInf m)
    · linarith [h2 i, min_le_left (1 / ((i : ℝ) + 1)) (1 - Real.cos (Real.pi / m))]
  have limη : Tendsto η (hyperfilter ℕ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim0 (fun i => (hη0 i).le) hη1
  have hfix : Step m (rInf m) 0 χ χ := Step.limit hψs hU hψK hχK (fun X hX => hU.at hX) lims limη
  have heq : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k χ z = rInf m * χ (k + z) :=
    fun k hk z hz => by rw [hfix k hk z hz, zero_mul, add_zero]
  have hsize : size m χ = 1 := by
    have t1 : Tendsto (fun i => size m (ψ i)) (hyperfilter ℕ) (𝓝 (size m χ)) :=
      tendsto_finsetSum _ fun j hj => hU.at
        ⟨Nat.cast_nonneg j, by exact_mod_cast (mem_range.1 hj).le⟩
    refine tendsto_nhds_unique t1 ?_
    have : ∀ i, size m (ψ i) = 1 := fun i => by
      have : size m (ψ i) = η i * size m (φ i) := by simp only [size, ψ, mul_sum]
      rw [this]; exact one_div_mul_cancel (hN i).ne'
    simp only [this]; exact tendsto_const_nhds
  have hne : ∃ j < m, χ j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [size, sum_eq_zero fun j hj => hcon j (mem_range.1 hj)] at hsize
    exact zero_ne_one hsize
  obtain ⟨p, q, t, hch⟩ := Chords.limit hψK hψ1 hχL hU hchords
  have hr : rInf m ≠ 0 := by linarith [rInf_ge hm]
  obtain ⟨b1, b2, b3⟩ := hch.positive hm hχK hr heq hne
  exact ⟨χ, hχK, ⟨_, hΛ, hχL⟩, heq, b1, b2, b3⟩

end Insider
