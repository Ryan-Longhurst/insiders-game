/-
**Theorem 1**, Proposition 14 (`r_m < cos(π/m)`), uniqueness of the rate, and the certified ranges
for `r_m`.
-/
import Insider.Eigen
import Insider.Certificate

open Finset

namespace Insider

variable {m : ℕ} {φ : ℝ → ℝ} {r : ℝ}

/-! ### Proposition 14 -/

/-- The three kinds of move used in the paper's chain, applied to an eigenfunction. -/
theorem Eigen.moves (hm : 3 ≤ m) (h : Eigen m r φ) :
    r * φ 1 ≤ 3 / 5 * φ (5 / 3) ∧ r * φ (5 / 3) ≤ (φ 2 + φ 3) / 3 ∧
    ∀ j : ℕ, 2 ≤ j → j < m → r * φ j ≤ (φ ((j - 1 : ℕ) : ℝ) + φ ((j + 1 : ℕ) : ℝ)) / 2 := by
  have nn := h.inK.nonneg
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have i2 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, fun j hj hjm => ?_⟩
  · let Q : LPlan m 1 0 :=
      { A := 2 / 5, B := 3 / 5, C := 0, u := 1, s := 2 / 3, v := 0
        A_nonneg := by norm_num, B_nonneg := by norm_num, C_nonneg := le_rfl
        u_mem := i1, s_mem := i2, v_mem := i0
        sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
        low := fun h => by omega, high := fun _ => rfl }
    have h1 := LAt_le_cost (by omega) nn Q
    rw [h.eq 1 (by omega) 0 i0] at h1
    simp only [LPlan.cost, Q, Nat.cast_one, add_zero, sub_self, h.inK.zero] at h1
    rw [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] at h1
    linarith
  · let Q : LPlan m 1 (2 / 3) :=
      { A := 1 / 3, B := 1 / 3, C := 1 / 3, u := 1, s := 1, v := 1
        A_nonneg := by norm_num, B_nonneg := by norm_num, C_nonneg := by norm_num
        u_mem := i1, s_mem := i1, v_mem := i1
        sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
        low := fun h => by omega, high := fun h => by omega }
    have h1 := LAt_le_cost (by omega) nn Q
    rw [h.eq 1 (by omega) _ i2] at h1
    simp only [LPlan.cost, Q, Nat.cast_one, sub_self, h.inK.zero] at h1
    rw [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num, show (1 : ℝ) + 1 + 1 = 3 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num] at h1
    linarith
  · let Q : LPlan m j 0 :=
      { A := 1 / 2, B := 1 / 2, C := 0, u := 1, s := 1, v := 0
        A_nonneg := by norm_num, B_nonneg := by norm_num, C_nonneg := le_rfl
        u_mem := i1, s_mem := i1, v_mem := i0
        sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
        low := fun h => by omega, high := fun _ => rfl }
    have h1 := LAt_le_cost hjm nn Q
    rw [h.eq j hjm 0 i0] at h1
    simp only [LPlan.cost, Q, add_zero] at h1
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add, Nat.cast_one]
    linarith

/-- **Proposition 14.** `r < cos(π/m)`. -/
theorem proposition14 (hm : 3 ≤ m) (h : Eigen m r φ) : r < Real.cos (Real.pi / m) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨mv1, mv53, mvj⟩ := h.moves hm
  have hm0 : 0 < m := by omega
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set γ := Real.cos (Real.pi / m) with hγ
  have γ1 : γ < 1 := cos_lt_one_of_three hm
  have γ0 : 0 < γ := by
    have hpi := Real.pi_pos
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 ≤ Real.pi / m := div_nonneg hpi.le (by linarith)
      linarith
    · exact div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  -- the comparison function
  set f := sinv m with hf
  have f1 : 0 < f 1 := sinv_pos (by omega) (by omega)
  have rec2 : f 2 = 2 * γ * f 1 := by
    have := sinv_rec (m := m) (j := 1) (by omega)
    simp only [Nat.sub_self, sinv_zero, zero_add] at this
    exact this
  have rec3 : f 1 + f 3 = 2 * γ * f 2 := sinv_rec (m := m) (j := 2) (by omega)
  have f2 : 0 < f 2 := sinv_pos (by omega) (by omega)
  have f3 : 0 ≤ f 3 := (sinv_mem hm0 (by omega)).1
  obtain ⟨f53, hf53⟩ : ∃ y, y = (f 2 + f 3) / (3 * γ) := ⟨_, rfl⟩
  have f53' : 3 * γ * f53 = f 2 + f 3 := by rw [hf53]; field_simp
  have f53pos : 0 < f53 := by rw [hf53]; exact div_pos (by linarith) (by linarith)
  have strict1 : 3 / 5 * f53 < γ * f 1 := by
    have e1 : 0 < (1 - γ) * (1 - γ) * f 1 :=
      mul_pos (mul_pos (sub_pos.2 γ1) (sub_pos.2 γ1)) f1
    have e2 : 5 * γ * (3 / 5 * f53) < 5 * γ * (γ * f 1) := by
      have : f 2 + f 3 = (4 * γ ^ 2 + 2 * γ - 1) * f 1 := by
        linear_combination rec3 + (2 * γ + 1) * rec2
      linarith
    exact lt_of_mul_lt_mul_left e2 (by linarith)
  -- the largest ratio of `φ` to `f`
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Ioo 0 m)
    (fun j => φ (j : ℝ) / f j) ⟨1, by simp; omega⟩
  rw [Finset.mem_Ioo] at hi
  have pj : ∀ j : ℕ, 0 < j → j < m → 0 < φ (j : ℝ) := fun j h0 h1 =>
    h.pos _ (by exact_mod_cast h0) (by exact_mod_cast h1)
  have p53 : 0 < φ (5 / 3) := h.pos _ (by norm_num) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = max (φ (i : ℝ) / f i) (φ (5 / 3) / f53) := ⟨_, rfl⟩
  have C0 : 0 < C := by
    rw [hC]; exact lt_max_of_lt_right (div_pos p53 f53pos)
  have bj : ∀ j : ℕ, 0 < j → j ≤ m → φ (j : ℝ) ≤ C * f j := by
    intro j h0 h1
    rcases h1.lt_or_eq with h2 | h2
    · rw [← div_le_iff₀ (sinv_pos h0 h2), hC]
      exact (hmax j (Finset.mem_Ioo.2 ⟨h0, h2⟩)).trans (le_max_left _ _)
    · rw [h2, h.inK.top, hf, sinv_top hm0, mul_zero]
  have b53 : φ (5 / 3) ≤ C * f53 := by
    rw [← div_le_iff₀ f53pos, hC]; exact le_max_right _ _
  -- a point where the ratio is largest leads to such a point further left, and never to `1`
  have down : ∀ j : ℕ, 0 < j → j < m → φ (j : ℝ) ≠ C * f j := by
    intro j h0
    induction j, h0 using Nat.le_induction with
    | base =>
      intro _ heq
      have e1 := mul_le_mul_of_nonneg_right hcon (pj 1 (by omega) (by omega)).le
      have e2 := mul_lt_mul_of_pos_left strict1 C0
      rw [heq] at e1
      push_cast at e1 heq
      rw [heq] at mv1
      linarith
    | succ j hj ih =>
      intro hjm heq
      refine ih (by omega) (le_antisymm (bj j hj (by omega)) ?_)
      have e1 := mul_le_mul_of_nonneg_right hcon (pj (j + 1) (by omega) hjm).le
      have e2 := mvj (j + 1) (by omega) hjm
      have e3 := sinv_rec (m := m) (j := j + 1) (by omega)
      have e4 := bj (j + 1 + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e2 e3
      have e5 : C * (f j + f (j + 1 + 1)) = C * (2 * γ * f (j + 1)) := by rw [← e3]
      rw [heq] at e1 e2
      linarith
  rcases le_total (φ (5 / 3) / f53) (φ (i : ℝ) / f i) with hle | hle
  · refine down i hi.1 hi.2 ?_
    rw [hC, max_eq_left hle, div_mul_cancel₀ _ (sinv_pos hi.1 hi.2).ne']
  · have heq : φ (5 / 3) = C * f53 := by
      rw [hC, max_eq_right hle, div_mul_cancel₀ _ f53pos.ne']
    refine down 2 (by omega) (by omega) (le_antisymm (bj 2 (by omega) (by omega)) ?_)
    have e1 := mul_le_mul_of_nonneg_right hcon p53.le
    have e2 := bj 3 (by omega) (by omega)
    have e3 : C * (3 * γ * f53) = C * (f 2 + f 3) := by rw [f53']
    rw [heq] at e1 mv53
    push_cast at e2 ⊢
    linarith

/-! ### Theorem 1 -/

/-- `W` is at most a multiple of an eigenfunction. -/
theorem Eigen.W_le (hm : 3 ≤ m) (h : Eigen m r φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ Set.Icc (0 : ℝ) m, W m X ≤ C * φ X := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a, ha, hφa⟩ := h.slope_zero
  obtain ⟨b, hb, hφb⟩ := h.slope_top
  have sub : Set.Icc (1 : ℝ) (m - 1) ⊆ Set.Icc (0 : ℝ) m := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, le_rfl, by linarith⟩ : (Set.Icc (1 : ℝ) (m - 1)).Nonempty) (h.inK.cont.mono sub)
  have hc : 0 < φ y := h.pos y (by linarith [hy.1]) (by linarith [hy.2])
  have q1 : 0 ≤ m / a := div_nonneg (by linarith) ha.le
  have q2 : 0 ≤ m / b := div_nonneg (by linarith) hb.le
  have q3 : 0 ≤ m * m / φ y := div_nonneg (by positivity) hc.le
  refine ⟨m / a + m / b + m * m / φ y, by linarith, fun X hX => ?_⟩
  have hφ := h.inK.nonneg X hX
  have r1 := mul_nonneg q1 hφ
  have r2 := mul_nonneg q2 hφ
  have r3 := mul_nonneg q3 hφ
  rcases le_total X 1 with h1 | h1
  · have w := W_le_wline m 0 X
    unfold wline at w; push_cast at w
    have e1 := mul_le_mul_of_nonneg_left (hφa X ⟨hX.1, h1⟩) q1
    have e2 : m / a * (a * X) = m * X := by field_simp
    have e3 := mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) hX.1
    linarith
  · rcases le_total X (m - 1) with h2 | h2
    · have w := W_le_bound m X hX
      have e1 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin X ⟨h1, h2⟩) q3
      rw [div_mul_cancel₀ _ hc.ne'] at e1
      linarith
    · have w := W_le_wline m (m - 1) X
      unfold wline at w; push_cast at w
      have e1 := mul_le_mul_of_nonneg_left (hφb X ⟨h2, hX.2⟩) q2
      have e2 : m / b * (b * (m - X)) = m * (m - X) := by field_simp
      have e3 := mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (by linarith [hX.2] : 0 ≤ m - X)
      linarith

/-- An eigenfunction gives the exact order of the error. -/
theorem Eigen.two_sided (hm : 3 ≤ m) (h : Eigen m r φ) (hr : 0 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
      c * r ^ n * φ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ C * r ^ n * φ x := by
  obtain ⟨C, hC, hW⟩ := h.W_le hm
  obtain ⟨Λ, hΛ, hL⟩ := h.lip
  exact Insider.two_sided hm h.inK hΛ hL hC hW hr
    ((proposition14 hm h).le.trans (Real.cos_le_one _)) hr.le
    (fun k hk z hz => (h.eq k hk z hz).ge) (fun k hk z hz => (h.eq k hk z hz).le)

/-- **Theorem 1.** For every `m ≥ 3` there are `r ∈ (0,1)` and a continuous function `φ`, positive
on `(0,m)`, with `L φ = r φ`, and constants `c, C > 0` such that
`c r^n φ(x) ≤ W(x) - V_n(x) ≤ C r^n φ(x)` for all `n ≥ 1` and all `x ∈ [0,m]`. Moreover
`r < cos(π/m)`. -/
theorem theorem1 (hm : 3 ≤ m) :
    ∃ (r : ℝ) (φ : ℝ → ℝ), 0 < r ∧ r < 1 ∧ r < Real.cos (Real.pi / m) ∧
      InK m φ ∧ ContinuousOn φ (Set.Icc 0 (m : ℝ)) ∧ (∀ x : ℝ, 0 < x → x < m → 0 < φ x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) m, L m φ x = r * φ x) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
        c * r ^ n * φ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ C * r ^ n * φ x := by
  obtain ⟨φ, h⟩ := theorem13 hm
  have hr : 0 < rInf m := by linarith [rInf_ge hm]
  have h14 := proposition14 hm h
  refine ⟨rInf m, φ, hr, h14.trans_le (Real.cos_le_one _), h14, h.inK, h.inK.cont, h.pos,
    fun x hx => ?_, h.two_sided hm hr⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz (by omega) hx
  rw [L_eq h.inK hk hz, h.eq k hk z hz]

/-! ### The rate is unique, and lies in every certified range -/

/-- `a^n ≤ K b^n` for all `n ≥ 1` forces `a ≤ b`. -/
theorem le_of_pow_bound {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, 1 ≤ n → a ^ n ≤ K * b ^ n) : a ≤ b := by
  by_contra hcon
  push Not at hcon
  rcases hb.eq_or_lt with h0 | h0
  · have := h 1 le_rfl
    rw [← h0] at this; simp at this; linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K ((one_lt_div h0).2 hcon)
    have h1 := h (n + 1) (by omega)
    have h2 : K < (a / b) ^ (n + 1) := hn.trans_le
      (pow_le_pow_right₀ ((one_lt_div h0).2 hcon).le (by omega))
    rw [div_pow, lt_div_iff₀ (pow_pos h0 _)] at h2
    linarith

/-- Two rate bounds must overlap: the lower end of one is at most the upper end of the other. -/
theorem RateBetween.compare (hm : 3 ≤ m) {lo hi lo' hi' : ℝ} (h : RateBetween m lo hi)
    (h' : RateBetween m lo' hi') (hlo : 0 < lo) (hhi' : 0 ≤ hi') : lo ≤ hi' := by
  obtain ⟨ψ, hψ, a, _, ha, -, H⟩ := h
  obtain ⟨ψ', hψ', _, b, -, hb, H'⟩ := h'
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have p := hψ 1 one_pos (by linarith)
  have hap := mul_pos ha p
  refine le_of_pow_bound (K := b * ψ' 1 / (a * ψ 1)) hlo hhi' fun n hn => ?_
  have h1 := (H n hn 1 ⟨zero_le_one, by linarith⟩).1
  have h2 := (H' n hn 1 ⟨zero_le_one, by linarith⟩).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hap]
  linarith

/-- The rate `r_m`. -/
noncomputable def rate (m : ℕ) : ℝ := rInf m

theorem rate_spec (hm : 3 ≤ m) : RateBetween m (rate m) (rate m) := by
  obtain ⟨φ, h⟩ := theorem13 hm
  obtain ⟨c, C, hc, hC, H⟩ := h.two_sided hm (by linarith [rInf_ge hm])
  exact ⟨φ, h.pos, c, C, hc, hC, H⟩

/-- **The rate is well defined**: any `s > 0` with bounds of the same kind is `r_m`. -/
theorem rate_unique (hm : 3 ≤ m) {s : ℝ} (hs : 0 < s) (h : RateBetween m s s) : s = rate m := by
  have hr : 0 < rate m := by linarith [rInf_ge hm, show rate m = rInf m from rfl]
  exact le_antisymm (h.compare hm (rate_spec hm) hs hr.le) ((rate_spec hm).compare hm h hr hs.le)

/-- `1/4 ≤ r_m < cos(π/m)`. -/
theorem rate_bounds (hm : 3 ≤ m) : 1 / 4 ≤ rate m ∧ rate m < Real.cos (Real.pi / m) := by
  obtain ⟨φ, h⟩ := theorem13 hm
  exact ⟨rInf_ge hm, proposition14 hm h⟩

/-- Any certified range contains `r_m`. -/
theorem RateBetween.rate_mem (hm : 3 ≤ m) {lo hi : ℝ} (h : RateBetween m lo hi) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) : rate m ∈ Set.Icc lo hi := by
  have hr : 0 < rate m := by linarith [rInf_ge hm, show rate m = rInf m from rfl]
  exact ⟨h.compare hm (rate_spec hm) hlo hr.le, (rate_spec hm).compare hm h hr hhi⟩

/-- `W ≤ m min(x, m-x)`. -/
theorem W_le_min (hm : 0 < m) {X : ℝ} (hX : X ∈ Set.Icc (0 : ℝ) m) :
    W m X ≤ m * min X (m - X) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w0 := W_le_wline m 0 X
  have w1 := W_le_wline m (m - 1) X
  unfold wline at w0 w1; push_cast at w0 w1
  have e0 := mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) hX.1
  have e1 := mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (by linarith [hX.2] : 0 ≤ m - X)
  rcases min_cases X (m - X) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Proposition 18.** If `α ψ ≤ L ψ ≤ β ψ` then `α ≤ r_m ≤ β`. The paper assumes that `ψ ∈ 𝒦` is
piecewise linear and positive on `(0,m)`. Here `ψ` may be any Lipschitz member of `𝒦` that is at
least a positive multiple of `min(x, m-x)`, which is what the paper's assumption gives. -/
theorem proposition18 (hm : 3 ≤ m) {ψ : ℝ → ℝ} {Λ a α β : ℝ} (hK : InK m ψ) (hΛ : 0 ≤ Λ)
    (hL : LipOn m Λ ψ) (ha : 0 < a) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) m, a * min x (m - x) ≤ ψ x)
    (hlow : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, α * ψ (k + z) ≤ LAt m k ψ z)
    (hupp : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k ψ z ≤ β * ψ (k + z)) :
    α ≤ rate m ∧ rate m ≤ β := by
  have hm0 : 0 < m := by omega
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < rate m := by linarith [rInf_ge hm, show rate m = rInf m from rfl]
  have pos : ∀ x : ℝ, 0 < x → x < m → 0 < ψ x := fun x x0 xm =>
    (mul_pos ha (lt_min x0 (by linarith))).trans_le (hpos x ⟨x0.le, xm.le⟩)
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have p1 := pos 1 one_pos (by linarith)
  have l1 := hlow 0 hm0 1 i1
  have u1 := hupp 0 hm0 1 i1
  have s1 := LAt_le_self hm0 hK.nonneg i1
  have n1 := LAt_nonneg hm0 hK.nonneg i1
  rw [Nat.cast_zero, zero_add] at l1 u1 s1
  have hα1 : α ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ p1; linarith
  have hβ0 : 0 ≤ β := by
    refine le_of_mul_le_mul_right ?_ p1; linarith
  have hC : 0 ≤ (m : ℝ) / a := div_nonneg (by linarith) ha.le
  have hW : ∀ X ∈ Set.Icc (0 : ℝ) m, W m X ≤ m / a * ψ X := fun X hX => by
    have e1 := mul_le_mul_of_nonneg_left (hpos X hX) hC
    have e2 : m / a * (a * min X (m - X)) = m * min X (m - X) := by field_simp
    linarith [W_le_min hm0 hX]
  -- a small positive number can replace `α` if `α ≤ 0`
  have main : ∀ α' : ℝ, 0 < α' → α' ≤ 1 →
      (∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, α' * ψ (k + z) ≤ LAt m k ψ z) →
      α' ≤ rate m ∧ rate m ≤ β := fun α' h0 h1 h2 => by
    have H : RateBetween m α' β :=
      ⟨ψ, pos, Insider.two_sided hm hK hΛ hL hC hW h0 h1 hβ0 h2 hupp⟩
    exact H.rate_mem hm h0 hβ0
  rcases lt_or_ge 0 α with h0 | h0
  · exact main α h0 hα1 hlow
  · -- compare with an eigenfunction to get the upper end
    refine ⟨h0.trans hr.le, ?_⟩
    obtain ⟨φ, hφ⟩ := theorem13 hm
    obtain ⟨c, C, hc, -, H⟩ := hφ.two_sided hm hr
    have pφ := mul_pos hc (hφ.pos 1 one_pos (by linarith))
    refine le_of_pow_bound (K := m / a * ψ 1 / (c * φ 1)) hr hβ0 fun n hn => ?_
    have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨zero_le_one, by linarith⟩
    have e1 := (H n hn 1 m1).1
    have e2 := corollary9a hm0 hK.nonneg hβ0 hC hupp hW n 1 m1
    rw [div_mul_eq_mul_div, le_div_iff₀ pφ]
    have : rate m = rInf m := rfl
    rw [this]; linarith

end Insider
