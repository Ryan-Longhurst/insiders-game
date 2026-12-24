/-
`L φ` as a function on `[0,m]`: the two definitions agree at whole numbers, and the simple
properties of `L` (Lemma 6 of the paper). Also a starting function `e` with `L e ≥ e/4`.
-/
import Insider.PiecewiseLinear

namespace Insider

variable {m k : ℕ} {φ ψ : ℝ → ℝ} {z : ℝ}

/-! ### The two definitions agree at whole numbers -/

theorem LAt_glue_le (hφ : InK m φ) (hk : k + 1 < m) : LAt m k φ 1 ≤ LAt m (k + 1) φ 0 := by
  have : Nonempty (LPlan m (k + 1) 0) := ⟨LPlan.stay ⟨le_rfl, zero_le_one⟩⟩
  refine le_ciInf fun Q => ?_
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have hC : Q.C = 0 := by
    have h1 := Q.P1
    have h2 := mul_nonneg Q.C_nonneg v0
    linarith [Q.C_nonneg]
  have hsum := Q.sum
  have hmean := Q.mean
  rw [hC] at hsum hmean
  have hAu : Q.A * Q.u ≤ Q.A := mul_le_of_le_one_right Q.A_nonneg u1
  let R : LPlan m k 1 :=
    { A := 0, B := Q.A, C := Q.B, u := 0, s := 1 - Q.u, v := Q.s
      A_nonneg := le_rfl, B_nonneg := Q.A_nonneg, C_nonneg := Q.B_nonneg
      u_mem := ⟨le_rfl, zero_le_one⟩, s_mem := ⟨by linarith, by linarith⟩, v_mem := ⟨s0, s1⟩
      sum := by linarith
      mean := by linarith
      P1 := by linarith
      P2 := by simp
      low := fun _ => rfl
      high := fun h => by omega }
  refine (LAt_le_cost (by omega) hφ.nonneg R).trans (le_of_eq ?_)
  simp only [LPlan.cost, R, hC]
  push_cast
  rw [show (k : ℝ) + 1 - Q.u = k + (1 - Q.u) by ring]
  ring

theorem LAt_glue_ge (hφ : InK m φ) (hk : k + 1 < m) : LAt m (k + 1) φ 0 ≤ LAt m k φ 1 := by
  have : Nonempty (LPlan m k 1) := ⟨LPlan.stay ⟨zero_le_one, le_rfl⟩⟩
  refine le_ciInf fun Q => ?_
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have hAu : Q.A * Q.u = 0 := le_antisymm (by linarith [Q.P2]) (mul_nonneg Q.A_nonneg u0)
  have hA : Q.A * φ (k - Q.u) = Q.A * φ k := by
    rcases mul_eq_zero.1 hAu with h | h
    · rw [h]; ring
    · rw [h, sub_zero]
  have hsum := Q.sum
  have hmean := Q.mean
  obtain ⟨Z, hZ, e1, e2⟩ := merge (hφ.convex k (by omega)) Q.A_nonneg Q.B_nonneg
    (X := k) (Y := k + Q.s) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  have hCv : 0 ≤ Q.C * Q.v := mul_nonneg Q.C_nonneg v0
  have hBs : 0 ≤ Q.B * Q.s := mul_nonneg Q.B_nonneg s0
  let R : LPlan m (k + 1) 0 :=
    { A := Q.A + Q.B, B := Q.C, C := 0, u := k + 1 - Z, s := Q.v, v := 0
      A_nonneg := add_nonneg Q.A_nonneg Q.B_nonneg, B_nonneg := Q.C_nonneg, C_nonneg := le_rfl
      u_mem := ⟨by linarith [hZ.2], by linarith [hZ.1]⟩, s_mem := ⟨v0, v1⟩
      v_mem := ⟨le_rfl, zero_le_one⟩
      sum := by linarith
      mean := by linear_combination hmean + e1 - hsum + hAu
      P1 := by simp
      P2 := by linear_combination hBs + Q.C_nonneg + (-1 : ℝ) * e1 + hsum
      low := fun h => by omega
      high := fun _ => rfl }
  refine (LAt_le_cost hk hφ.nonneg R).trans ?_
  simp only [LPlan.cost, R, hA]
  push_cast
  rw [show (k : ℝ) + 1 - (k + 1 - Z) = Z by ring]
  linarith

/-- **Lemma 6, first part.** The definitions from `I_k` and `I_{k+1}` agree at `k+1`. -/
theorem LAt_glue (hφ : InK m φ) (hk : k + 1 < m) : LAt m k φ 1 = LAt m (k + 1) φ 0 :=
  le_antisymm (LAt_glue_le hφ hk) (LAt_glue_ge hφ hk)

/-- `L φ` as a function of the belief `x ∈ [0,m]`. -/
noncomputable def L (m : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  LAt m (min ⌊x⌋₊ (m - 1)) φ (x - (min ⌊x⌋₊ (m - 1) : ℕ))

theorem L_eq (hφ : InK m φ) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    L m φ (k + z) = LAt m k φ z := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hz.2.lt_or_eq with h1 | h1
  · have hf : ⌊(k : ℝ) + z⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [hz.1])]; constructor <;> linarith [hz.1]
    have hmin : min k (m - 1) = k := by omega
    rw [L, hf, hmin, add_sub_cancel_left]
  · subst h1
    have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [L, hf]
    by_cases hkm : k + 1 = m
    · have hmin : min (k + 1) (m - 1) = k := by omega
      rw [hmin, add_sub_cancel_left]
    · have hmin : min (k + 1) (m - 1) = k + 1 := by omega
      rw [hmin]; push_cast; rw [sub_self]
      exact (LAt_glue hφ (by omega)).symm

/-! ### Simple properties -/

theorem LAt_mono (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X)
    (h : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ ψ X) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    LAt m k φ z ≤ LAt m k ψ z := by
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  refine le_ciInf fun Q => (LAt_le_cost hk hφ Q).trans ?_
  have h1 := Q.cost_nonneg hk (φ := fun X => ψ X - φ X) fun X hX => sub_nonneg.2 (h X hX)
  unfold LPlan.cost at *
  linarith

/-- If `φ ≤ ψ + ε` then `L φ ≤ L ψ + ε`. -/
theorem LAt_le_add (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) {ε : ℝ}
    (h : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ ψ X + ε) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    LAt m k φ z ≤ LAt m k ψ z + ε := by
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun Q => ?_
  rw [sub_le_iff_le_add]
  refine (LAt_le_cost hk hφ Q).trans ?_
  have h1 := Q.cost_nonneg hk (φ := fun X => ψ X + ε - φ X) fun X hX => sub_nonneg.2 (h X hX)
  have h2 : (Q.A + Q.B + Q.C) * ε = 1 * ε := by rw [Q.sum]
  unfold LPlan.cost at *
  linarith

theorem LAt_le_self (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : LAt m k φ z ≤ φ (k + z) := by
  refine (LAt_le_cost hk hφ (LPlan.stay hz)).trans (le_of_eq ?_)
  simp [LPlan.cost, LPlan.stay]

/-- `z ↦ L φ (k + z)` is convex. -/
theorem LAt_convex (hφ : InK m φ) (hk : k < m) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (LAt m k φ) := by
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have n1 : Nonempty (LPlan m k x) := ⟨LPlan.stay hx⟩
  have n2 : Nonempty (LPlan m k y) := ⟨LPlan.stay hy⟩
  have key : ∀ (Q₁ : LPlan m k x) (Q₂ : LPlan m k y),
      LAt m k φ (p * x + q * y) ≤ p * Q₁.cost φ + q * Q₂.cost φ := fun Q₁ Q₂ => by
    obtain ⟨Q, hQ⟩ := LPlan.mix hφ hk hp hq hpq Q₁ Q₂
    exact (LAt_le_cost hk hφ.nonneg Q).trans hQ
  have e1 : p * LAt m k φ x = ⨅ Q : LPlan m k x, p * Q.cost φ := Real.mul_iInf_of_nonneg hp _
  have e2 : q * LAt m k φ y = ⨅ Q : LPlan m k y, q * Q.cost φ := Real.mul_iInf_of_nonneg hq _
  have h2 : ∀ Q₁ : LPlan m k x,
      LAt m k φ (p * x + q * y) - p * Q₁.cost φ ≤ q * LAt m k φ y := fun Q₁ => by
    rw [e2]; exact le_ciInf fun Q₂ => by linarith [key Q₁ Q₂]
  have h1 : LAt m k φ (p * x + q * y) - q * LAt m k φ y ≤ p * LAt m k φ x := by
    rw [e1]; exact le_ciInf fun Q₁ => by linarith [h2 Q₁]
  linarith

/-- A convex function of `z` read as a function of `x = k + z`. -/
theorem convexOn_shift {f g : ℝ → ℝ} {k : ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (k + t) = f t) :
    ConvexOn ℝ (Set.Icc k (k + 1)) g := by
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
  have hx' : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 := hf.2 hx' hy' hp hq hpq
  have h2 := hf.1 hx' hy' hp hq hpq
  simp only [smul_eq_mul] at *
  have e : p * x + q * y = k + (p * (x - k) + q * (y - k)) := by linear_combination k * hpq
  rw [e, h _ h2, show g x = f (x - k) by rw [← h _ hx']; ring_nf,
    show g y = f (y - k) by rw [← h _ hy']; ring_nf]
  exact h1

/-! ### The starting function `e(x) = min(1, x, m - x)` -/

/-- The function `min(1, x, m-x)`. The paper uses a different one (`min(j, m-j)` at whole numbers);
this one gives a better constant and a shorter proof. -/
noncomputable def trap (m : ℕ) (x : ℝ) : ℝ := min 1 (min x (m - x))

theorem trap_le_one (x : ℝ) : trap m x ≤ 1 := min_le_left _ _
theorem trap_le_left (x : ℝ) : trap m x ≤ x := (min_le_right _ _).trans (min_le_left _ _)
theorem trap_le_right (x : ℝ) : trap m x ≤ m - x := (min_le_right _ _).trans (min_le_right _ _)

theorem le_trap {x y : ℝ} (h1 : y ≤ 1) (h2 : y ≤ x) (h3 : y ≤ m - x) : y ≤ trap m x :=
  le_min h1 (le_min h2 h3)

theorem trap_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) : 0 ≤ trap m x :=
  le_trap zero_le_one hx.1 (by linarith [hx.2])

theorem trap_pos {x : ℝ} (h0 : 0 < x) (h1 : x < m) : 0 < trap m x :=
  lt_min one_pos (lt_min h0 (by linarith))

theorem trap_lip (x y : ℝ) : trap m x - trap m y ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  have h3 := abs_nonneg (x - y)
  rw [sub_le_iff_le_add]
  have : trap m x - |x - y| ≤ trap m y :=
    le_trap (by linarith [trap_le_one (m := m) x]) (by linarith [trap_le_left (m := m) x])
      (by linarith [trap_le_right (m := m) x])
  linarith

/-- `min(x, m-x) ≤ m e(x)`. -/
theorem min_le_trap (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    min x (m - x) ≤ m * trap m x := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ min x (m - x) := le_min hx.1 (by linarith [hx.2])
  rcases min_cases (1 : ℝ) (min x (m - x)) with ⟨h, -⟩ | ⟨h, -⟩
  · unfold trap; rw [h]; linarith [min_le_left x (m - x), hx.2]
  · unfold trap; rw [h]; exact le_mul_of_one_le_left h0 hm'

/-- `e` is linear on every `I_k`, written as a convexity statement. -/
theorem trap_convex (hm : 2 ≤ m) (hk : k < m) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t => trap m (k + t) := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have key : ∃ a b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, trap m (k + t) = a + b * t := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      refine ⟨0, 1, fun t ht => ?_⟩
      have h1 : trap m ((0 : ℕ) + t) ≤ (0 : ℕ) + t := trap_le_left _
      have h2 : t ≤ trap m ((0 : ℕ) + t) := le_trap ht.2 (by simp) (by
        push_cast; linarith [ht.2])
      push_cast at *; linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      by_cases h1 : k + 1 = m
      · have h1' : (k : ℝ) + 1 = m := by exact_mod_cast h1
        refine ⟨1, -1, fun t ht => ?_⟩
        have h2 : trap m (k + t) ≤ m - (k + t) := trap_le_right _
        have h3 : 1 - t ≤ trap m (k + t) :=
          le_trap (by linarith [ht.1]) (by linarith [ht.1]) (by linarith)
        linarith
      · have h1' : (k : ℝ) + 2 ≤ m := by
          have : k + 2 ≤ m := by omega
          exact_mod_cast this
        refine ⟨1, 0, fun t ht => ?_⟩
        have h2 : trap m (k + t) ≤ 1 := trap_le_one _
        have h3 : 1 ≤ trap m (k + t) :=
          le_trap le_rfl (by linarith [ht.1]) (by linarith [ht.2])
        linarith
  obtain ⟨a, b, hab⟩ := key
  refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => le_of_eq ?_⟩
  have h2 := (convex_Icc (0 : ℝ) 1) hx hy hp hq hpq
  simp only [smul_eq_mul] at *
  rw [hab _ h2, hab _ hx, hab _ hy]
  linear_combination (-a) * hpq

/-- **Lemma 11, first part**, with the constant `1/4` for every `m ≥ 3`. -/
theorem trap_super (hm : 3 ≤ m) (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    trap m (k + z) / 4 ≤ LAt m k (trap m) z := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  refine le_ciInf fun Q => ?_
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have hA := Q.A_nonneg
  have hB := Q.B_nonneg
  have hC := Q.C_nonneg
  have hsum := Q.sum
  have hmean := Q.mean
  have hBs : 0 ≤ Q.B * Q.s := mul_nonneg hB s0
  have hBs1 : Q.B * Q.s ≤ Q.B := mul_le_of_le_one_right hB s1
  have hCv : Q.C * Q.v ≤ Q.C := mul_le_of_le_one_right hC v1
  have hAu : Q.A * Q.u ≤ Q.A := mul_le_of_le_one_right hA u1
  unfold LPlan.cost
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · -- all beliefs lie in `[0,2]`, where `e(X) ≥ X/2`
    have hA0 := Q.low h0
    subst h0
    have e1 : Q.s / 2 ≤ trap m ((0 : ℕ) + Q.s) :=
      le_trap (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    have e2 : (1 + Q.v) / 2 ≤ trap m ((0 : ℕ) + 1 + Q.v) :=
      le_trap (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    have f1 := mul_le_mul_of_nonneg_left e1 hB
    have f2 := mul_le_mul_of_nonneg_left e2 hC
    have h3 : trap m ((0 : ℕ) + z) ≤ (0 : ℕ) + z := trap_le_left _
    rw [hA0] at hmean ⊢
    push_cast at h3 f1 f2 ⊢
    linarith [hz.1]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    by_cases h1 : k + 1 = m
    · -- all beliefs lie in `[m-2,m]`, where `e(X) ≥ (m-X)/2`
      have hC0 := Q.high h1
      have h1' : (k : ℝ) + 1 = m := by exact_mod_cast h1
      have e1 : (1 + Q.u) / 2 ≤ trap m (k - Q.u) :=
        le_trap (by linarith) (by linarith) (by linarith)
      have e2 : (1 - Q.s) / 2 ≤ trap m (k + Q.s) :=
        le_trap (by linarith) (by linarith) (by linarith)
      have f1 := mul_le_mul_of_nonneg_left e1 hA
      have f2 := mul_le_mul_of_nonneg_left e2 hB
      have h3 : trap m (k + z) ≤ m - (k + z) := trap_le_right _
      rw [hC0] at hmean hsum ⊢
      linarith [hz.2]
    · have h1' : (k : ℝ) + 2 ≤ m := by
        have : k + 2 ≤ m := by omega
        exact_mod_cast this
      have e1 : 1 - Q.u ≤ trap m (k - Q.u) :=
        le_trap (by linarith) (by linarith) (by linarith)
      have e2 : 1 ≤ trap m (k + Q.s) := le_trap le_rfl (by linarith) (by linarith)
      have e3 : 1 - Q.v ≤ trap m (k + 1 + Q.v) :=
        le_trap (by linarith) (by linarith) (by linarith)
      have f1 := mul_le_mul_of_nonneg_left e1 hA
      have f2 := mul_le_mul_of_nonneg_left e2 hB
      have f3 := mul_le_mul_of_nonneg_left e3 hC
      have h3 : trap m (k + z) ≤ 1 := trap_le_one _
      have hP1 := Q.P1
      linarith [hz.1, hz.2]

end Insider
