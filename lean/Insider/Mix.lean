/-
Adjacent plans: the data of a lossless plan without the constraints (P1) and (P2).
They are used to prove convexity of `L φ` and strong duality.
-/
import Insider.Lossless

open Finset

namespace Insider

variable {m k : ℕ} {z : ℝ} {φ : ℝ → ℝ}

/-- Chances and beliefs for the bids `k-1, k, k+1`, with no constraint on the average belief. -/
structure Adj (m k : ℕ) where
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
  low : k = 0 → A = 0
  high : k + 1 = m → C = 0

namespace Adj

/-- The average belief minus `k`. -/
def avg (Q : Adj m k) : ℝ := -Q.A * Q.u + Q.B * Q.s + Q.C * (1 + Q.v)

def cost (Q : Adj m k) (φ : ℝ → ℝ) : ℝ :=
  Q.A * φ (k - Q.u) + Q.B * φ (k + Q.s) + Q.C * φ (k + 1 + Q.v)

/-- An adjacent plan that satisfies (P1) and (P2) is lossless. -/
def toLPlan (Q : Adj m k) (h : Q.avg = z) (h1 : Q.C * (1 + Q.v) ≤ z) (h2 : Q.A * Q.u ≤ 1 - z) :
    LPlan m k z :=
  { Q with mean := h, P1 := h1, P2 := h2 }

@[simp] theorem cost_toLPlan (Q : Adj m k) (h : Q.avg = z) (h1 : Q.C * (1 + Q.v) ≤ z)
    (h2 : Q.A * Q.u ≤ 1 - z) : (Q.toLPlan h h1 h2).cost φ = Q.cost φ := rfl

/-- Bid `k` and move to `k + s`. -/
def mid (m k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Adj m k where
  A := 0
  B := 1
  C := 0
  u := 0
  s := s
  v := 0
  A_nonneg := le_rfl
  B_nonneg := zero_le_one
  C_nonneg := le_rfl
  u_mem := by simp
  s_mem := hs
  v_mem := by simp
  sum := by ring
  low _ := rfl
  high _ := rfl

/-- Bid `k-1` and move to `k - u`. -/
def down (m k : ℕ) (hk : 0 < k) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Adj m k where
  A := 1
  B := 0
  C := 0
  u := u
  s := 0
  v := 0
  A_nonneg := zero_le_one
  B_nonneg := le_rfl
  C_nonneg := le_rfl
  u_mem := hu
  s_mem := by simp
  v_mem := by simp
  sum := by ring
  low h := by omega
  high _ := rfl

/-- Bid `k+1` and move to `k + 1 + v`. -/
def up (m k : ℕ) (hk : k + 1 < m) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : Adj m k where
  A := 0
  B := 0
  C := 1
  u := 0
  s := 0
  v := v
  A_nonneg := le_rfl
  B_nonneg := le_rfl
  C_nonneg := zero_le_one
  u_mem := by simp
  s_mem := by simp
  v_mem := hv
  sum := by ring
  low _ := rfl
  high h := by omega

end Adj

/-- A lossless plan, forgetting the constraints. -/
def LPlan.toAdj (Q : LPlan m k z) : Adj m k := { Q with }

theorem LPlan.avg_toAdj (Q : LPlan m k z) : Q.toAdj.avg = z := Q.mean

theorem LPlan.cost_toAdj (Q : LPlan m k z) : Q.toAdj.cost φ = Q.cost φ := rfl

/-- Two weighted beliefs in an interval on which `f` is convex can be replaced by one. -/
theorem merge {f : ℝ → ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f) {p q X Y : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hX : X ∈ S) (hY : Y ∈ S) :
    ∃ Z ∈ S, (p + q) * Z = p * X + q * Y ∧ (p + q) * f Z ≤ p * f X + q * f Y := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    exact ⟨X, hX, by ring, by simp⟩
  · have h1 : 0 ≤ p / (p + q) := div_nonneg hp h.le
    have h2 : 0 ≤ q / (p + q) := div_nonneg hq h.le
    have h0 : p + q ≠ 0 := h.ne'
    have h3 : p / (p + q) + q / (p + q) = 1 := by field_simp
    refine ⟨_, hf.1 hX hY h1 h2 h3, ?_, ?_⟩
    · simp only [smul_eq_mul]; field_simp
    · have := mul_le_mul_of_nonneg_left (hf.2 hX hY h1 h2 h3) h.le
      refine this.trans (le_of_eq ?_)
      simp only [smul_eq_mul]; field_simp

theorem InK.convex_up (hφ : InK m φ) (hk : k + 1 < m) :
    ConvexOn ℝ (Set.Icc (k + 1 : ℝ) (k + 1 + 1)) φ := by
  simpa using hφ.convex (k + 1) hk

theorem InK.convex_down (hφ : InK m φ) (hk : k < m) (h0 : 0 < k) :
    ConvexOn ℝ (Set.Icc (k - 1 : ℝ) k) φ := by
  have := hφ.convex (k - 1) (by omega)
  rwa [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel] at this

/-- Mixing two adjacent plans. The chance of each bid, and its contribution to the average
belief, are averaged exactly. The cost does not exceed the average cost. -/
theorem Adj.mix (hφ : InK m φ) (hk : k < m) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (Q₁ Q₂ : Adj m k) :
    ∃ Q : Adj m k, Q.A * Q.u = p * (Q₁.A * Q₁.u) + q * (Q₂.A * Q₂.u) ∧
      Q.C * (1 + Q.v) = p * (Q₁.C * (1 + Q₁.v)) + q * (Q₂.C * (1 + Q₂.v)) ∧
      Q.avg = p * Q₁.avg + q * Q₂.avg ∧ Q.cost φ ≤ p * Q₁.cost φ + q * Q₂.cost φ := by
  obtain ⟨u0, u1⟩ := Q₁.u_mem
  obtain ⟨s0, s1⟩ := Q₁.s_mem
  obtain ⟨v0, v1⟩ := Q₁.v_mem
  obtain ⟨u0', u1'⟩ := Q₂.u_mem
  obtain ⟨s0', s1'⟩ := Q₂.s_mem
  obtain ⟨v0', v1'⟩ := Q₂.v_mem
  -- bid `k-1`
  obtain ⟨x, ⟨x0, x1⟩, xe, xc⟩ : ∃ x ∈ Set.Icc (k - 1 : ℝ) k,
      (p * Q₁.A + q * Q₂.A) * x = p * Q₁.A * (k - Q₁.u) + q * Q₂.A * (k - Q₂.u) ∧
      (p * Q₁.A + q * Q₂.A) * φ x
        ≤ p * Q₁.A * φ (k - Q₁.u) + q * Q₂.A * φ (k - Q₂.u) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine ⟨k, ⟨by linarith, le_rfl⟩, ?_, ?_⟩ <;> simp [Q₁.low h0, Q₂.low h0]
    · exact merge (hφ.convex_down hk h0) (mul_nonneg hp Q₁.A_nonneg) (mul_nonneg hq Q₂.A_nonneg)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  -- bid `k`
  obtain ⟨y, ⟨y0, y1⟩, ye, yc⟩ := merge (hφ.convex k hk) (mul_nonneg hp Q₁.B_nonneg)
    (mul_nonneg hq Q₂.B_nonneg) (X := k + Q₁.s) (Y := k + Q₂.s)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  -- bid `k+1`
  obtain ⟨w, ⟨w0, w1⟩, we, wc⟩ : ∃ w ∈ Set.Icc (k + 1 : ℝ) (k + 1 + 1),
      (p * Q₁.C + q * Q₂.C) * w = p * Q₁.C * (k + 1 + Q₁.v) + q * Q₂.C * (k + 1 + Q₂.v) ∧
      (p * Q₁.C + q * Q₂.C) * φ w
        ≤ p * Q₁.C * φ (k + 1 + Q₁.v) + q * Q₂.C * φ (k + 1 + Q₂.v) := by
    rcases Nat.lt_or_ge (k + 1) m with h0 | h0
    · exact merge (hφ.convex_up h0) (mul_nonneg hp Q₁.C_nonneg) (mul_nonneg hq Q₂.C_nonneg)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · have h1 : k + 1 = m := by omega
      refine ⟨k + 1, ⟨le_rfl, by linarith⟩, ?_, ?_⟩ <;> simp [Q₁.high h1, Q₂.high h1]
  have eA : (p * Q₁.A + q * Q₂.A) * (k - x) = p * (Q₁.A * Q₁.u) + q * (Q₂.A * Q₂.u) := by
    linear_combination -xe
  have eC : (p * Q₁.C + q * Q₂.C) * (1 + (w - (k + 1)))
      = p * (Q₁.C * (1 + Q₁.v)) + q * (Q₂.C * (1 + Q₂.v)) := by linear_combination we
  refine ⟨{ A := p * Q₁.A + q * Q₂.A, B := p * Q₁.B + q * Q₂.B, C := p * Q₁.C + q * Q₂.C,
            u := k - x, s := y - k, v := w - (k + 1),
            A_nonneg := add_nonneg (mul_nonneg hp Q₁.A_nonneg) (mul_nonneg hq Q₂.A_nonneg)
            B_nonneg := add_nonneg (mul_nonneg hp Q₁.B_nonneg) (mul_nonneg hq Q₂.B_nonneg)
            C_nonneg := add_nonneg (mul_nonneg hp Q₁.C_nonneg) (mul_nonneg hq Q₂.C_nonneg)
            u_mem := ⟨by linarith, by linarith⟩
            s_mem := ⟨by linarith, by linarith⟩
            v_mem := ⟨by linarith, by linarith⟩
            sum := by linear_combination p * Q₁.sum + q * Q₂.sum + hpq
            low := fun h => by simp [Q₁.low h, Q₂.low h]
            high := fun h => by simp [Q₁.high h, Q₂.high h] }, eA, eC, ?_, ?_⟩
  · simp only [avg]
    linear_combination -eA + eC + ye
  · simp only [cost, sub_sub_cancel, add_sub_cancel]
    linarith

/-- A mixture of two lossless plans in the same `I_k` costs at least as much as some lossless
plan at the average belief. This is the convexity of `L φ` on `I_k` in Lemma 6. -/
theorem LPlan.mix (hφ : InK m φ) (hk : k < m) {z₁ z₂ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (Q₁ : LPlan m k z₁) (Q₂ : LPlan m k z₂) :
    ∃ Q : LPlan m k (p * z₁ + q * z₂), Q.cost φ ≤ p * Q₁.cost φ + q * Q₂.cost φ := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := Adj.mix hφ hk hp hq hpq Q₁.toAdj Q₂.toAdj
  refine ⟨Q.toLPlan (by rw [h3, Q₁.avg_toAdj, Q₂.avg_toAdj]) ?_ ?_, h4⟩
  · rw [h2]
    exact add_le_add (mul_le_mul_of_nonneg_left Q₁.P1 hp) (mul_le_mul_of_nonneg_left Q₂.P1 hq)
  · rw [h1]
    have a1 := mul_le_mul_of_nonneg_left Q₁.P2 hp
    have a2 := mul_le_mul_of_nonneg_left Q₂.P2 hq
    have a3 : Q₁.toAdj.A * Q₁.toAdj.u = Q₁.A * Q₁.u := rfl
    have a4 : Q₂.toAdj.A * Q₂.toAdj.u = Q₂.A * Q₂.u := rfl
    rw [a3, a4]; linarith

end Insider
