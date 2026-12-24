/-
The optimal chain for `m = 4` (Table 2 of the paper): the plans, the numbers, and the top
eigenvalue of the matrix of moves.
-/
import Insider.Four.Lower
import Insider.Four.Poly
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Notation

open Finset

namespace Insider.Four

/-! ### The plans -/

/-- "There is a lossless plan (Definition 4) at the belief `x` of `I_k` in which the bids `k-1`, `k`,
`k+1` have the chances `wa`, `wb`, `wc` and lead to the beliefs `xa`, `xb`, `xc`." -/
def Row (k : ℕ) (x xa wa xb wb xc wc : ℝ) : Prop :=
  ∃ Q : LPlan 4 k (x - (k : ℝ)), Q.A = wa ∧ Q.B = wb ∧ Q.C = wc ∧
    (k : ℝ) - Q.u = xa ∧ (k : ℝ) + Q.s = xb ∧ (k : ℝ) + 1 + Q.v = xc

/-- The same, with equality in both (P1) and (P2). -/
def TightRow (k : ℕ) (x xa wa xb wb xc wc : ℝ) : Prop :=
  ∃ Q : LPlan 4 k (x - (k : ℝ)), (Q.A = wa ∧ Q.B = wb ∧ Q.C = wc ∧
    (k : ℝ) - Q.u = xa ∧ (k : ℝ) + Q.s = xb ∧ (k : ℝ) + 1 + Q.v = xc) ∧
    Q.C * (1 + Q.v) = x - (k : ℝ) ∧ Q.A * Q.u = 1 - (x - (k : ℝ))

theorem mkRow {k : ℕ} (κ : ℝ) (hκ : (k : ℝ) = κ) {x wa wb wc xa xb xc : ℝ} (ha : 0 ≤ wa)
    (hb : 0 ≤ wb) (hc : 0 ≤ wc) (a0 : κ - 1 ≤ xa) (a1 : xa ≤ κ) (b0 : κ ≤ xb) (b1 : xb ≤ κ + 1)
    (c0 : κ + 1 ≤ xc) (c1 : xc ≤ κ + 2) (sum : wa + wb + wc = 1)
    (mean : wa * xa + wb * xb + wc * xc = x) (P1 : wc * (xc - κ) ≤ x - κ)
    (P2 : wa * (κ - xa) ≤ κ + 1 - x) (low : k = 0 → wa = 0) (high : k + 1 = 4 → wc = 0) :
    Row k x xa wa xb wb xc wc := by
  subst hκ
  exact ⟨{ A := wa, B := wb, C := wc, u := k - xa, s := xb - k, v := xc - (k + 1)
           A_nonneg := ha, B_nonneg := hb, C_nonneg := hc
           u_mem := ⟨by linarith, by linarith⟩, s_mem := ⟨by linarith, by linarith⟩
           v_mem := ⟨by linarith, by linarith⟩, sum := sum
           mean := by linear_combination mean - (k : ℝ) * sum
           P1 := by linarith, P2 := by linarith, low := low, high := high },
    rfl, rfl, rfl, sub_sub_cancel _ _, add_sub_cancel _ _, add_sub_cancel _ _⟩

theorem Row.tight {k : ℕ} {x xa wa xb wb xc wc : ℝ} (h : Row k x xa wa xb wb xc wc)
    (h1 : wc * (xc - k) = x - k) (h2 : wa * (k - xa) = k + 1 - x) :
    TightRow k x xa wa xb wb xc wc := by
  obtain ⟨Q, hA, hB, hC, ha, hb, hc⟩ := h
  refine ⟨Q, ⟨hA, hB, hC, ha, hb, hc⟩, ?_, ?_⟩
  · refine Eq.trans ?_ h1; rw [hC, ← hc]; ring
  · rw [hA]; rw [← ha] at h2; linear_combination h2

/-- `1 → {0, A}` with chances `1 - 1/A`, `1/A`. The bid `2` has chance `0`. -/
theorem row1 : Row 1 1 0 (1 - 1 / pA) pA (1 / pA) 2 0 := by
  have hA := pA_bd; have hi := ia_bd
  have e : 1 / pA = ia := rfl
  rw [e]
  exact mkRow 1 Nat.cast_one (by linarith [hi.2]) (by linarith [hi.1]) le_rfl
    (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2]) (by norm_num) (by norm_num)
    (by ring) (by linear_combination e_ia) (by norm_num) (by linarith [hi.1]) (fun h => by omega)
    (fun _ => rfl)

/-- `A → {0, A, D}`. -/
theorem rowA : TightRow 1 pA 0 (2 - pA) pA aA pD aD := by
  have hA := pA_bd; have hD := pD_bd; have h1 := aA_bd; have h2 := aD_bd
  refine (mkRow 1 Nat.cast_one (by linarith [hA.2]) (by linarith [h1.1])
    (by linarith [h2.1]) (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2])
    (by linarith [hD.1]) (by linarith [hD.2]) (by linear_combination e_aA)
    (by linear_combination meanA) (by linarith [e_aD]) (by linarith) (fun h => by omega)
    (fun h => by omega)).tight ?_ ?_
  · push_cast; linear_combination e_aD
  · push_cast; ring

/-- `C → {1, C, 4}`. -/
theorem rowC : TightRow 2 pC 1 (2 - w) pC ((w - 1) / 2) 4 ((w - 1) / 2) := by
  have hC := pC_bd; have hw' := w_bd
  refine (mkRow 2 Nat.cast_ofNat (by linarith [hw'.2]) (by linarith [hw'.1]) (by linarith [hw'.1])
    (by norm_num) (by norm_num) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by ring) (by linear_combination meanC)
    (by linarith [e_pC]) (by linarith [e_pC]) (fun h => by omega) (fun h => by omega)).tight ?_ ?_
  · push_cast; linear_combination -e_pC
  · push_cast; linear_combination e_pC

/-- `D → {A, C, 4}`. -/
theorem rowD : TightRow 2 pD pA dA pC dC 4 d4 := by
  have hA := pA_bd; have hC := pC_bd; have hD := pD_bd
  have h1 := dA_bd; have h2 := dC_bd; have h3 := d4_bd
  refine (mkRow 2 Nat.cast_ofNat (by linarith [h1.1]) (by linarith [h2.1])
    (by linarith [h3.1]) (by linarith [hA.1]) (by linarith [hA.2]) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by linear_combination e_dC)
    (by linear_combination meanD) (by linarith [e_d4]) (by linarith [e_dA]) (fun h => by omega)
    (fun h => by omega)).tight ?_ ?_
  · push_cast; linear_combination e_d4
  · push_cast; linear_combination e_dA

/-- **Table 2.** The four rows are lossless plans, and at `A`, `C` and `D` both (P1) and (P2) are
equalities. -/
theorem table2 : Row 1 1 0 (1 - 1 / pA) pA (1 / pA) 2 0 ∧
    TightRow 1 pA 0 (2 - pA) pA aA pD aD ∧
    TightRow 2 pC 1 (2 - √3) pC ((√3 - 1) / 2) 4 ((√3 - 1) / 2) ∧
    TightRow 2 pD pA dA pC dC 4 d4 := ⟨row1, rowA, rowC, rowD⟩

/-! ### The numbers -/

/-- `C = 1 + √3`, `A` is the only root of the printed sextic in `(1.74, 1.742)`, and `D` is given by
the printed formula. -/
theorem beliefs : pC = 1 + √3 ∧
    (pA ∈ Set.Ioo (1.74 : ℝ) 1.742 ∧
      2 * pA ^ 6 - 10 * pA ^ 5 - 9 * pA ^ 4 + 82 * pA ^ 3 - 54 * pA ^ 2 - 100 * pA + 92 = 0) ∧
    (∀ x ∈ Set.Ioo (1.74 : ℝ) 1.742,
      2 * x ^ 6 - 10 * x ^ 5 - 9 * x ^ 4 + 82 * x ^ 3 - 54 * x ^ 2 - 100 * x + 92 = 0 → x = pA) ∧
    pD = pA * (2 * pA - 3) / (pA ^ 2 - pA - 1) := by
  have hA := pA_bd
  refine ⟨e_pC, ⟨⟨by linarith [hA.1], by linarith [hA.2]⟩, sextic_A⟩,
    fun x hx h => sextic_unique hx.1 hx.2 h, ?_⟩
  have h : pA ^ 2 - pA - 1 = pN := by linear_combination -e_pN
  rw [h, eq_div_iff n_N]
  exact e_pD

/-- The printed decimals of the beliefs. -/
theorem belief_decimals : (1.7408800441 < pA ∧ pA < 1.7408800442) ∧
    (2.8941853107 < pD ∧ pD < 2.8941853108) ∧ (1.761537 < pB ∧ pB < 1.761538) ∧
    (2.901177 < pE ∧ pE < 2.901178) := by
  have h1 := pA_bd; have h2 := pD_bd; have h3 := pB_bd; have h4 := pE_bd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `x` is `y` when rounded to six places. -/
def Rounds (x y : ℝ) : Prop := |x - y| < 0.0000005

theorem rounds {x y l h : ℝ} (hx : l < x ∧ x < h) (h1 : y - 0.0000005 ≤ l) (h2 : h ≤ y + 0.0000005) :
    Rounds x y := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The printed chances at `A` and `D`. -/
theorem chance_decimals : Rounds (2 - pA) 0.259120 ∧ Rounds aA 0.349746 ∧ Rounds aD 0.391134 ∧
    Rounds dA 0.408362 ∧ Rounds dC 0.144546 ∧ Rounds d4 0.447093 := by
  have h1 := pA_bd
  exact ⟨rounds (l := 0.2591199558) (h := 0.2591199559) ⟨by linarith [h1.2], by linarith [h1.1]⟩
      (by norm_num) (by norm_num),
    rounds aA_bd (by norm_num) (by norm_num), rounds aD_bd (by norm_num) (by norm_num),
    rounds dA_bd (by norm_num) (by norm_num), rounds dC_bd (by norm_num) (by norm_num),
    rounds d4_bd (by norm_num) (by norm_num)⟩

/-- The printed table of `φ`. -/
theorem phi_table : phi4 0 = 0 ∧ Rounds (phi4 1) 0.870551 ∧ phi4 pA = 1 ∧
    Rounds (phi4 pB) 1.016811 ∧ Rounds (phi4 2) 1.252291 ∧ Rounds (phi4 pC) 0.793921 ∧
    Rounds (phi4 pD) 0.792801 ∧ Rounds (phi4 pE) 0.801044 ∧ Rounds (phi4 3) 0.948939 ∧
    phi4 4 = 0 := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  rw [v0, v1, vA, vB, v2, vC, vD, vE, v3, v4]
  exact ⟨rfl, rounds f1_bd (by norm_num) (by norm_num), rfl,
    rounds fB_bd (by norm_num) (by norm_num), rounds f2_bd (by norm_num) (by norm_num),
    rounds fC_bd (by norm_num) (by norm_num), rounds fD_bd (by norm_num) (by norm_num),
    rounds fE_bd (by norm_num) (by norm_num), rounds f3_bd (by norm_num) (by norm_num), rfl⟩

/-! ### The top eigenvalue -/

/-- A matrix with entries `≥ 0` and a positive eigenvector: no complex eigenvalue is larger than the
eigenvalue of that vector. -/
theorem norm_le_of_eigen {n : Type*} [Fintype n] {M : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ M i j)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (h : ∀ i, ∑ j, M i j * v j = ρ * v i) {μ : ℂ}
    {u : n → ℂ} (hu : u ≠ 0) (e : ∀ i, ∑ j, (M i j : ℂ) * u j = μ * u i) : ‖μ‖ ≤ ρ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖u i‖ / v i) ⟨i₀, mem_univ i₀⟩
  set t := ‖u i‖ / v i with ht
  have t0 : 0 < t := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hi₀) (hv i₀)) (hi i₀ (mem_univ _))
  have le : ∀ j, ‖u j‖ ≤ t * v j := fun j => (div_le_iff₀ (hv j)).1 (hi j (mem_univ _))
  have eq : ‖u i‖ = t * v i := by rw [ht, div_mul_cancel₀ _ (hv i).ne']
  have h1 : ‖μ‖ * ‖u i‖ ≤ ρ * ‖u i‖ := by
    calc ‖μ‖ * ‖u i‖ = ‖∑ j, (M i j : ℂ) * u j‖ := by rw [e i, norm_mul]
      _ ≤ ∑ j, ‖(M i j : ℂ) * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j, t * (M i j * v j) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 i j)]
        calc M i j * ‖u j‖ ≤ M i j * (t * v j) := mul_le_mul_of_nonneg_left (le j) (h0 i j)
          _ = t * (M i j * v j) := by ring
      _ = ρ * ‖u i‖ := by rw [← mul_sum, h i, eq]; ring
  exact le_of_mul_le_mul_right h1 (by rw [eq]; exact mul_pos t0 (hv i))

/-- The matrix of moves of Table 2 within `{1, A, C, D}`, in this order. -/
noncomputable def moves : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / pA, 0, 0;
     0, aA, 0, aD;
     2 - √3, 0, (√3 - 1) / 2, 0;
     0, dA, dC, 0]

/-- `φ` at the four beliefs. -/
noncomputable def movesVec : Fin 4 → ℝ := ![phi4 1, phi4 pA, phi4 pC, phi4 pD]

theorem moves_nonneg : ∀ i j, 0 ≤ moves i j := by
  have h1 := ia_bd; have h2 := aA_bd; have h3 := aD_bd; have h4 := w_bd; have h5 := dA_bd
  have h6 := dC_bd
  have e : 1 / pA = ia := rfl
  have a1 : 0 ≤ 1 / pA := by rw [e]; linarith [h1.1]
  have a2 : 0 ≤ aA := by linarith [h2.1]
  have a3 : 0 ≤ aD := by linarith [h3.1]
  have a4 : 0 ≤ 2 - √3 := by show 0 ≤ 2 - w; linarith [h4.2]
  have a5 : 0 ≤ (√3 - 1) / 2 := by show 0 ≤ (w - 1) / 2; linarith [h4.1]
  have a6 : 0 ≤ dA := by linarith [h5.1]
  have a7 : 0 ≤ dC := by linarith [h6.1]
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | assumption

theorem movesVec_pos : ∀ i, 0 < movesVec i := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have h1 := f1_bd; have h2 := fC_bd; have h3 := fD_bd
  have a1 : 0 < phi4 1 := by rw [v1]; linarith [h1.1]
  have a2 : 0 < phi4 pA := by rw [vA]; exact one_pos
  have a3 : 0 < phi4 pC := by rw [vC]; linarith [h2.1]
  have a4 : 0 < phi4 pD := by rw [vD]; linarith [h3.1]
  intro i
  fin_cases i <;> assumption

theorem moves_eigen : ∀ i, ∑ j, moves i j * movesVec j = rate 4 * movesVec i := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have e1 : 0 * phi4 1 + 1 / pA * phi4 pA + 0 * phi4 pC + 0 * phi4 pD = rate 4 * phi4 1 := by
    rw [rate_four, v1, vA]; show 0 * f1 + ia * 1 + _ + _ = _; linear_combination -cost1
  have e2 : 0 * phi4 1 + aA * phi4 pA + 0 * phi4 pC + aD * phi4 pD = rate 4 * phi4 pA := by
    rw [rate_four, vA, vD]; linear_combination costA
  have e3 : (2 - √3) * phi4 1 + 0 * phi4 pA + (√3 - 1) / 2 * phi4 pC + 0 * phi4 pD
      = rate 4 * phi4 pC := by
    rw [rate_four, v1, vC]; show (2 - w) * f1 + _ + (w - 1) / 2 * fC + _ = _
    linear_combination costC
  have e4 : 0 * phi4 1 + dA * phi4 pA + dC * phi4 pC + 0 * phi4 pD = rate 4 * phi4 pD := by
    rw [rate_four, vA, vC, vD]; linear_combination costD
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- **`rate 4` is the top eigenvalue of the chain of Table 2**: it is an eigenvalue of the matrix of
moves, with the positive eigenvector `φ`, and no complex eigenvalue has a larger modulus. -/
theorem moves_top : (∀ i j, 0 ≤ moves i j) ∧ (∀ i, 0 < movesVec i) ∧
    (∀ i, ∑ j, moves i j * movesVec j = rate 4 * movesVec i) ∧
    ∀ μ : ℂ, (∃ u : Fin 4 → ℂ, u ≠ 0 ∧ ∀ i, ∑ j, (moves i j : ℂ) * u j = μ * u i) →
      ‖μ‖ ≤ rate 4 :=
  ⟨moves_nonneg, movesVec_pos, moves_eigen, fun _ ⟨_, hu, e⟩ =>
    norm_le_of_eigen moves_nonneg movesVec_pos moves_eigen hu e⟩

end Insider.Four
