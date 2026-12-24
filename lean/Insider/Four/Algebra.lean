/-
The exact identities of the section "Four bids": averages and costs of the plans, the points where
a constraint of Lemma 7 is tight, and `λ = r φ` at the ends of every piece.
Written by a script, which found the coefficients; Lean checks each identity.
-/
import Insider.Four.Numbers

namespace Insider.Four

theorem n_w : w ≠ 0 := by have := w_bd; intro h; linarith [this.1]
theorem n_A : pA ≠ 0 := by have := pA_bd; intro h; linarith [this.1]
theorem n_r : r ≠ 0 := by have := r_bd; intro h; linarith [this.1]
theorem n_A1 : pA - 1 ≠ 0 := by have := pA_bd; intro h; linarith [this.1]
theorem n_A2 : 2 - pA ≠ 0 := by have := pA_bd; intro h; linarith [this.2]
theorem n_B2 : 2 - pB ≠ 0 := by have := pB_bd; intro h; linarith [this.2]
theorem n_N : pN ≠ 0 := by have := pN_bd; intro h; linarith [this.1]
theorem n_aD : aD ≠ 0 := by have := aD_bd; intro h; linarith [this.1]
theorem n_rw : 2 * r - w + 1 ≠ 0 := by
  have := r_bd; have := w_bd; intro h; linarith [r_bd.1, w_bd.2]
theorem n_KD : 2*pN*(2-pA) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero n_N) n_A2
theorem n_KE : 2*(2-pB) ≠ 0 := mul_ne_zero two_ne_zero n_B2
theorem n_KA : (pA-1)*(r*(2*(2-pA)))*((2*r-w+1)*(r*pA)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero n_A1 (mul_ne_zero n_r (mul_ne_zero two_ne_zero n_A2)))
    (mul_ne_zero n_rw (mul_ne_zero n_r n_A))
theorem n_KC : w*r ≠ 0 := mul_ne_zero n_w n_r

theorem eaD : aD*(pA-1) = pN :=
  mul_left_cancel₀ n_A1 (by linear_combination (pN) * e_aD + (0-aD) * e_pD + (aD) * e_pN : (pA-1) * (aD*(pA-1)) = (pA-1) * (pN))

theorem meanA : aA*pA+aD*pD = pA :=
  by linear_combination (pA) * e_aA + (1) * e_aD + (0-1) * eaD + (-1) * e_pN

theorem meanC : (2-w)*1+(w-1)/2*pC+(w-1)/2*4 = pC :=
  by linear_combination (1/2*w - 3/2) * e_pC + (1/2) * hw

theorem meanD : dA*pA+dC*pC+d4*4 = pD :=
  mul_left_cancel₀ n_KD (by linear_combination (2*pN*(2-pA)*pC) * e_dC + (pN*(2-pA)*(4-pC)) * e_d4 + (2*pN*(pA-pC)) * e_dA + (2*(2-pA)*2-(2-pA)*2-(2-pA)*pC-2*(pA-pC)) * e_pD + (-4*pC*pA + 2*pC + 14*pA - 16) * e_pN + (-2*pA*pA*pA + 3*pA*pA + 2*pA - 2) * e_pC + (-1) * hG : (2*pN*(2-pA)) * (dA*pA+dC*pC+d4*4) = (2*pN*(2-pA)) * (pD))

theorem meanB : bA*pA+bC*pC = pB :=
  mul_left_cancel₀ n_w (by linear_combination (w*pA) * e_bA + (pC-pA) * e_bC + (pB - 1) * e_pC + (1) * e_pB : (w) * (bA*pA+bC*pC) = (w) * (pB))

theorem mean2 : (1-w/3)*1+w/3*pC = 2 :=
  by linear_combination (1/3*w) * e_pC + (1/3) * hw

theorem meanE : eB*pB+eC*pC+e4*4 = pE :=
  mul_left_cancel₀ n_KE (by linear_combination (2*(2-pB)*pC) * e_eC + ((2-pB)*(4-pC)) * e_e4 + (2*(pB-pC)) * e_eB + (1) * e_pE : (2*(2-pB)) * (eB*pB+eC*pC+e4*4) = (2*(2-pB)) * (pE))

theorem cost1 : r*f1 = ia :=
  mul_left_cancel₀ n_A (by linear_combination (1) * e_f1 + (0-1) * e_ia : (pA) * (r*f1) = (pA) * (ia))

theorem costC : (2-w)*f1+(w-1)/2*fC = r*fC :=
  by linear_combination (-1/2) * e_fC

theorem fC_eq : fC*((2*r-w+1)*(r*pA)) = 2*(2-w) :=
  by linear_combination (r*pA) * e_fC + (-2*w + 4) * e_f1

theorem NdA : pN*(dA*(2-pA)) = pA*pA-3 :=
  by linear_combination (pN) * e_dA + (-1) * e_pD + (3) * e_pN

theorem fD_eq : fD*r*(2*pN*(2-pA)) = 2*(pA*pA-3)+(2*pN*(2-pA)-2*(pA*pA-3)-(2-pA)*(2-pA))*fC :=
  by linear_combination (2*pN*(2-pA)) * e_fD + (2*pN*(2-pA)*fC) * e_dC + (2-2*fC) * NdA + (0-pN*(2-pA)*fC) * e_d4 + (fC*pA - 2*fC) * e_pD + (-2*fC*pA + 4*fC) * e_pN

theorem costA : aA+aD*fD = r :=
  mul_left_cancel₀ n_KA (by linear_combination ((pA-1)*(r*(2*(2-pA)))*((2*r-w+1)*(r*pA))) * e_aA + ((r*(2*(2-pA)))*((2*r-w+1)*(r*pA))*(fD-1)) * eaD + ((2*r-w+1)*(r*pA)) * fD_eq + (2*pN*(2-pA)-2*(pA*pA-3)-(2-pA)*(2-pA)) * fC_eq + (0-1) * hH + (4*r*r*r*pA*pA - 8*r*r*r*pA - 2*r*r*pA*pA*w + 2*r*r*pA*pA + 4*r*r*pA*w - 4*r*r*pA + 4*pA*w - 8*pA - 8*w + 16) * e_pN : ((pA-1)*(r*(2*(2-pA)))*((2*r-w+1)*(r*pA))) * (aA+aD*fD) = ((pA-1)*(r*(2*(2-pA)))*((2*r-w+1)*(r*pA))) * (r))

theorem costB : bA+bC*fC = r*fB :=
  by linear_combination (-1) * e_fB

theorem costD : dA+dC*fC = r*fD :=
  by linear_combination (-1) * e_fD

theorem costE : eB*fB+eC*fC = r*fE :=
  by linear_combination (-1) * e_fE

theorem cost2 : (1-w/3)*f1+w/3*fC = r*f2 :=
  mul_left_cancel₀ n_w (by linear_combination (0-1) * e_f2 + (1/3*fC - 1/3*f1) * hw : (w) * ((1-w/3)*f1+w/3*fC) = (w) * (r*f2))

theorem cost3 : f2/2 = r*f3 :=
  by linear_combination (-1/2) * e_f3

theorem col : 2*fC = (4-pC)*f2 :=
  mul_left_cancel₀ n_KC (by linear_combination (0-2*w) * costC + (0-(4-pC)) * e_f2 + (fC + f1*w - f1) * e_pC + (fC - f1) * hw : (w*r) * (2*fC) = (w*r) * ((4-pC)*f2))

theorem lineD : fD = a1+(ia-a1)*pD :=
  mul_left_cancel₀ n_aD (by linear_combination (1) * costA + (a1) * e_aD + (0-ia) * meanA + (0-1) * e_a1 + (aA-1) * e_ia + (2) * e_a1 : (aD) * (fD) = (aD) * (a1+(ia-a1)*pD))

theorem t012 : 1-(0)-(ia)*pA-(0)*((pA-1)-(pA-1))-(0)*(0-(pA-1)) = 0 :=
  by linear_combination (-1) * e_ia

theorem t100 : 0-(a1)-(ia-a1)*0-(a1)*(0-(1-0))-(0)*((2-0)-(1-0)) = 0 :=
  by ring

theorem t112 : 1-(a1)-(ia-a1)*pA-(a1)*((pA-1)-0)-(0)*((2-pA)-0) = 0 :=
  by linear_combination (-1) * e_ia

theorem t126 : fD-(a1)-(ia-a1)*pD-(a1)*((pD-2)-(pD-2))-(0)*(0-(pD-2)) = 0 :=
  by linear_combination (1) * lineD

theorem t200 : 0-(fC-sg*pC-2*b2)-(sg+b2)*0-(a2)*(0-(1-0))-(b2)*((2-0)-(1-0)) = 0 :=
  by linear_combination (1) * e_b2

theorem t212 : 1-(fC-sg*pC-2*b2)-(sg+b2)*pA-(a2)*((pA-1)-0)-(b2)*((2-pA)-0) = 0 :=
  by linear_combination (-1) * e_a2

theorem t225 : fC-(fC-sg*pC-2*b2)-(sg+b2)*pC-(a2)*((pC-2)-(pC-2))-(b2)*(0-(pC-2)) = 0 :=
  by ring

theorem t226 : fD-(fC-sg*pC-2*b2)-(sg+b2)*pD-(a2)*((pD-2)-(pD-2))-(b2)*(0-(pD-2)) = 0 :=
  by linear_combination (-1) * e_sg

theorem t300 : 0-(f1-ta+a3-2*b3)-(ta-a3+b3)*0-(a3)*(0-(1-0))-(b3)*((2-0)-(1-0)) = 0 :=
  by linear_combination (1) * e_b3

theorem t301 : f1-(f1-ta+a3-2*b3)-(ta-a3+b3)*1-(a3)*(0-(1-1))-(b3)*((2-1)-(1-1)) = 0 :=
  by ring

theorem t311 : f1-(f1-ta+a3-2*b3)-(ta-a3+b3)*1-(a3)*((1-1)-0)-(b3)*((2-1)-0) = 0 :=
  by ring

theorem t312 : 1-(f1-ta+a3-2*b3)-(ta-a3+b3)*pA-(a3)*((pA-1)-0)-(b3)*((2-pA)-0) = 0 :=
  by linear_combination (-1) * e_ta

theorem t325 : fC-(f1-ta+a3-2*b3)-(ta-a3+b3)*pC-(a3)*((pC-2)-(pC-2))-(b3)*(0-(pC-2)) = 0 :=
  by linear_combination (a3 - ta) * e_pC + (1) * e_a3 + (ta) * e_pC

theorem t401 : f1-(f1-mu+2*a4)-(mu-a4)*1-(a4)*((1-1)-(2-1))-(0)*((3-1)-(2-1)) = 0 :=
  by ring

theorem t411 : f1-(f1-mu+2*a4)-(mu-a4)*1-(a4)*(0-(2-1))-(0)*((3-1)-(2-1)) = 0 :=
  by ring

theorem t425 : fC-(f1-mu+2*a4)-(mu-a4)*pC-(a4)*((pC-2)-0)-(0)*((3-pC)-0) = 0 :=
  by linear_combination (-mu) * e_pC + (-1) * e_mu

theorem t439 : 0-(f1-mu+2*a4)-(mu-a4)*4-(a4)*((4-3)-(4-3))-(0)*(0-(4-3)) = 0 :=
  by linear_combination (1) * e_a4

theorem t501 : f1-(f1-ta+2*a5-b5)-(ta-a5)*1-(a5)*((1-1)-(2-1))-(b5)*((3-1)-(2-1)) = 0 :=
  by ring

theorem t511 : f1-(f1-ta+2*a5-b5)-(ta-a5)*1-(a5)*(0-(2-1))-(b5)*((3-1)-(2-1)) = 0 :=
  by ring

theorem t512 : 1-(f1-ta+2*a5-b5)-(ta-a5)*pA-(a5)*(0-(2-pA))-(b5)*((3-pA)-(2-pA)) = 0 :=
  by linear_combination (-1) * e_ta

theorem t525 : fC-(f1-ta+2*a5-b5)-(ta-a5)*pC-(a5)*((pC-2)-0)-(b5)*((3-pC)-0) = 0 :=
  by linear_combination (b5 - ta) * e_pC + (1) * e_b5 + (ta) * e_pC

theorem t539 : 0-(f1-ta+2*a5-b5)-(ta-a5)*4-(a5)*((4-3)-(4-3))-(b5)*(0-(4-3)) = 0 :=
  by linear_combination (1) * e_a5

theorem t612 : 1-(1-tb*pA+2*a6-b6)-(tb-a6)*pA-(a6)*(0-(2-pA))-(b6)*((3-pA)-(2-pA)) = 0 :=
  by ring

theorem t613 : fB-(1-tb*pA+2*a6-b6)-(tb-a6)*pB-(a6)*(0-(2-pB))-(b6)*((3-pB)-(2-pB)) = 0 :=
  by linear_combination (-1) * e_tb

theorem t625 : fC-(1-tb*pA+2*a6-b6)-(tb-a6)*pC-(a6)*((pC-2)-0)-(b6)*((3-pC)-0) = 0 :=
  by linear_combination (b6 - tb) * e_pC + (1) * e_b6 + (tb) * e_pC

theorem t639 : 0-(1-tb*pA+2*a6-b6)-(tb-a6)*4-(a6)*((4-3)-(4-3))-(b6)*(0-(4-3)) = 0 :=
  by linear_combination (1) * e_a6

theorem t703 : fB-(fB-rh*pB-b7)-(rh)*pB-(0)*((1-pB)-(2-pB))-(b7)*((3-pB)-(2-pB)) = 0 :=
  by ring

theorem t704 : f2-(fB-rh*pB-b7)-(rh)*2-(0)*((1-2)-(2-2))-(b7)*((3-2)-(2-2)) = 0 :=
  by linear_combination (-1) * e_rh

theorem t713 : fB-(fB-rh*pB-b7)-(rh)*pB-(0)*(0-(2-pB))-(b7)*((3-pB)-(2-pB)) = 0 :=
  by ring

theorem t714 : f2-(fB-rh*pB-b7)-(rh)*2-(0)*(0-(2-2))-(b7)*((3-2)-(2-2)) = 0 :=
  by linear_combination (-1) * e_rh

theorem t724 : f2-(fB-rh*pB-b7)-(rh)*2-(0)*((2-2)-0)-(b7)*((3-2)-0) = 0 :=
  by linear_combination (-1) * e_rh

theorem t725 : fC-(fB-rh*pB-b7)-(rh)*pC-(0)*((pC-2)-0)-(b7)*((3-pC)-0) = 0 :=
  by linear_combination (1/2*pC - 1) * e_b7 + (1/2*pC - 2) * e_rh + (1/2) * col

theorem t739 : 0-(fB-rh*pB-b7)-(rh)*4-(0)*((4-3)-(4-3))-(b7)*(0-(4-3)) = 0 :=
  by linear_combination (1) * e_b7

theorem t804 : f2-(2*f2)-(0-h2)*2-(0)*((2-2)-(3-2))-(0)*((4-2)-(3-2)) = 0 :=
  by linear_combination (1) * e_h2

theorem t805 : fC-(2*f2)-(0-h2)*pC-(0)*((2-pC)-(3-pC))-(0)*((4-pC)-(3-pC)) = 0 :=
  by linear_combination (1/2*pC) * e_h2 + (1/2) * col

theorem t814 : f2-(2*f2)-(0-h2)*2-(0)*((2-2)-(3-2))-(0)*((4-2)-(3-2)) = 0 :=
  by linear_combination (1) * e_h2

theorem t815 : fC-(2*f2)-(0-h2)*pC-(0)*((2-pC)-(3-pC))-(0)*((4-pC)-(3-pC)) = 0 :=
  by linear_combination (1/2*pC) * e_h2 + (1/2) * col

theorem t824 : f2-(2*f2)-(0-h2)*2-(0)*(0-(3-2))-(0)*((4-2)-(3-2)) = 0 :=
  by linear_combination (1) * e_h2

theorem t825 : fC-(2*f2)-(0-h2)*pC-(0)*(0-(3-pC))-(0)*((4-pC)-(3-pC)) = 0 :=
  by linear_combination (1/2*pC) * e_h2 + (1/2) * col

theorem t839 : 0-(2*f2)-(0-h2)*4-(0)*((4-3)-0)-(0)*((4-4)-0) = 0 :=
  by linear_combination (2) * e_h2

theorem end01 : (0)+(ia)*1 = r*f1 :=
  by linear_combination (0-ia) * t012 + (0-1) * cost1 + (-ia) * e_ia

theorem end10 : (a1)+(ia-a1)*1 = r*f1 :=
  by linear_combination (0-(1-ia)) * t100 + (0-ia) * t112 + (0-1) * cost1 + (-ia) * e_ia

theorem end11 : (a1)+(ia-a1)*pA = r*1 :=
  by linear_combination (0-(2-pA)) * t100 + (0-aA) * t112 + (0-aD) * t126 + (1) * costA + (0-((ia-a1)+(a1)-(0))) * meanA + (a1) * e_aD

theorem end20 : (fC-sg*pC-2*b2)+(sg+b2)*pA = r*1 :=
  by linear_combination (0-(2-pA)) * t200 + (0-aA) * t212 + (0-aD) * t226 + (1) * costA + (0-((sg+b2)+(a2)-(b2))) * meanA + (a2) * e_aD + (a2 + sg*pC - fC) * e_aA

theorem end21 : (fC-sg*pC-2*b2)+(sg+b2)*pB = r*fB :=
  by linear_combination (0-(2-pB)) * t200 + (0-bA) * t212 + (0-bC) * t225 + (1) * costB + (0-((sg+b2)+(a2)-(b2))) * meanB + (a2 + sg*pC - fC) * e_bA + (a2*bC) * e_pC + (a2) * e_bC

theorem end30 : (f1-ta+a3-2*b3)+(ta-a3+b3)*pB = r*fB :=
  by linear_combination (0-(2-pB)) * t300 + (0-bA) * t312 + (0-bC) * t325 + (1) * costB + (0-((ta-a3+b3)+(a3)-(b3))) * meanB + (ta - f1) * e_bA + (a3*bC) * e_pC + (a3) * e_bC

theorem end31 : (f1-ta+a3-2*b3)+(ta-a3+b3)*2 = r*f2 :=
  by linear_combination (0-(1-w/3)) * t311 + (0-(w/3)) * t325 + (1) * cost2 + (0-((ta-a3+b3)+(a3)-(b3))) * mean2 + (1/3*a3*w) * e_pC + (1/3*a3) * hw

theorem end40 : (f1-mu+2*a4)+(mu-a4)*2 = r*f2 :=
  by linear_combination (0-(1-w/3)) * t411 + (0-(w/3)) * t425 + (1) * cost2 + (0-((mu-a4)+(a4)-(0))) * mean2

theorem end41 : (f1-mu+2*a4)+(mu-a4)*pC = r*fC :=
  by linear_combination (0-(2-w)) * t411 + (0-((w-1)/2)) * t425 + (0-((w-1)/2)) * t439 + (1) * costC + (0-((mu-a4)+(a4)-(0))) * meanC + (-a4) * e_pC

theorem end50 : (f1-ta+2*a5-b5)+(ta-a5)*pC = r*fC :=
  by linear_combination (0-(2-w)) * t511 + (0-((w-1)/2)) * t525 + (0-((w-1)/2)) * t539 + (1) * costC + (0-((ta-a5)+(a5)-(b5))) * meanC + (-a5 + b5) * e_pC

theorem end51 : (f1-ta+2*a5-b5)+(ta-a5)*pD = r*fD :=
  by linear_combination (0-dA) * t512 + (0-dC) * t525 + (0-d4) * t539 + (1) * costD + (0-((ta-a5)+(a5)-(b5))) * meanD + (a5 - b5 + 1/2*ta - 1/2*f1) * e_d4 + (b5) * e_dA + (-2*b5 + ta - f1) * e_dC + (b5 - 1/2*ta + 1/2*f1) * e_d4

theorem end60 : (1-tb*pA+2*a6-b6)+(tb-a6)*pD = r*fD :=
  by linear_combination (0-dA) * t612 + (0-dC) * t625 + (0-d4) * t639 + (1) * costD + (0-((tb-a6)+(a6)-(b6))) * meanD + (a6 - b6 + 1/2*tb*pA - 1/2) * e_d4 + (b6 - tb) * e_dA + (-2*b6 + tb*pA - 1) * e_dC + (b6 - 1/2*tb*pA + 1/2) * e_d4 + (tb) * e_dA

theorem end61 : (1-tb*pA+2*a6-b6)+(tb-a6)*pE = r*fE :=
  by linear_combination (0-eB) * t613 + (0-eC) * t625 + (0-e4) * t639 + (1) * costE + (0-((tb-a6)+(a6)-(b6))) * meanE + (a6 - b6 + 1/2*tb*pA - 1/2) * e_e4 + (b6) * e_eB + (-2*b6 + tb*pA - 1) * e_eC + (b6 - 1/2*tb*pA + 1/2) * e_e4

theorem end70 : (fB-rh*pB-b7)+(rh)*pE = r*fE :=
  by linear_combination (0-eB) * t713 + (0-eC) * t725 + (0-e4) * t739 + (1) * costE + (0-((rh)+(0)-(b7))) * meanE + (-b7 + 1/2*rh*pB - 1/2*fB) * e_e4 + (b7 - rh) * e_eB + (-2*b7 + rh*pB - fB) * e_eC + (b7 - 1/2*rh*pB + 1/2*fB) * e_e4 + (rh) * e_eB

theorem end71 : (fB-rh*pB-b7)+(rh)*3 = r*f3 :=
  by linear_combination (0-(1/2)) * t724 + (0-(1/2)) * t739 + (1) * cost3

theorem end80 : (2*f2)+(0-h2)*3 = r*f3 :=
  by linear_combination (0-(1/2)) * t824 + (0-(1/2)) * t839 + (1) * cost3

end Insider.Four
