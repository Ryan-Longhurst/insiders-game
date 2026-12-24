/-
Rate certificate for m = 3. Written by `tools/make_certificates.py` from the file
`certificates/rates/m3.json`; checked here by Lean.
-/
import Insider.Certificate
import Mathlib.Tactic.IntervalCases

namespace Insider

/-- The certificate for `m = 3`. -/
def cert3 : RateCert where
  m := 3
  lo := 3660254037842/10000000000000
  hi := 3660254038479/10000000000000
  units := [
    { nodes := [(0, 0), (1, (7320508075689/10000000000000))],
      plans := [⟨0, 1, 0, 0, 0, 0⟩,
        ⟨0, (7320508075689/17320508075689), (10000000000000/17320508075689), 0, 0, (7320508075689/10000000000000)⟩],
      lines := [⟨0, (4641016151378/17320508075689), 0, 0⟩] },
    { nodes := [(0, (7320508075689/10000000000000)), ((7320508075689/10000000000000), (2320508075689/5000000000000)), (1, 1)],
      plans := [⟨(7320508075689/17320508075689), (10000000000000/17320508075689), 0, 1, (7320508075689/10000000000000), 0⟩,
        ⟨(928203230182701019444200655752824721/3464101615137800000000000000000000000), (126794919265071524227067/346410161513780000000000), (73205080749569491924311/200000000000000000000000), 1, (7320508075689/10000000000000), 1⟩,
        ⟨0, (10000000000000/12679491924311), (2679491924311/12679491924311), 0, (7320508075689/10000000000000), 1⟩],
      lines := [⟨(2679491924311/10000000000000), (-334936490539/2500000000000), (4019237886467/10000000000000), 0⟩,
        ⟨(-732050807569/2000000000000), (7320508075689/10000000000000), 0, (10980762113533/10000000000000)⟩] },
    { nodes := [(0, 1), (1, 0)],
      plans := [⟨(10000000000000/12679491924311), (2679491924311/12679491924311), 0, (2679491924311/10000000000000), 1, 0⟩,
        ⟨0, 1, 0, 0, 1, 0⟩],
      lines := [⟨(7320508075689/20000000000000), (-7320508075689/20000000000000), 0, 0⟩] }]

/-! The checks, carried out by the Lean kernel itself (`decide +kernel`, not `native_decide`),
one unit interval at a time to save memory. -/

theorem cert3_unit0 : cert3.checkUnit 0 = true := by decide +kernel
theorem cert3_unit1 : cert3.checkUnit 1 = true := by decide +kernel
theorem cert3_unit2 : cert3.checkUnit 2 = true := by decide +kernel

theorem cert3_check : cert3.check = true := by
  refine RateCert.check_of (by decide +kernel) fun k hk => ?_
  have hk' : k < 3 := hk
  interval_cases k
  exacts [cert3_unit0, cert3_unit1, cert3_unit2]

/-- There are a function `ψ`, positive inside `(0,3)`, and constants `a, b > 0` such that
`a lo^n ψ(x) ≤ W(x) - V_n(x) ≤ b hi^n ψ(x)` for all `n ≥ 1` and all `x` in `[0,3]`, where
`lo` and `hi` are the two decimals below. -/
theorem rate3 : RateBetween 3 0.3660254037842 0.3660254038479 :=
  RateCert.rateBetween cert3_check rfl
    (by rw [show cert3.lo = 3660254037842/10000000000000 from rfl]; norm_num)
    (by rw [show cert3.hi = 3660254038479/10000000000000 from rfl]; norm_num)

end Insider
