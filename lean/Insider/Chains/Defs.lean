/-
Section "Belief chains" of the paper: the definitions, to be compared with the paper by eye.

* `SPlan`  : a lossless plan (Definition 4) in which one bid may lead to several beliefs.
* `Chain`  : a finite non-empty set `F ⊂ (0,m)` with such a plan at each point, whose beliefs all
             lie in `F ∪ {0, m}`.
* `Chain.P`: the matrix of moves within `F`.
* `topEig` : the largest modulus of a complex eigenvalue (the spectral radius). That it is itself
             an eigenvalue is `topEig_spec` in `Insider/Chains/Perron.lean`.
-/
import Insider.Lossless
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Defs

open Finset

namespace Insider

/-- A lossless plan at `x ∈ I_k = [k, k+1]` (Definition 4), in the form where a bid may lead to
several beliefs in its own interval. The beliefs lie in the finite set `S`. The numbers `a X`,
`b X`, `c X` are the chances of making the bid `k-1`, `k`, `k+1` and then having the belief `X`.
With one belief per bid, `k - u`, `k + s` and `k + 1 + v`, the sum in `P1` is `C (1+v)` and the sum
in `P2` is `A u`, as in the paper. -/
structure SPlan (m k : ℕ) (x : ℝ) (S : Finset ℝ) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  k_lt : k < m
  x_mem : x ∈ Set.Icc (k : ℝ) (k + 1)
  a_nonneg : ∀ X ∈ S, 0 ≤ a X
  b_nonneg : ∀ X ∈ S, 0 ≤ b X
  c_nonneg : ∀ X ∈ S, 0 ≤ c X
  a_mem : ∀ X ∈ S, a X ≠ 0 → X ∈ Set.Icc ((k : ℝ) - 1) k
  b_mem : ∀ X ∈ S, b X ≠ 0 → X ∈ Set.Icc (k : ℝ) (k + 1)
  c_mem : ∀ X ∈ S, c X ≠ 0 → X ∈ Set.Icc ((k : ℝ) + 1) (k + 2)
  sum : ∑ X ∈ S, (a X + b X + c X) = 1
  mean : ∑ X ∈ S, (a X + b X + c X) * X = x
  P1 : ∑ X ∈ S, c X * (X - k) ≤ x - k
  P2 : ∑ X ∈ S, a X * (k - X) ≤ 1 - (x - k)
  low : k = 0 → ∀ X ∈ S, a X = 0
  high : k + 1 = m → ∀ X ∈ S, c X = 0

/-- The chance that the next belief is `X`. -/
def SPlan.w {m k : ℕ} {x : ℝ} {S : Finset ℝ} (Q : SPlan m k x S) (X : ℝ) : ℝ :=
  Q.a X + Q.b X + Q.c X

/-- The expected value of `φ` at the next belief. -/
def SPlan.cost {m k : ℕ} {x : ℝ} {S : Finset ℝ} (Q : SPlan m k x S) (φ : ℝ → ℝ) : ℝ :=
  ∑ X ∈ S, Q.w X * φ X

/-- A chain: a finite non-empty set `F ⊂ (0,m)` with a lossless plan at each point `x` of `F` whose
beliefs lie in `F ∪ {0, m}`. (`k x` says which interval `I_k` containing `x` the plan is for. This
matters only at whole numbers, where the paper allows both.) -/
structure Chain (m : ℕ) where
  F : Finset ℝ
  nonempty : F.Nonempty
  inside : ∀ x ∈ F, 0 < x ∧ x < m
  k : F → ℕ
  plan : ∀ x : F, SPlan m (k x) x (insert 0 (insert (m : ℝ) F))

/-- The matrix of moves within `F`. -/
noncomputable def Chain.P {m : ℕ} (C : Chain m) : Matrix C.F C.F ℝ := Matrix.of fun x y => (C.plan x).w y

/-- `μ` is a complex eigenvalue of the real matrix `A`. -/
def IsEig {n : Type*} [Fintype n] (A : Matrix n n ℝ) (μ : ℂ) : Prop :=
  ∃ v : n → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i

/-- The spectral radius of `A`: the largest modulus of a complex eigenvalue. For a matrix with
entries `≥ 0` this is the top eigenvalue, see `topEig_spec`. -/
noncomputable def topEig {n : Type*} [Fintype n] (A : Matrix n n ℝ) : ℝ :=
  sSup {t : ℝ | ∃ μ : ℂ, IsEig A μ ∧ t = ‖μ‖}

end Insider
