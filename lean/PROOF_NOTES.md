# Where the Lean proofs differ from the paper

These are arguments used in the Lean files that differ from the ones in the paper, described in words. Most are simpler or give a better constant. Statement numbers are those of the paper.

### 3a. Theorem 13 without Schauder or Arzelà-Ascoli

The paper solves a perturbed problem with Schauder's fixed point theorem. An increasing sequence does the same job.

Let e(x) = min(1, x, m−x). For s > 0 put φ₀ = 0 and sφₙ₊₁ = Lφₙ + e. As L is monotone, the sequence increases.

1. **Solutions from supersolutions.** Suppose there is a bounded ψ ≥ 0 with Lψ + e ≤ sψ. By induction φₙ ≤ ψ for all n. Lemma 12, applied one interval after another, bounds the slopes of all φₙ together. So φₙ converges uniformly, and the limit φ solves sφ = Lφ + e. Call s *admissible* if there is a solution.
2. **Which s are admissible.** Every s > cos(π/m) is, with ψ a multiple of σ (Lemma 11). No s ≤ 1/4 is: Le ≥ e/4, so if φ ≥ 4n·e then φ ≥ 4(n+1)·e, and φ would be unbounded. Let r be the infimum of the admissible s. So 1/4 ≤ r ≤ cos(π/m).
3. **Solutions blow up near r.** Suppose the solutions for s near r stayed below a constant. Then they would have a common Lipschitz constant, so φ ≤ C·e with one C for all of them. For δ ≤ 1/(2C) we get L(2φ) + e = 2sφ − e ≤ (s−δ)·2φ. So s−δ is admissible, by step 1. For s close to r this is below r, a contradiction.
4. **The limit.** Take admissible sᵢ → r with solutions φᵢ whose sizes N(φᵢ) = φᵢ(1) + ... + φᵢ(m−1) tend to infinity. Then ψᵢ = φᵢ/N(φᵢ) solves sᵢψᵢ = Lψᵢ + e/N(φᵢ), is at most 1, and has slopes bounded independently of i. A limit φ satisfies Lφ = rφ and N(φ) = 1.

Lean theorems: `good_of_super`, `Good.lower`, `good_above`, `large_near`, `theorem13`.

### 3b. A shorter proof that the eigenfunction is positive (replaces Step 4)

Let w be one of the functions ψᵢ above. Inside (0,m) we have Lw < w, because sᵢ < 1.

**Contact chords.** Fix k. Among all chords of w from a point p in [k−1,k] to a point q in [k+1,k+2] (inside [0,m]), take the one that is lowest at k + 1/2. Being lowest, it lies below w on [k−1,k] and on [k+1,k+2]. It also lies below w on [k,k+1]. Otherwise lower it until it just touches w from below at some x in I_k. It is then below w on the whole of [k−1,k+2], so averaging over any lossless plan gives Lw(x) ≥ w(x), a contradiction. For the same reason the chord does not touch w inside I_k. So it touches at some p < k and some q > k+1, except that p = 0 when k = 0 and q = m when k = m−1.

**Slopes go down.** Let ℓₖ be this chord and sₖ its slope. The right contact point of ℓₖ₋₁ and the left contact point of ℓₖ both lie where the two chords can be compared. At the first, ℓₖ₋₁ = w ≥ ℓₖ. At the second, ℓₖ = w ≥ ℓₖ₋₁. So sₖ ≤ sₖ₋₁.

**The limit.** Contact points and slopes are bounded, so they converge along a subsequence. For the limit φ we get chords ℓₖ ≤ φ on [k−1,k+2], touching φ at some pₖ ≤ k and some qₖ ≥ k+1, with s₀ ≥ s₁ ≥ ... ≥ sₘ₋₁. Now suppose Lφ = rφ with r > 0, and φ is not zero at all whole numbers.

- *s₀ > 0.* Here p₀ = 0, so ℓ₀(X) = s₀X. If s₀ ≤ 0, then all slopes are at most 0. Then φ(q₀) = s₀q₀ ≤ 0, so φ(q₀) = 0. If φ(qₖ) = 0, then ℓₖ₊₁ is at most 0 at qₖ, hence at most 0 at qₖ₊₁ ≥ qₖ, so φ(qₖ₊₁) = 0 too. So φ has a zero in every [k+1,k+2], and at 0. Every whole number j can then be split between two zeros at distance at most 1, which gives rφ(j) = Lφ(j) = 0, a contradiction.
- *No zeros.* So φ(X) ≥ s₀X > 0 on (0,2]. Suppose φ > 0 on (0,k] for some k ≥ 2 and φ(x) = 0 for some x in (k,k+1] with x < m. The chord ℓₖ is non-negative at pₖ ≤ k and at qₖ ≥ k+1, and at most 0 at x. If x < k+1 this forces ℓₖ = 0 everywhere. If x = k+1, it gives sₖ ≤ 0, and the next chord gives sₖ ≥ sₖ₊₁ ≥ 0 in the same way, so again ℓₖ = 0. Then φ(pₖ) = 0 with pₖ in [k−1,k], a contradiction.
- *Slopes at the ends.* φ ≥ s₀X near 0. The last chord ends at φ(m) = 0 and starts at a point where φ > 0, so φ ≥ |sₘ₋₁|(m−X) near m. This is what Theorem 1 needs for W ≤ Cφ, so the separate argument in its proof is no longer needed.

The small numbers q, c₃ and h in the paper's Step 4(iii) disappear, and there is no left-right case split.

Lean theorems: `exists_contact`, `slope_order`, `Chords.limit`, `Chords.positive`.

### 3c. Lemma 7 without Sion's theorem

For 0 < z < 1, let M be the maximum of φ. A plan that satisfies (P1) and (P2) but has a wrong average can be corrected by mixing in a pure split. This costs at most N = M/z + M/(1−z) for each unit of error. So a charge of N for each unit of error never pays. The set of (excess in P1, excess in P2, cost with this charge) that plans can beat is convex and open. One separating hyperplane gives the multipliers. No compactness and no limit R → ∞ is needed. Lean theorems: `penalty`, `strong_duality`.

### 3d. Smaller points

- **Lemma 7, bounds.** The paper halves the excess of a over M again and again. One step is enough: replace a by M and λ(t) by λ(t) + (a−M)t. On [1,2] the right side of (D+) is then at most 0. The bound on b also needs only one step (theorem `Mult.bounded`).
- **Lemma 10.** An explicit constant works for every m ≥ 3, with no separate case m = 3: W − V₁ ≥ min(x, m−x)/(2m) (theorem `lemma10`).
- **Lemma 11.** With e(x) = min(1, x, m−x), Le ≥ e/4 for every m ≥ 3 (theorem `trap_super`). So r_m ≥ 1/4, which is better than the paper's 1/(2m).
- **Lemma 12.** The left slope is at least −2M, not only −3M. Move the weight of bid k+1 to the point k instead of removing it and rescaling (theorem `LAt_left`).
- **Theorem 15.** The paper gets the straight pieces of φ on the first and last interval from convex envelopes. Lean uses a short iteration (theorem `straight_ends`). The facts about top eigenvalues are proved from compactness alone (theorem `topEig_spec`).
- **Theorem 17.** A and r₄ come from the intermediate value theorem in tiny intervals, and every other number is a formula in them. The inequalities are checked by an interval calculator that is itself proved correct (`Four/Interval.lean`). The polynomial of degree 24 comes from a Bezout determinant. It cannot be factorised because its value at −110 is a prime with 53 digits, while all its complex roots are smaller than 7 in size (`Four/Murty.lean`, `Four/BigPrime.lean`).
- **Table 3.** Lean does not follow the solver. It checks each line and each kink in the certificates with Lemma 2 and one insider plan, and uses that V_n is concave (`Values/Checker.lean`).
