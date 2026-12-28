# The insider's game: the exact rate at which a secret stops paying

[Paper (PDF)](paper/insider.pdf) · [LaTeX source](paper/insider.tex) · [Lean proof](FORMALIZATION.md) · [Sources and audit](AUDIT.md) · [Checks](run_checks.py)

**Lean status:** full. Every theorem and table in the paper is proved in Lean 4, using only the standard axioms and no assumed theorem. [Lean source](lean/Insider/Full.lean) · [Scope and checks](FORMALIZATION.md)

**Result.** A share is worth 0 or m. An insider knows which, and trades against an opponent who knows only the odds. Over n rounds of bidding the insider can guarantee $`V_n`$, which rises to a known limit $`W`$. The error was known to be at most a constant times $`\cos(\pi/m)^n`$. For every $`m\ge3`$ we find its exact order. There are a number $`r_m`$, a function $`\varphi`$ that is positive strictly between 0 and m, and constants $`c,C>0`$ with

```math
c\,r_m^n\,\varphi(x)\ \le\ W(x)-V_n(x)\ \le\ C\,r_m^n\,\varphi(x)\qquad\text{for all } n\ge1,\ 0\le x\le m,
```

where $`x`$ is the expected worth of the share. The rate satisfies $`r_m<\cos(\pi/m)`$, so the old bound is never sharp. For four bids $`r_4=0.659837\ldots`$ is an algebraic number of degree 24.

## The game

A share is worth either 0 or m. The insider knows which. The opponent only knows the chance p that it is worth m.

In each of n rounds, both players bid a whole number from 0 to m-1 at the same time. The higher bidder buys one share from the other at their own bid. Equal bids mean no trade. One player's gain is the other's loss.

- **Both bids are announced after every round.** This matters. With 4 bids, 2 rounds and p = 1/2, hiding the losing bid would raise the insider's profit from 113/90 (about 1.256) to exactly 13/10.
- The share's worth stays secret until the end.
- Profits are added up over the rounds, and there is no limit on how much either player can buy or sell.

**V_n(p)** is the largest expected total profit over n rounds that the insider can guarantee. Bidding boldly makes money now, but it gives the secret away.

### A small example

Take m = 3, one round and p = 1/2. Suppose the insider bids 0 if the share is worth 0, and bids 1 or 2 with equal chance if it is worth 3. The insider's average profit is:

| Opponent bids | Share worth 0 | Share worth 3 | Average |
|---|---|---|---|
| 0 | 0 | (2 + 1)/2 = 3/2 | 3/4 |
| 1 | 1 | (0 + 1)/2 = 1/2 | 3/4 |
| 2 | 2 | (-1 + 0)/2 = -1/2 | 3/4 |

So the insider can guarantee 3/4. The opponent can also hold them to 3/4, by bidding 0 or 1 with equal chance. The insider then averages at most 1/2 if the share is worth 0 and at most 1 if it is worth 3. The two sides meet, so V_1(1/2) = 3/4 exactly.

With two rounds the insider does not get twice as much. The plan above reveals the secret in the first round, which leaves nothing to win in the second. The best guarantee is only 7/8, and it needs some bluffing: at times the insider bids 1 even though the share is worthless.

A **certificate** is this same argument written out for every p and every number of rounds: a strategy for each side, with matching results. Checking one is much easier than finding one.

## How the proof works

When many rounds remain, the insider can afford only plans that cost nothing in the endless game. There are many of these, and they differ in how fast they let the opponent learn the truth. An operator $`L`$ picks the best one: given a function that describes the error, it returns the smallest average error the insider can leave after one round.

The main step is an exact identity. Close to the limit, one round of the game acts on the error as $`L`$, with nothing left over. So the error shrinks by the same factor as $`L`$ shrinks its own positive eigenfunction $`\varphi`$, and that factor is $`r_m`$. The insider does better than the known strategy by keeping the opponent exactly indifferent between neighbouring bids, which leads to beliefs that are not whole numbers.

## Results

### Exact solutions, certified by computer

| Bids m | Rounds solved | V_n(1/2) for the most rounds |
|---|---|---|
| 3 | 1 to 10 | 26751/26752 |
| 4 | 1 to 8 | about 1.938349395432 |
| 5 | 1 to 5 | about 2.326702229218 |

The certificates hold exact fractions for **every** p, not only p = 1/2. Lean has checked all of them. The three-bid game was already solved for every number of rounds by V. Kreps (2009). It is here as a test case, and our values match the published ones.

### How fast the value settles

As n grows, V_n(p) rises towards a known limit W(p). At p = k/m the limit is k(m-k)/2, with straight lines in between (Domansky 2007; De Meyer and Marino 2005).

**Proved, and checked in Lean.** For every m >= 3 there is a number r_m between 0 and 1 such that, at each p strictly between 0 and 1, the gap W(p) - V_n(p) stays between two positive constants times r_m^n. The constants depend on p but not on n. So the gap shrinks at exactly the rate r_m. This rate is strictly below cos(pi/m).

The rate is the eigenvalue of a one-round operator L. Given a function that describes the gap, L(gap)(p) is the smallest average gap the insider can leave after one round, using only plans that lose nothing against W in that round. The rate is the factor by which L shrinks its own positive eigenfunction.

**Certified by computer.** The inequalities behind these ranges are checked in exact fractions by `verify_rates.py`. The ranges are also proved in Lean from start to finish.

| Bids m | r_m is at least | r_m is at most | cos(pi/m) |
|---|---|---|---|
| 3 | 0.3660254037842 | 0.3660254038479 | 0.5000 |
| 4 | 0.6598373727172 | 0.6598373727515 | 0.7071 |
| 5 | 0.7825922199764 | 0.7825922199984 | 0.8090 |
| 6 | 0.8492569180557 | 0.8492569193135 | 0.8660 |
| 7 | 0.8893261960192 | 0.8893261972537 | 0.9010 |

- **Three bids.** The rate is (sqrt(3)-1)/2. This follows from Kreps (2009) and is not new.
- **The last column is not new either.** Sandomirskaia (2014, 2017) showed that the gap is at most a constant times cos(pi/m)^n.
- **Four bids.** The rate is 0.659837372717374561..., a root of a polynomial of degree 24 that cannot be factorised. So it has no formula as simple as the three-bid one. This is proved in Lean.
- **Five to seven bids.** `scripts/chains.py` certifies explicit insider strategies whose rates lie inside the ranges above. They use 8, 23 and 42 beliefs. Lean has checked strategies whose beliefs are fractions extremely close to these, with the same rates to 15 decimals.

### What is still open

We have not proved:

- that for every m the rate r_m is reached exactly by an insider who moves between finitely many beliefs. We prove only that such strategies come as close as you like.
- that the gap divided by r_m^n settles to a limit.
- that the eigenfunction of L is unique up to scale.

The computations suggest all three.

## Check it yourself

The two main checkers need only Python, with nothing installed. They were tested with Python 3.12.

    python verify.py certificates/games/m3.json certificates/games/m4.json certificates/games/m5.json
    python verify_rates.py certificates/rates/m3.json certificates/rates/m4.json certificates/rates/m5.json certificates/rates/m6.json certificates/rates/m7.json

To run every quick check and get a pass or fail table (well under a minute, Python 3.12 or newer):

    python -m venv .venv
    source .venv/bin/activate          # on Windows: .venv\Scripts\activate
    pip install -r requirements.txt
    python run_checks.py

`python run_checks.py --full` also rebuilds every certificate from nothing. That took about a minute on a laptop. `python -m pytest` runs the test suite.

The Lean proofs take longer. From the main folder, with [`elan`](https://github.com/leanprover/elan) installed:

    (cd lean && lake exe cache get)
    bash scripts/verify_lean.sh

[FORMALIZATION.md](FORMALIZATION.md) explains each step.

## Scope and verification

The Lean proof passed compilation, an audit of the axioms behind every declaration, and a replay through Lean's kernel. The certificates are also checked in exact fractions by a separate Python program. Lean cannot tell whether its definitions match the paper or whether a result is new.

There has been no independent mathematical review and no refereeing. One earlier paper, Sandomirskaia (2017), could be read only in abstract. [AUDIT.md](AUDIT.md) records the sources, the earlier results and what each check covers.

The proofs, code, Lean files and first drafts were produced with Claude, an AI system made by Anthropic, in Ryan Longhurst's project.

## Layout

| Path | Contents |
|---|---|
| [`paper/`](paper/) | The paper and its LaTeX source |
| [`lean/`](lean/) | The Lean proofs |
| [`FORMALIZATION.md`](FORMALIZATION.md) | Each statement matched to its Lean theorem |
| [`AUDIT.md`](AUDIT.md) | Sources, earlier results, and what each check covers |
| [`certificates/`](certificates/) | Saved solutions, rate ranges and strategies |
| [`scripts/`](scripts/), [`tests/`](tests/) | The checks and the test suite |
| [`src/`](src/) | The code that makes the certificates. You do not need to trust it |

To solve a game yourself, for example m = 4 with 8 rounds: `python src/exact.py 4 8`.

## Citation

If you use this result, please cite Ryan Longhurst and [the paper](paper/insider.pdf), and credit the [original sources](AUDIT.md#statements-and-attribution) for the game and its limit. [CITATION.cff](CITATION.cff) has the details, and GitHub's "Cite this repository" button uses it. Released under the [MIT licence](LICENSE).
