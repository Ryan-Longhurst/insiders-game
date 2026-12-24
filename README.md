# The insider's game

How should someone with inside information trade without giving it away?

This repository has exact solutions of a small repeated bidding game, and computer checks for a proof about how quickly an insider's advantage settles down as the game gets longer.

> **Status.** The results are written up in [the paper](paper/insider.pdf). Every theorem and table in it has been **checked by the proof assistant [Lean](lean/README.md)**. The paper has not been refereed. One earlier paper, Sandomirskaia (2017), could be read only in abstract, so what we say about it rests on the abstract and on two surveys.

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

### The Lean proofs

[Lean](https://lean-lang.org) is a program that checks every step of a proof. The folder `lean/` holds machine-checked proofs of every theorem in the paper, the exact solutions, the ranges for r_m below and the insider strategies for 5, 6 and 7 bids. It also proves that V_n is the value of the actual game with strategies. The [README there](lean/README.md) matches each result to its Lean theorem, says what is not covered, and explains how to build it. Lean cannot tell whether its definitions match the paper, so that comparison is still left to a reader.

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

### Not proved

- That for every m the rate r_m is reached exactly by an insider who moves between finitely many beliefs. We prove only that such strategies come as close as you like.
- That the gap divided by r_m^n settles to a limit.
- That the eigenfunction of L is unique up to scale.

The computations suggest all three.

## What each check does

| Script | What it checks | Method |
|---|---|---|
| `verify.py` | The exact solutions, for every p | Exact fractions, no other software |
| `verify_rates.py` | The ranges for r_m | Exact fractions, no other software |
| `scripts/three_bids.py` | The finite part of the proof for m = 3 | Exact arithmetic with sqrt(3) |
| `scripts/four_bids_upper.py` | m = 4: the insider cannot do better than the rate | Guaranteed error bounds |
| `scripts/four_bids_lower.py` | m = 4: the insider can reach the rate | Exact algebra and guaranteed error bounds |
| `scripts/chains.py` | Insider strategies for m = 5, 6, 7 | Guaranteed error bounds |
| `scripts/whole_game.py` | Solves the whole game at once and compares | Floating point |
| `scripts/corruption.py` | That `verify.py` rejects altered certificates | Test |
| `scripts/key_step.py` | The main step of the proof on random cases | Floating point, so evidence only |
| `scripts/rebuild.py` | That the certificates can be made again | Exact fractions |

The corruption test alters 60 certificates and 57 are rejected. The other 3 are insider plans changed in a way that earns exactly the same, so accepting them is correct.

The checks with guaranteed error bounds rely on [python-flint](https://github.com/flintlib/python-flint). The two main checkers do not.

## Layout

| Folder | Contents |
|---|---|
| `certificates/` | Saved solutions, rate ranges and strategies, with a note on the file formats |
| `src/` | The code that makes the certificates: `exact.py`, `operator_l.py`, `make_rates.py`. You do not need to trust it |
| `scripts/` | The checks listed above |
| `tests/` | The test suite |
| `lean/` | Machine-checked proofs of all the results, in Lean 4 |
| `paper/` | The paper: `insider.pdf` and its LaTeX source |

To solve a game yourself, for example m = 4 with 8 rounds: `python src/exact.py 4 8`.

## Use of AI

The code, the calculations, the proofs and the first drafts, including this page, were produced with Claude (Anthropic). That is one reason the checkers are short, separate from the solver, and easy to run. Separate Claude sessions refereed the proofs and the paper. They found no wrong theorem, but they did find gaps in the write-up, which have been fixed. The Lean proofs were also written by Claude, but Lean itself checks them. That check also caught a missing condition in one lemma, since corrected. Lean cannot judge whether the results are new or interesting, and no mathematician has refereed the paper.

## How to cite

See `CITATION.cff`. On GitHub, the "Cite this repository" button uses it.

## References

- B. De Meyer and A. Marino (2005). Cowles Foundation Discussion Paper 1535. [PDF](https://cowles.yale.edu/sites/default/files/2022-08/d1535.pdf)
- V. Domansky (2007). International Journal of Game Theory 36(2), 241 to 257. [doi:10.1007/s00182-007-0071-8](https://doi.org/10.1007/s00182-007-0071-8)
- V. Kreps (2009). Repeated games simulating exchange auction and recursive sequences. Journal of Computer and Systems Sciences International 48(4), 604 to 615. [doi:10.1134/S1064230709040145](https://doi.org/10.1134/S1064230709040145)
- V. Domansky, V. Kreps and M. Sandomirskaia (2013). A survey that includes the three-bid solution and the cos(pi/m)^n bound, in English. [PDF](https://publications.hse.ru/pubs/share/folder/jhkcax44qu/135684251.pdf)
- M. Sandomirskaia (2014). Vestnik of St Petersburg University, in Russian. [Article page](https://applmathjournal.spbu.ru/article/view/26097)
- M. Sandomirskaia (2017). Repeated bidding games with incomplete information and bounded values: on the exponential speed of convergence. International Game Theory Review 19(1). [doi:10.1142/S0219198916500171](https://doi.org/10.1142/S0219198916500171)
- V. Kreps (2019). A later survey, in English. Automation and Remote Control 80(2), 362 to 379. [doi:10.1134/S0005117919020139](https://doi.org/10.1134/S0005117919020139)
