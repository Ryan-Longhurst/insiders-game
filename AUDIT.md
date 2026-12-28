# Sources and audit

[Statement and scope](README.md) · [Paper](paper/insider.pdf) · [Lean proof](FORMALIZATION.md)

## Statements and attribution

| Statement | Source |
|---|---|
| The game with whole-number bids, and its limit W | De Meyer and Marino (2005), Domansky (2007) |
| The game with three bids solved for every n, and so its rate | V. Kreps (2009) |
| The error is at most a constant times cos(π/m)^n | Sandomirskaia (2014, 2017), and the 2013 survey |
| The exact order of the error for every m ≥ 4, with r_m < cos(π/m), by a method that covers every m ≥ 3 | This repository, as far as we know |
| The rate for four bids, and certified ranges for five to seven | This repository, as far as we know |
| Exact solutions for m = 4 up to 8 rounds and m = 5 up to 5 rounds | This repository, as far as we know |

**Limits of the search.** Kreps's 2019 survey describes the n-round game as open beyond the cases above. We found no later paper that settles it. We could not read the full text of Sandomirskaia (2017). What we say about it rests on its abstract and on the account in the 2019 survey.

## References

- B. De Meyer and A. Marino (2005). Cowles Foundation Discussion Paper 1535. [PDF](https://cowles.yale.edu/sites/default/files/2022-08/d1535.pdf)
- V. Domansky (2007). International Journal of Game Theory 36(2), 241 to 257. [doi:10.1007/s00182-007-0071-8](https://doi.org/10.1007/s00182-007-0071-8)
- V. Kreps (2009). Repeated games simulating exchange auction and recursive sequences. Journal of Computer and Systems Sciences International 48(4), 604 to 615. [doi:10.1134/S1064230709040145](https://doi.org/10.1134/S1064230709040145)
- V. Domansky, V. Kreps and M. Sandomirskaia (2013). A survey that includes the three-bid solution and the cos(pi/m)^n bound, in English. [PDF](https://publications.hse.ru/pubs/share/folder/jhkcax44qu/135684251.pdf)
- M. Sandomirskaia (2014). Vestnik of St Petersburg University, in Russian. [Article page](https://applmathjournal.spbu.ru/article/view/26097)
- M. Sandomirskaia (2017). Repeated bidding games with incomplete information and bounded values: on the exponential speed of convergence. International Game Theory Review 19(1). [doi:10.1142/S0219198916500171](https://doi.org/10.1142/S0219198916500171)
- V. Kreps (2019). A later survey, in English. Automation and Remote Control 80(2), 362 to 379. [doi:10.1134/S0005117919020139](https://doi.org/10.1134/S0005117919020139)

## Reviews

**24 December 2026.** Separate Claude sessions refereed the proofs and the paper. They found no wrong theorem, but they did find gaps in the write-up, which have been fixed. This is an internal AI review.

**24 December 2026.** The Lean proofs were completed. They caught a missing condition in one lemma: Lemma 7 needs its function to be Lipschitz, which is all the paper ever uses. The paper now says so, and Lean has a counterexample to the earlier wording.

There has been no independent mathematical review and no external refereeing.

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
