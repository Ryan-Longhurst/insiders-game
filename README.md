# The insider's game

[Paper](paper/insider.pdf) · [Lean proof](FORMALIZATION.md) · [Game and results in detail](DETAILS.md) · [Sources and audit](AUDIT.md)

A share is worth 0 or m. An insider knows which, and trades for n rounds against an opponent who knows only the odds. Every trade gives some of the secret away. How fast does the insider's best total profit $`V_n`$ approach its limit $`W`$?

**Result.** For every $`m\ge3`$ the gap $`W-V_n`$ shrinks at an exact rate: it stays between two positive multiples of $`r_m^n`$. The rate $`r_m`$ is strictly below $`\cos(\pi/m)`$, the general bound known before. For four bids it is $`0.659837\ldots`$, an algebraic number of degree 24. The case $`m=3`$ was already known (Kreps 2009).

**Lean status:** full. Every theorem and table in the paper is proved in Lean 4 with only the standard axioms.

**Review status.** Not refereed, and no independent mathematician has checked it. One earlier paper, Sandomirskaia (2017), could be read only in abstract. The proofs, code and text were produced with Claude, an AI system made by Anthropic.

## Check it

    pip install -r requirements.txt
    python run_checks.py                 # quick checks, under a minute
    bash scripts/verify_lean.sh          # the Lean proofs, see FORMALIZATION.md first

## Citation

Please cite Ryan Longhurst and the paper, using [CITATION.cff](CITATION.cff). [MIT licence](LICENSE).
