# Certificate formats

All numbers are exact fractions written as text, except the approximate beliefs in `chains/`.

**`games/`**, checked by `verify.py`. One entry per number of rounds n.
- `lines`: the pieces of V_n. A line has height `a` at p = 0 and `b` at p = 1. `opponent` is the opponent's mix over bids in the first round. `after_bid[i]` says which strategies for n-1 rounds they mix over once the insider has bid i, by position in the previous list of lines.
- `kinks`: the values of p where the lowest line changes. `insider_if_0[i]` is the chance that the share is worth 0 **and** the insider bids i. `insider_if_m` is the same for a share worth m.

**`rates/`**, checked by `verify_rates.py`. Beliefs are measured by x = m * p.
- `nodes` and `phi`: the trial function, straight between nodes.
- `pieces`: for each gap between nodes, the line `c0 + c1 * x` and the opponent's extra weights `a` and `b` on the two neighbouring bids.
- `plans`: for each inner node, the insider's plan as `[bid, node reached, chance]`, seen from the interval [k, k+1].

**`chains/`**, checked by `scripts/chains.py`. Beliefs are measured by x = m * p.
- `x`: the belief, exact if it is a whole number and otherwise approximate (written with about 16 digits, of which at least 8 are right). The checker works it out again.
- `bids`: pairs of a bid and the belief it leads to, by position in the list. `"0"` and `"m"` mean that the share's worth has been revealed.

The chains came from a long floating-point search that is not included. The check does not depend on how they were found.
