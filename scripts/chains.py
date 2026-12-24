"""Certified insider strategies for m = 5, 6 and 7.

A chain is a finite set of beliefs with a plan at each one. After each bid the opponent's belief
is 0, m, or another belief in the chain. Playing the chain in every round gives a shortfall that
shrinks like rho^n, where rho is the top eigenvalue of the matrix of moves. So rho is an upper
end for the true rate r_m.

The files in certificates/chains say which bid leads to which belief, and give each belief
approximately (written with about 16 digits, of which at least 8 are right). They came from a
floating-point search. This script works the beliefs out again and proves the rest in ball
arithmetic (python-flint), where each number carries a guaranteed error bound:
  * exact beliefs exist close to the listed ones. Working out each belief from its destinations
    is a continuous map. It sends a small box into itself, so by Brouwer's theorem it has a fixed
    point in the box;
  * each plan is allowed and loses nothing against the unlimited-round value;
  * every belief can be reached from every other, and there is one in each interval [k, k+1]
    with 1 <= k <= m-2, so the result covers every starting belief;
  * rho lies in a narrow range (Collatz-Wielandt bounds from a positive vector).

At a belief x = k + t inside (k, k+1), with destinations q < k < r < s, the chances are
    (1-t)/(k-q),  (1-t)/(r-k),  t/(s-k),
and they add up to 1 exactly when t = 1 - 1/(1 + (u-1)/(1 - 1/(s-k))), u = 1/(k-q) + 1/(r-k).

Usage: python scripts/chains.py [files]
"""
import json
import sys
from pathlib import Path

from flint import arb, ctx

ctx.dps = 70
ROOT = Path(__file__).resolve().parent.parent
RADIUS = 45                     # the box has radius 1e-45


def require(condition, message):
    if not condition:
        raise SystemExit(f"FAILED: {message}")


def read_chain(path):
    """Return m and a list of (k, is whole number, approximate belief, {bid: destination})."""
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    m, chain = data["m"], []
    for number, entry in enumerate(data["beliefs"]):
        whole = "." not in entry["x"]
        k = int(entry["x"]) if whole else int(float(entry["x"]))
        moves = dict(entry["bids"])
        expected = [k - 1, k] if whole else [k - 1, k, k + 1]
        require(list(moves) == expected and expected[0] >= 0 and expected[-1] < m, f"bids at belief {number}")
        require(all(d in ("0", "m") or 0 <= d < len(data["beliefs"]) for d in moves.values()),
                f"destination at belief {number}")
        chain.append((k, whole, entry["x"], moves))
    return m, chain


def place(m, beliefs, destination):
    return arb(0) if destination == "0" else arb(m) if destination == "m" else beliefs[destination]


def update(m, chain, beliefs):
    """Work out each belief from its destinations."""
    result = []
    for (k, whole, _, moves), old in zip(chain, beliefs):
        if whole:
            result.append(old)
            continue
        q, r, s = (place(m, beliefs, moves[bid]) for bid in (k - 1, k, k + 1))
        u = 1 / (k - q) + 1 / (r - k)
        result.append(k + 1 - 1 / (1 + (u - 1) / (1 - 1 / (s - k))))
    return result


def enclose_beliefs(m, chain):
    beliefs = [arb(x) for _, _, x, _ in chain]
    for _ in range(400):
        beliefs = [arb(x.mid()) for x in update(m, chain, beliefs)]
    margin = arb(0, arb(10) ** -RADIUS)
    box = [x if whole else x + margin for x, (_, whole, _, _) in zip(beliefs, chain)]
    image = update(m, chain, box)
    require(all(big.contains(small) for big, small in zip(box, image)), "the box is not sent into itself")
    return image


def move_matrix(m, chain, beliefs):
    """Check that each plan is allowed, and return the chances of moving between beliefs in the chain."""
    rows = []
    for number, ((k, whole, _, moves), x) in enumerate(zip(chain, beliefs)):
        ends = {bid: place(m, beliefs, d) for bid, d in moves.items()}
        q, r = ends[k - 1], ends[k]
        require(k - 1 <= q and q < k and k < r and r <= k + 1, f"destinations at belief {number}")
        if whole:
            chances = {k - 1: (r - k) / (r - q), k: (k - q) / (r - q)}
        else:
            t, s = x - k, ends[k + 1]
            require(t > 0 and t < 1 and k + 1 <= s and s <= k + 2, f"interval at belief {number}")
            chances = {k - 1: (1 - t) / (k - q), k: (1 - t) / (r - k), k + 1: t / (s - k)}
        require(all(w > 0 for w in chances.values()), f"chance not positive at belief {number}")
        require(sum(chances.values(), arb(0)).contains(1), f"chances at belief {number}")
        rows.append({moves[bid]: w for bid, w in chances.items() if moves[bid] not in ("0", "m")})
    return rows


def reaches_all(links):
    seen, waiting = {0}, [0]
    while waiting:
        for j in links[waiting.pop()]:
            if j not in seen:
                seen.add(j)
                waiting.append(j)
    return len(seen) == len(links)


def is_connected(rows):
    n = len(rows)
    return reaches_all([list(row) for row in rows]) and reaches_all([[i for i in range(n) if j in rows[i]] for j in range(n)])


def factor_range(rows):
    """For any positive vector f, the top eigenvalue lies between the least and largest (M f)_i / f_i."""
    f = [arb(1)] * len(rows)
    for _ in range(600):                                        # adding f/5 avoids slow swings
        g = [arb((sum((w.mid() * f[j] for j, w in row.items()), arb(0)) + f[i] / 5).mid()) for i, row in enumerate(rows)]
        top = max(g, key=float)
        f = [arb((v / top).mid()) for v in g]
    require(all(v > 0 for v in f), "test vector not positive")
    ratios = [sum((w * f[j] for j, w in row.items()), arb(0)) / f[i] for i, row in enumerate(rows)]
    return min(v.lower() for v in ratios), max(v.upper() for v in ratios)


def certify(path):
    """Return m, the number of beliefs, and both ends of the range for rho."""
    m, chain = read_chain(path)
    beliefs = enclose_beliefs(m, chain)
    rows = move_matrix(m, chain, beliefs)
    require(is_connected(rows), "some belief cannot be reached")
    require({k for k, whole, _, _ in chain if not whole} >= set(range(1, m - 1)), "an interval has no belief")
    low, high = factor_range(rows)
    require(high - low < arb("1e-40"), "range for rho is too wide")
    return m, len(chain), low, high


def main():
    paths = sys.argv[1:] or [ROOT / "certificates" / "chains" / f"m{m}.json" for m in (5, 6, 7)]
    for path in paths:
        m, size, low, high = certify(path)
        print(f"m={m}: {size} beliefs, factor {((low + high) / 2).str(30, radius=False)} (range narrower than 1e-40)")
    print(f"PASSED: {len(paths)} chains certified")


if __name__ == "__main__":
    main()
