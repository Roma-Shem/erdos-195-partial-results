"""
Exhaustive / bounded search for prefixes of listings of Z with no monotone 4-AP
(full closure: every listed triple a, b, c in list order forming an AP has its 4th term
2c - b listed before c), under a lag bound on v(x) = x (x >= 0), -1-x (x < 0):
    y listed before t  =>  den * v(y) <= num * v(t) + K * den.

MODE folded : entries come in adjacent pairs {z, -1-z} (either order).
MODE free   : entries are arbitrary integers.
Coverage = least v such that some integer with that v is still unlisted.

Usage: python folded_search.py MODE num den K node_limit
"""
import sys, time


def v(x):
    return x if x >= 0 else -1 - x


def run(mode, num, den, K, limit):
    P, pos = [], {}
    best, bestP, nodes = 0, [], 0

    def legal(x):
        for b in P:
            pa = pos.get(2 * b - x)
            if pa is not None and pa < pos[b] and (2 * x - b) not in pos:
                return False
        return True

    def push(x):
        pos[x] = len(P); P.append(x)

    def pop():
        del pos[P.pop()]

    def cov():
        c = 0
        while c in pos and (-1 - c) in pos:
            c += 1
        return c

    def moves():
        lo = cov()
        c = (num * lo + K * den) // den
        if P and max(v(x) for x in P) > c:
            return lo, []
        out = []
        if mode == "folded":
            for z in range(c + 1):
                if z in pos:
                    continue
                for pair in ((z, -1 - z), (-1 - z, z)):
                    if legal(pair[0]):
                        push(pair[0]); ok = legal(pair[1]); pop()
                        if ok:
                            out.append(pair)
        else:
            for z in range(-c - 1, c + 1):
                if z not in pos and legal(z):
                    out.append((z,))
        return lo, out

    lo, ms = moves()
    best, bestP = lo, []
    stack = [(iter(ms), 0)]          # (moves iterator, size of the move that led here)
    exhausted = True
    while stack:
        if nodes >= limit:
            exhausted = False
            break
        it, _ = stack[-1]
        m = next(it, None)
        if m is None:
            _, k = stack.pop()
            for _ in range(k):
                pop()
            continue
        for x in m:
            push(x)
        nodes += 1
        lo, ms = moves()
        if lo > best:
            best, bestP = lo, list(P)
        stack.append((iter(ms), len(m)))
    return best, exhausted, nodes, bestP


if __name__ == "__main__":
    mode = sys.argv[1]
    num, den, K, lim = map(int, sys.argv[2:6])
    t0 = time.time()
    best, ex, nodes, bp = run(mode, num, den, K, lim)
    tag = "EXHAUSTED (no such listing)" if ex else "node limit hit"
    print(f"{mode:6s} ratio {num}/{den} K={K}: best coverage {best}; {tag}; {nodes} nodes; "
          f"{time.time()-t0:.1f}s", flush=True)
    print("  best prefix:", bp[:50])
