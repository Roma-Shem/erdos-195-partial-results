"""
Search for prefixes of 4AP-free omega-lists of N_0 that are "good" in the sense of the
simplified Theorem-B criterion (t2_analysis.md, section 8):

    for every listed a and every 1 <= u <= R(a):  not (a < 2a+u < 3a+2u in list order),

where R(a) = max{ y - 2t : t listed no later than a, y listed before t } (0 if none).

Equivalently, a new entry x is illegal if some listed a has 1 <= x - 2a <= R(a) and the
reflection 2x - a is not yet listed.

To make the tree finite we impose a lag bound  y listed before t  =>  den*y <= num*t + K*den
(ratio num/den). Then a prefix is dead if its least missing value lo can no longer be listed.

Usage: python good_search.py MODE num den K node_limit
  MODE = plain | good
Prints the best coverage [0, lo) reached and whether the tree was exhausted.
"""
import sys, time


def run(mode, num, den, K, node_limit, first_values=None):
    good = (mode == "good")
    P, pos, Rv = [], {}, []          # list, value -> index, R at each index
    best, best_prefix = 0, []
    nodes = 0

    def lo_of():
        c = 0
        while c in pos:
            c += 1
        return c

    def cap(lo):                      # largest value allowed before lo is listed
        return (num * lo + K * den) // den

    def legal(x):
        # 4AP closure: a, b, x in list order forming an AP need 2x - b listed already
        for b in P:
            a = 2 * b - x
            if a >= 0 and a in pos and pos[a] < pos[b]:
                d = 2 * x - b
                if d >= 0 and d not in pos:
                    return False
        if good:
            for i, a in enumerate(P):
                u = x - 2 * a
                if 1 <= u <= Rv[i] and (2 * x - a) not in pos:
                    return False
        return True

    def cands():
        lo = lo_of()
        if P and max(P) > cap(lo):
            return lo, []
        c = cap(lo)
        return lo, [x for x in range(c + 1) if x not in pos and legal(x)]

    def push(x):
        mx = max(P) if P else -1
        r_prev = Rv[-1] if Rv else 0
        r = max(r_prev, mx - 2 * x)
        P.append(x); pos[x] = len(P) - 1; Rv.append(r)

    def pop():
        v = P.pop(); del pos[v]; Rv.pop()

    starts = first_values if first_values is not None else range(cap(0) + 1)
    stack = []
    exhausted = True
    for f in starts:
        push(f)
        lo, cs = cands()
        stack = [iter(cs)]
        while stack:
            if nodes >= node_limit:
                exhausted = False
                break
            try:
                x = next(stack[-1])
            except StopIteration:
                stack.pop()
                if len(P) > 1:
                    pop()
                continue
            push(x)
            nodes += 1
            lo, cs = cands()
            if lo > best:
                best, best_prefix = lo, list(P)
            stack.append(iter(cs))
        while len(P) > 0:
            pop()
        if not exhausted:
            break
    return best, exhausted, nodes, best_prefix


if __name__ == "__main__":
    mode, num, den, K, lim = sys.argv[1], *map(int, sys.argv[2:6])
    t0 = time.time()
    best, ex, nodes, bp = run(mode, num, den, K, lim)
    tag = "EXHAUSTED (no such list)" if ex else "node limit hit"
    print(f"{mode:5s} ratio {num}/{den} K={K}: best coverage [0,{best}); {tag}; "
          f"{nodes} nodes; {time.time()-t0:.1f}s", flush=True)
    print("  best prefix:", bp[:60])
