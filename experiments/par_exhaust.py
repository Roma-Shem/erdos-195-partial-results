"""
Parallel exhaustive search: 4AP-free prefixes of omega-lists of N_0 with lag bound
den*y <= num*t + K*den, optionally with the 'good' condition. Splits at depth D.

Usage: python par_exhaust.py MODE num den K D per_subtree_limit
Exit summary: best coverage, EXHAUSTED or number of subtrees that hit the limit, node count.
"""
import sys, time
from multiprocessing import Pool


class S:
    def __init__(self, mode, num, den, K):
        self.good = (mode == "good")
        self.num, self.den, self.K = num, den, K
        self.P, self.pos, self.Rv = [], {}, []

    def lo(self):
        c = 0
        while c in self.pos:
            c += 1
        return c

    def cap(self, lo):
        return (self.num * lo + self.K * self.den) // self.den

    def legal(self, x):
        P, pos = self.P, self.pos
        for b in P:
            a = 2 * b - x
            if a >= 0 and a in pos and pos[a] < pos[b]:
                d = 2 * x - b
                if d >= 0 and d not in pos:
                    return False
        if self.good:
            for i, a in enumerate(P):
                u = x - 2 * a
                if 1 <= u <= self.Rv[i] and (2 * x - a) not in pos:
                    return False
        return True

    def cands(self):
        lo = self.lo()
        c = self.cap(lo)
        if self.P and max(self.P) > c:
            return lo, []
        return lo, [x for x in range(c + 1) if x not in self.pos and self.legal(x)]

    def push(self, x):
        mx = max(self.P) if self.P else -1
        r = max(self.Rv[-1] if self.Rv else 0, mx - 2 * x)
        self.P.append(x); self.pos[x] = len(self.P) - 1; self.Rv.append(r)

    def pop(self):
        v = self.P.pop(); del self.pos[v]; self.Rv.pop()


def seeds(mode, num, den, K, D):
    s = S(mode, num, den, K)
    out = []

    def rec():
        lo, cs = s.cands()
        if len(s.P) == D:
            out.append(list(s.P)); return
        for x in cs:
            s.push(x); rec(); s.pop()

    for f in range(s.cap(0) + 1):
        s.push(f); rec(); s.pop()
    return out


def expand(args):
    mode, num, den, K, prefix, limit = args
    s = S(mode, num, den, K)
    for v in prefix:
        s.push(v)
    base = len(prefix)
    best, bp, nodes = 0, None, 0
    lo, cs = s.cands()
    best, bp = lo, list(s.P)
    stack = [iter(cs)]
    while stack:
        if nodes >= limit:
            return best, True, nodes, bp
        try:
            x = next(stack[-1])
        except StopIteration:
            stack.pop()
            if len(s.P) > base:
                s.pop()
            continue
        s.push(x); nodes += 1
        lo, cs = s.cands()
        if lo > best:
            best, bp = lo, list(s.P)
        stack.append(iter(cs))
    return best, False, nodes, bp


if __name__ == "__main__":
    mode = sys.argv[1]
    num, den, K, D, limit = map(int, sys.argv[2:7])
    t0 = time.time()
    sd = seeds(mode, num, den, K, D)
    with Pool(15) as pool:
        res = pool.map(expand, [(mode, num, den, K, p, limit) for p in sd], chunksize=1)
    best = max(r[0] for r in res)
    lim = sum(1 for r in res if r[1])
    nodes = sum(r[2] for r in res)
    bp = max(res, key=lambda r: r[0])[3]
    status = "EXHAUSTED: no such list" if lim == 0 else f"{lim}/{len(sd)} subtrees hit limit"
    print(f"{mode:5s} ratio {num}/{den} K={K}: {len(sd)} seeds at depth {D}; best coverage "
          f"[0,{best}); {status}; {nodes} nodes; {time.time()-t0:.0f}s", flush=True)
    print("  best prefix:", bp[:60])
