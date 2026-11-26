"""
Parallel exhaustive search for 4AP-free omega-lists of N_0 with lag <= 2t+K.
Splits the tree at depth D and explores subtrees in a process pool.
Reports: max coverage reached, whether the whole tree was exhausted, node counts.
"""
import sys, time
from multiprocessing import Pool

def make(K):
    def legal(P, pos, x):
        for b in P:
            a = 2 * b - x
            if a in pos and pos[a] < pos[b]:
                d = 2 * x - b
                if d >= 0 and d not in pos:
                    return False
        return True
    return legal

def expand(args):
    K, prefix, node_limit, target = args
    legal = make(K)
    P = list(prefix)
    pos = {v: i for i, v in enumerate(P)}
    best = 0
    best_prefix = None
    nodes = 0
    hit_limit = False
    reached = False
    # iterative DFS with explicit stack of candidate iterators
    def cov_of(pos):
        c = 0
        while c in pos:
            c += 1
        return c
    stack = []
    def push():
        nonlocal best, best_prefix, reached
        lo = cov_of(pos)
        if lo > best:
            best = lo; best_prefix = list(P)
        if lo >= target:
            reached = True
            return None
        if max(P) > 2 * lo + K:
            return iter(())
        return iter([x for x in range(2 * lo + K + 1) if x not in pos])
    it = push()
    if it is None:
        return (best, False, nodes, True, best_prefix)
    stack.append(it)
    while stack:
        if nodes >= node_limit:
            hit_limit = True
            break
        try:
            x = next(stack[-1])
        except StopIteration:
            stack.pop()
            if len(P) > len(prefix):
                v = P.pop(); del pos[v]
            continue
        if not legal(P, pos, x):
            continue
        P.append(x); pos[x] = len(P) - 1
        nodes += 1
        it = push()
        if it is None:
            break
        stack.append(it)
    return (best, hit_limit, nodes, reached, best_prefix)

def seeds(K, D):
    legal = make(K)
    out = []
    def rec(P, pos):
        lo = 0
        while lo in pos:
            lo += 1
        if max(P) > 2 * lo + K:
            return
        if len(P) == D:
            out.append(list(P)); return
        for x in range(2 * lo + K + 1):
            if x in pos or not legal(P, pos, x):
                continue
            P.append(x); pos[x] = len(P) - 1
            rec(P, pos)
            P.pop(); del pos[x]
    for f in range(K + 1):
        rec([f], {f: 0})
    return out

if __name__ == "__main__":
    K = int(sys.argv[1]); D = int(sys.argv[2]); limit = int(sys.argv[3])
    target = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    t0 = time.time()
    S = seeds(K, D)
    print(f"K={K}: {len(S)} seed prefixes of length {D}", flush=True)
    with Pool(15) as pool:
        res = pool.map(expand, [(K, s, limit, target) for s in S], chunksize=1)
    best = max(r[0] for r in res)
    limited = sum(1 for r in res if r[1])
    reached = any(r[3] for r in res)
    nodes = sum(r[2] for r in res)
    bp = max(res, key=lambda r: r[0])[4]
    status = ("TARGET REACHED" if reached else
              ("EXHAUSTED: no such list" if limited == 0 else f"{limited} subtrees hit node limit"))
    print(f"K={K}: best coverage [0,{best}); {status}; {nodes} nodes; {time.time()-t0:.0f}s", flush=True)
    print("best prefix:", bp[:40] if bp else None)
