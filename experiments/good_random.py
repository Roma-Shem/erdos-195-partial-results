"""
Randomized-restart DFS for long prefixes of 4AP-free lists of N_0, with or without the
'good' condition (see good_search.py), under the lag bound den*y <= num*t + K*den.

Each restart runs a DFS with a node budget, trying candidates in a random order biased
towards small values. Reports the best coverage [0, lo) over all restarts.

Usage: python good_random.py MODE num den K restarts budget seed0
"""
import sys, random, time
from multiprocessing import Pool


def one(args):
    mode, num, den, K, budget, seed = args
    rng = random.Random(seed)
    good = (mode == "good")
    P, pos, Rv = [], {}, []
    best, best_prefix = 0, []
    nodes = 0

    def lo_of():
        c = 0
        while c in pos:
            c += 1
        return c

    def cap(lo):
        return (num * lo + K * den) // den

    def legal(x):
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
        cs = [x for x in range(c + 1) if x not in pos and legal(x)]
        # random order biased to small values: sort by x * random factor
        cs.sort(key=lambda x: (x - lo + 1) * rng.random())
        return lo, cs

    def push(x):
        mx = max(P) if P else -1
        r = max(Rv[-1] if Rv else 0, mx - 2 * x)
        P.append(x); pos[x] = len(P) - 1; Rv.append(r)

    def pop():
        v = P.pop(); del pos[v]; Rv.pop()

    push(0)
    _, cs = cands()
    stack = [iter(cs)]
    while stack and nodes < budget:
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
    return best, best_prefix


if __name__ == "__main__":
    mode = sys.argv[1]
    num, den, K, restarts, budget, seed0 = map(int, sys.argv[2:8])
    t0 = time.time()
    jobs = [(mode, num, den, K, budget, seed0 + i) for i in range(restarts)]
    with Pool(15) as pool:
        res = pool.map(one, jobs, chunksize=1)
    bests = sorted((r[0] for r in res), reverse=True)
    top = max(res, key=lambda r: r[0])
    print(f"{mode:5s} ratio {num}/{den} K={K}: best [0,{bests[0]}); top-5 {bests[:5]}; "
          f"median {bests[len(bests)//2]}; {restarts}x{budget} nodes; {time.time()-t0:.0f}s",
          flush=True)
    print("  best prefix (first 80):", top[1][:80])
