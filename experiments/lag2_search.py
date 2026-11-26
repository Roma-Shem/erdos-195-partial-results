"""
Exhaustive prefix search: is there an omega-list of N_0 with no monotone 4-AP and
"lag <= 2 + K" (nothing larger than 2t+K is listed before t)?

A prefix P is extendable only if
  * closure: a<b<c listed (AP a,b,c) => 4th term already listed before c;
  * lag: every unlisted z with 2z + K < max(P) is a dead end (it could never be listed).
We DFS over prefixes (appending one number at a time) and report the largest n such that
some valid prefix covers {0..n}. If every branch dies, no such list exists (for that K
and that first element).
"""
import sys
sys.setrecursionlimit(1_000_000)

def search(K, first, limit_nodes=2_000_000, target=60):
    P = [first]
    pos = {first: 0}
    best = {"cover": 0, "prefix": None}
    nodes = 0

    def covered():
        c = 0
        while c in pos:
            c += 1
        return c  # all of [0, c) listed

    def legal(x):
        # closure: for b in P with a = 2b - x in P and a before b: d = 2x - b must be in P
        for b in P:
            a = 2 * b - x
            if a in pos and pos[a] < pos[b]:
                d = 2 * x - b
                if d < 0:
                    continue
                if d not in pos:
                    return False
        return True

    def dfs():
        nonlocal nodes
        nodes += 1
        if nodes > limit_nodes:
            raise TimeoutError
        cov = covered()
        if cov > best["cover"]:
            best["cover"] = cov
            best["prefix"] = list(P)
            if cov >= target:
                raise StopIteration
        M = max(P)
        # dead end: some unlisted z can never be listed
        lo = cov
        if 2 * lo + K < M:
            return
        # candidates: unlisted numbers up to 2*cov + K + something (anything larger
        # would immediately strand `cov`)
        cands = [x for x in range(0, 2 * lo + K + 1) if x not in pos]
        for x in cands:
            if not legal(x):
                continue
            P.append(x); pos[x] = len(P) - 1
            dfs()
            P.pop(); del pos[x]

    try:
        dfs()
        status = "EXHAUSTED (no extension beyond best)"
    except StopIteration:
        status = "reached target"
    except TimeoutError:
        status = "node limit"
    return best["cover"], status, nodes, best["prefix"]

if __name__ == "__main__":
    for K in [0, 1, 2, 4, 8]:
        for first in [0, 1, 2]:
            cov, status, nodes, pref = search(K, first, target=80)
            print(f"K={K:2d} first={first}: covers [0,{cov}) ; {status} ; {nodes} nodes ; "
                  f"prefix len {len(pref) if pref else 0}: {pref[:25] if pref else None}", flush=True)
