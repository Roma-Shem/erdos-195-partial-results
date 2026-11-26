"""
Independent re-check of the lag-(2t+K) exhaustion for small K.
Different implementation: every candidate prefix is validated from scratch with an
O(n^3) closure test (no incremental bookkeeping), and the dead-end / candidate rules are
re-derived:
  - a prefix P of a 4AP-free omega-list of N_0 must be CLOSED: for every a<b<c in P forming
    an AP (in either direction), the 4th term d=2c-b (if d>=0) is in P and listed before c;
  - with lag <= 2t+K, an unlisted z with max(P) > 2z+K can never be listed.
"""
import sys
from itertools import combinations

def closed(P):
    pos = {v: i for i, v in enumerate(P)}
    n = len(P)
    for i, j, k in combinations(range(n), 3):
        a, b, c = P[i], P[j], P[k]
        if a + c == 2 * b:
            d = 2 * c - b
            if d >= 0 and (d not in pos or pos[d] > k):
                return False
    return True

def lag_ok(P, K):
    # nothing larger than 2t+K listed before t (within P)
    m = -1
    for t in P:
        if m > 2 * t + K:
            return False
        m = max(m, t)
    return True

def explore(K):
    best = 0
    count = 0
    stack = [[f] for f in range(0, K + 1)]   # first element must be <= K (else 0 is stranded)
    while stack:
        P = stack.pop()
        count += 1
        S = set(P)
        lo = 0
        while lo in S:
            lo += 1
        best = max(best, lo)
        if max(P) > 2 * lo + K:
            continue                          # lo stranded
        for x in range(0, 2 * lo + K + 1):
            if x in S:
                continue
            Q = P + [x]
            if lag_ok(Q, K) and closed(Q):
                stack.append(Q)
    return best, count

if __name__ == "__main__":
    for K in [0, 1, 2]:
        best, count = explore(K)
        print(f"K={K}: best coverage [0,{best}) ; {count} closed prefixes examined ; search space finite -> "
              f"no 4AP-free omega-list of N_0 with lag <= 2t+{K}", flush=True)
