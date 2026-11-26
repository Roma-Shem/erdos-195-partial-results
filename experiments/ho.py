"""
Ho's explicit 4AP-free permutation of N_0 (arXiv:2609.12780, Algorithm 1).

  x ◁ y  iff at the lowest differing bit k, x_k = 1 > y_k = 0   (odd before even, 0 last)
  Extend(P, T):
     m = max P (0 if empty)
     if m == 0: return P ∪ T in reverse ◁-order
     P0 = even entries of P halved ; P1 = odd entries mapped 2x+1 -> x
     E  = 2 * (Extend(P0, {t/2 : t in T even}) minus prefix P0)
     h  = max E (0 if empty)
     O  = 2*(Extend(P1, {(t-1)/2 : t in T odd} ∪ [0,h)) minus prefix P1) + 1
     return P O E
  Permutation: P^(n+1) = Extend(P^(n), {n}).
"""
import sys
sys.setrecursionlimit(100000)


def tri_key(x, L=64):
    # ascending key for ◁ : bits from LSB, with 1 sorting before 0
    k = 0
    for i in range(L):
        k = (k << 1) | (1 - ((x >> i) & 1))
    return k


def extend(P, T):
    m = max(P) if P else 0
    if m == 0:
        S = set(P) | set(T)
        return sorted(S, key=tri_key, reverse=True)
    P0 = [x >> 1 for x in P if x % 2 == 0]
    P1 = [x >> 1 for x in P if x % 2 == 1]
    T0 = {t >> 1 for t in T if t % 2 == 0}
    R0 = extend(P0, T0)
    E = [2 * x for x in R0[len(P0):]]
    h = max(E) if E else 0
    T1 = {t >> 1 for t in T if t % 2 == 1} | set(range(h))
    R1 = extend(P1, T1)
    O = [2 * x + 1 for x in R1[len(P1):]]
    return P + O + E


def ho_prefix(nstages, limit=None, verbose=False):
    P = []
    present = set()
    for n in range(nstages):
        if n in present:
            continue
        P = extend(P, {n})
        present = set(P)
        if verbose:
            print(f"stage target {n}: |P| = {len(P)}, max = {max(P)}", flush=True)
        if limit and len(P) > limit:
            break
    return P


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    P = ho_prefix(N, verbose=True)
    print(P[:30])
