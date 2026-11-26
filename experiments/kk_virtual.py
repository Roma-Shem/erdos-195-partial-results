"""
Kohlmeyer-Kruer construction on N_0 with the negative integers inserted as
"virtual old elements" between blocks.

Schedule: after block t (real max M_t), insert -u for every u in (M_{t-1}, M_t].
Saturation uses x <= 2y + U (U = largest inserted |negative|) instead of x <= 2y.

Claim being tested: in the resulting list of Z, no monotone 4-AP has
at most one negative term; and the prefix is "closed" for such APs
(no a<b<c in order whose 4th term is still missing), so no future placement
can create one.
"""
import sys
from functools import cmp_to_key


def v2(n):
    n = abs(n)
    return (n & -n).bit_length() - 1


def node(a, b):
    k = v2(b - a)
    return (k, a % (1 << k))


def bit(eta, x):
    k, r = eta
    return ((x - r) >> k) & 1


def in_class(eta, x):
    k, r = eta
    return x % (1 << k) == r


class VBuilder:
    def __init__(self, cap=3_000_000):
        self.P = []        # full list (real nonnegatives and inserted negatives)
        self.pos = {}
        self.R = set()     # branching nodes of the old set
        self.E = {}
        self.U = 0         # largest inserted |negative|
        self.Mprev = 0     # real max before the last block
        self.cap = cap

    def branching(self, vals):
        """Nodes (k, r) whose two children r and r+2^k (mod 2^(k+1)) both meet vals.
        Equals {node(a,b) : a != b in vals}; computed in O(n * depth)."""
        vals = list(set(vals))
        R = set()
        k = 0
        while len(vals) > 1:
            m2 = 1 << (k + 1)
            res = set(v % m2 for v in vals)
            for r in res:
                if r < (1 << k) and (r + (1 << k)) in res:
                    R.add((k, r))
            # stop when all residues mod 2^(k+1) are distinct
            if len(res) == len(vals):
                break
            k += 1
        return R

    def adapted(self, eta):
        if eta in self.R:
            return self.E[eta]
        k, r = eta
        m = 1 << k
        for s in self.P:
            if s % m == r:
                return bit(eta, s)
        return 0

    def saturate(self, F, e):
        A = set(self.P) | set(F)
        work = [y for y in A if y >= 0]
        Rl = list(self.R)
        U = self.U
        while work:
            y = work.pop()
            for eta in Rl:
                if not in_class(eta, y):
                    continue
                pref = e(eta)
                if bit(eta, y) == pref:
                    continue
                k, r = eta
                step = 1 << (k + 1)
                x = (r + pref * (1 << k)) % step   # smallest nonneg in preferred child
                while x <= 2 * y + U:
                    if x not in A:
                        A.add(x)
                        work.append(x)
                        if len(A) > self.cap:
                            raise RuntimeError("saturation exceeded cap")
                    x += step
        return A

    def append(self, vals):
        for v in vals:
            self.pos[v] = len(self.P)
            self.P.append(v)

    def extend(self, F):
        e = self.adapted
        A = self.saturate(F, e)
        S = set(self.P)
        block = sorted(A - S, key=cmp_to_key(
            lambda a, b: -1 if bit(node(a, b), a) == e(node(a, b)) else 1))
        realmax = max([x for x in self.P if x >= 0] + [x for x in block if x >= 0])
        # virtual negatives -u for u in (Mprev, realmax], appended after the block
        negs = [-u for u in range(self.Mprev + 1, realmax + 1)]
        # next preference (formula 5.2), computed from the *previous* adapted e,
        # on every node that branches in the new old-set (block and virtuals included).
        # Virtual insertion adds no live requirement, so e+ stays compatible.
        newR = self.branching(self.P + block + negs)
        newE = {eta: (self.E[eta] if eta in self.R else 1 - e(eta)) for eta in newR}
        self.append(block)
        self.append(negs)
        if negs:
            self.U = max(self.U, realmax)
        self.R, self.E = newR, newE
        self.Mprev = realmax
        return block, negs


def check(P):
    """Return (#monotone 4-APs with <=1 negative, #closure violations with <=1 negative)."""
    pos = {v: i for i, v in enumerate(P)}
    bad, clos = [], []
    n = len(P)
    for i in range(n):
        a = P[i]
        for j in range(i + 1, n):
            b = P[j]
            c = 2 * b - a
            pc = pos.get(c)
            if pc is None or pc < j:
                continue
            d = 3 * b - 2 * a
            negs = sum(1 for x in (a, b, c, d) if x < 0)
            if negs >= 2:
                continue
            pd = pos.get(d)
            if pd is None:
                clos.append((a, b, c, d))
            elif pd > pc:
                bad.append((a, b, c, d))
    return bad, clos


if __name__ == "__main__":
    stages = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    B = VBuilder()
    t = 0
    target = 0
    while t < stages:
        while target in B.pos:
            target += 1
        try:
            blk, negs = B.extend([target])
        except RuntimeError as ex:
            print("stopped:", ex); break
        t += 1
        print(f"stage {t}: target {target}, +{len(blk)} real (max {max(blk) if blk else '-'}), "
              f"+{len(negs)} negatives, |P|={len(B.P)}", flush=True)
    P = B.P
    print("prefix (first 40):", P[:40])
    bad, clos = check(P)
    print("monotone 4-APs with <=1 negative:", len(bad), bad[:5])
    print("closure violations with <=1 negative:", len(clos), clos[:5])
    # for contrast: how many monotone 4-APs with >=2 negatives are there?
    pos = {v: i for i, v in enumerate(P)}
    cnt = 0
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            a, b = P[i], P[j]; c = 2*b - a; d = 3*b - 2*a
            if c in pos and d in pos and j < pos[c] < pos[d]:
                cnt += 1
    print("all monotone 4-APs in prefix (any signs):", cnt)
