"""
Executable version of the Kohlmeyer-Kruer construction (Erdos #196) and a
brute-force checker for monotone 4-term APs.

Nodes: (k, r) = residue class r + 2^k * Z.  eta(a,b) = (v2(b-a), a mod 2^k).
bit_eta(x) = ((x - r) >> k) & 1.

Usage:  python kk196.py N [Z]
  N  = number of stages (seed values 0..N-1 for N_0; for Z the seeds go 0,-1,1,-2,2,...)
  Z  = run the same algorithm on the integers (to see where it breaks)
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


class Builder:
    def __init__(self, integers=False, sat_cap=200000):
        self.Z = integers
        self.P = []            # the prefix (list of placed values)
        self.pos = {}          # value -> position
        self.E = {}            # preference values on branching nodes R(P)
        self.R = set()         # branching nodes of P
        self.sat_cap = sat_cap

    # adapted assignment e (Section 4)
    def adapted(self, eta):
        if eta in self.R:
            return self.E[eta]
        # does C_eta meet S?  (S is finite; scan is fine for moderate sizes)
        for s in self._class_members(eta):
            return bit(eta, s)      # unique child containing old entries
        return 0

    def _class_members(self, eta):
        k, r = eta
        m = 1 << k
        for s in self.P:
            if s % m == r:
                yield s

    def less(self, a, b, e):
        eta = node(a, b)
        return bit(eta, a) == e(eta)

    def saturate(self, F, e):
        """Minimal superset of S u F saturated at (R(P), e)."""
        A = set(self.P) | set(F)
        work = list(A)
        Rlist = list(self.R)
        while work:
            y = work.pop()
            for eta in Rlist:
                if not in_class(eta, y):
                    continue
                pref = e(eta)
                if bit(eta, y) == pref:
                    continue
                k, r = eta
                step = 1 << (k + 1)
                # preferred child = r + pref*2^k + 2^(k+1) * t
                base = r + pref * (1 << k)
                if self.Z:
                    # N-proof condition x <= 2y; in Z there is no lower end.
                    # We mimic the *needed* condition (reflections 2y - x for
                    # preferred x in A) instead, see saturate_Z.
                    raise RuntimeError("use saturate_Z for integers")
                x = base
                while x <= 2 * y:
                    if x not in A:
                        A.add(x)
                        work.append(x)
                        if len(A) > self.sat_cap:
                            raise RuntimeError("saturation exceeded cap")
                    x += step
        return A

    def saturate_Z(self, F, e):
        """In Z the proof needs: for every old branching node eta, every new
        non-preferred y in A and every preferred x in A (same class), the
        reflection 2y - x must be in A.  Compute that closure (may blow up)."""
        S = set(self.P)
        A = set(S) | set(F)
        changed = True
        while changed:
            changed = False
            for eta in list(self.R):
                pref = e(eta)
                mem = [z for z in A if in_class(eta, z)]
                prefs = [z for z in mem if bit(eta, z) == pref]
                nonp_new = [z for z in mem if bit(eta, z) != pref and z not in S]
                for y in nonp_new:
                    for x in prefs:
                        c = 2 * y - x
                        if c not in A:
                            A.add(c)
                            changed = True
                            if len(A) > self.sat_cap:
                                raise RuntimeError(
                                    f"Z-saturation blew up: |A|>{self.sat_cap}, "
                                    f"node {eta}, |nonpreferred new|={len(nonp_new)}")
        return A

    def extend(self, F):
        e = self.adapted
        A = self.saturate_Z(F, e) if self.Z else self.saturate(F, e)
        S = set(self.P)
        block = sorted(A - S, key=cmp_to_key(
            lambda a, b: -1 if self.less(a, b, e) else 1))
        # next preference on the new branching nodes (formula 5.2)
        newP = self.P + block
        newR = set()
        for i in range(len(newP)):
            for j in range(i + 1, len(newP)):
                newR.add(node(newP[i], newP[j]))
        newE = {}
        for eta in newR:
            if eta in self.R:
                newE[eta] = self.E[eta]
            else:
                newE[eta] = 1 - e(eta)
        for b in block:
            self.pos[b] = len(self.P)
            self.P.append(b)
        self.R, self.E = newR, newE
        return block


def check_no_mono4(P):
    """Brute force: no positions i<j<k<l with P[i..] a monotone 4-AP.
    Also checks the closure invariant (needed for *every* future extension)."""
    pos = {v: i for i, v in enumerate(P)}
    bad = []
    closure_bad = []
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
            pd = pos.get(d)
            if pd is None:
                closure_bad.append((a, b, c, d))
            elif pd > pc:
                bad.append((a, b, c, d))
    return bad, closure_bad


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    useZ = len(sys.argv) > 2 and sys.argv[2] == "Z"
    B = Builder(integers=useZ)
    seeds = ([0] + [s for t in range(1, N) for s in (-t, t)]) if useZ else list(range(N))
    for s in seeds:
        if s in B.pos:
            continue
        try:
            blk = B.extend([s])
        except RuntimeError as ex:
            print("STOPPED at seed", s, ":", ex)
            break
        print(f"seed {s:5d}: +{len(blk):5d} new, |P|={len(B.P):6d}, "
              f"max={max(B.P):8d}, min={min(B.P):8d}")
    P = B.P
    print("first 60 entries:", P[:60])
    bad, cb = check_no_mono4(P)
    print("monotone 4-APs found:", len(bad), bad[:5])
    print("closure violations  :", len(cb), cb[:5])
    # where does value v first appear (lag)
    for v in [8, 16, 32, 64]:
        if v in B.pos:
            print(f"value {v} at position {B.pos[v]}")
