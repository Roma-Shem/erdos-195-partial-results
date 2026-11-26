"""
Symmetric version of the Theorem A construction ("Theorem A-prime").

sigma(x) = -1 - x swaps the nonnegative and the negative integers, maps APs to APs and keeps
monotone APs monotone. We alternate:
  + step: one Kohlmeyer-Kruer extension (as in Theorem A) on the list itself, appending a
          block of NONNEGATIVE numbers, seeded with [0, max|negative listed|];
  - step: the same extension on sigma(list), i.e. a block of NEGATIVE numbers, seeded with
          [-max(nonnegative listed), -1].
Each side keeps its own preference assignment, exactly as nextPreference/adapt in Main.lean.

Claim tested: no monotone 4-AP with <= 1 negative term ("light") and none with <= 1
nonnegative term ("dark"); all prefixes are closed for both kinds.

Usage: python sym_construct.py STEPS [check]
"""
import sys, time
from functools import cmp_to_key

sigma = lambda x: -1 - x


def v2(n):
    n = abs(n)
    return (n & -n).bit_length() - 1


def node(a, b):
    k = v2(b - a)
    return (k, a % (1 << k))


def bit(eta, x):
    k, r = eta
    return ((x - r) >> k) & 1


class Snapshot:
    """Residue lookups for a fixed finite set of integers."""
    def __init__(self, vals):
        self.vals = list(vals)
        self.cache = {}

    def residues(self, k):
        s = self.cache.get(k)
        if s is None:
            m = 1 << (k + 1)
            s = self.cache[k] = {v % m for v in self.vals}
        return s

    def branching(self):
        R, k = set(), 0
        n = len(set(self.vals))
        while True:
            res = self.residues(k)
            h = 1 << k
            for r in res:
                if r < h and (r + h) in res:
                    R.add((k, r))
            if len(res) == n:
                return R
            k += 1

    def class_bit(self, eta):
        """bit of some element in class eta (all agree if eta is not branching), else 0."""
        k, r = eta
        res = self.residues(k)
        if r in res:
            return 0
        if r + (1 << k) in res:
            return 1
        return 0


class Side:
    def __init__(self):
        self.pref = lambda eta: 0          # good_nil: e = fun _ _ => false

    def extend(self, Q, seed, cap):
        """Q: current list in this side's coordinates. Returns the new block (same coords)."""
        snap = Snapshot(Q)
        R = snap.branching()
        old_pref = self.pref

        def e(eta):
            return old_pref(eta) if eta in R else snap.class_bit(eta)

        U = max([-x for x in Q if x < 0] + [0])
        Qs = set(Q)
        A = {x for x in Q if x >= 0} | set(seed)
        work = list(A)
        Rl = sorted(R)
        while work:
            y = work.pop()
            for eta in Rl:
                k, r = eta
                if y % (1 << k) != r:
                    continue
                p = e(eta)
                if bit(eta, y) == p:
                    continue
                step = 1 << (k + 1)
                x = (r + p * (1 << k)) % step
                while x <= 2 * y + U:
                    if x not in A:
                        A.add(x); work.append(x)
                        if len(A) > cap:
                            raise RuntimeError("saturation exceeded cap")
                    x += step
        block = sorted(A - Qs, key=cmp_to_key(
            lambda a, b: -1 if bit(node(a, b), a) == e(node(a, b)) else 1))
        # nextPreference P (adapt P e0)
        self.pref = lambda eta, R=R, e=e: e(eta) if eta in R else 1 - e(eta)
        return block


def pos_ready(P, S):
    mx = max([x for x in P if x >= 0] + [-1])
    return all(-y in S for y in range(1, mx + 1))


def neg_ready(P, S):
    mx = max([-x for x in P if x < 0] + [0])
    return all(z in S for z in range(0, mx - 1))


def build(steps, cap=4_000_000, verbose=True):
    P, S = [], set()
    plus, minus = Side(), Side()
    t0 = time.time()
    for s in range(steps):
        if s % 2 == 0:
            assert pos_ready(P, S), "PosReady fails"
            Mneg = max([-x for x in P if x < 0] + [0])
            t = 0
            while t in S:
                t += 1
            blk = plus.extend(P, set(range(0, Mneg + 1)) | {t}, cap)
        else:
            assert neg_ready(P, S), "NegReady fails"
            Mpos = max([x for x in P if x >= 0] + [0])
            Q = [sigma(x) for x in P]
            t = -1
            while t in S:
                t -= 1
            seed = set(range(0, Mpos)) | {sigma(t)}
            blk = [sigma(x) for x in minus.extend(Q, seed, cap)]
        for x in blk:
            assert x not in S
            S.add(x); P.append(x)
        if verbose:
            print(f"step {s+1} ({'+' if s % 2 == 0 else '-'}): +{len(blk)} "
                  f"(range {min(blk) if blk else '-'}..{max(blk) if blk else '-'}), |P|={len(P)} "
                  f"[{time.time()-t0:.0f}s]", flush=True)
    return P


def check_light(P):
    """monotone light 4-APs and light closure violations (light: both middles >= 0)."""
    import numpy as np
    A = np.array(P, dtype=np.int64)
    n = len(A)
    OFF = 3 * int(np.abs(A).max()) + 10
    pos = np.full(2 * OFF + 1, -1, dtype=np.int64)
    pos[A + OFF] = np.arange(n)
    nn = np.nonzero(A >= 0)[0]
    mono = clos = 0
    ex = []
    for i in range(n):
        a = int(A[i])
        js = nn[nn > i]
        if js.size == 0:
            continue
        b = A[js]; c = 2 * b - a; d = 3 * b - 2 * a
        ok = c >= 0
        js, b, c, d = js[ok], b[ok], c[ok], d[ok]
        pc = np.where(np.abs(c) < OFF, pos[np.clip(c + OFF, 0, 2 * OFF)], -1)
        sel = pc > js
        if not sel.any():
            continue
        dd, pcs = d[sel], pc[sel]
        pd = np.where(np.abs(dd) < OFF, pos[np.clip(dd + OFF, 0, 2 * OFF)], -1)
        m, cl = pd > pcs, pd < 0
        mono += int(m.sum()); clos += int(cl.sum())
        if (m.any() or cl.any()) and len(ex) < 5:
            bb = b[sel]
            for k in np.nonzero(m | cl)[0][:3]:
                ex.append((a, int(bb[k]), int(2 * bb[k] - a), int(3 * bb[k] - 2 * a)))
    return mono, clos, ex


if __name__ == "__main__":
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    P = build(steps)
    print("first 40:", P[:40])
    if len(sys.argv) > 2:
        t0 = time.time()
        print("light (<=1 negative):    monotone %d, closure violations %d, ex %s" % check_light(P))
        print("dark  (<=1 nonnegative): monotone %d, closure violations %d, ex %s"
              % check_light([sigma(x) for x in P]))
        print(f"check time {time.time()-t0:.0f}s")
