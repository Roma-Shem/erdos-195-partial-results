"""
Classify monotone 4-APs and closure violations by sign pattern, for the Theorem-A list
(or a variant passed via ORDER policy). Pattern = signs of the two middle terms (b, c)
in list order a<b<c<d:
   '++' light (must be 0),  '-+' T2 with negatives first,  '+-' T2 with positives first,
   '--' >=3 negatives.
"""
import sys, time
import numpy as np
import kk_virtual as kv
from collections import Counter

def build(stages, builder=None):
    B = builder or kv.VBuilder(cap=5_000_000)
    target = 0
    for t in range(stages):
        while target in B.pos:
            target += 1
        B.extend([target])
    return B

def classify(PL, max_examples=4):
    P = np.array(PL, dtype=np.int64)
    n = len(P)
    OFF = 3 * int(np.abs(P).max()) + 10
    pos = np.full(2 * OFF + 1, -1, dtype=np.int64)
    pos[P + OFF] = np.arange(n)
    mono, clos = Counter(), Counter()
    ex = {}
    idx = np.arange(n)
    for i in range(n):
        a = int(P[i])
        js = idx[i + 1:]
        b = P[js]
        c = 2 * b - a
        d = 3 * b - 2 * a
        pc = np.where(np.abs(c) < OFF, pos[np.clip(c + OFF, 0, 2 * OFF)], -1)
        sel = pc > js
        if not sel.any():
            continue
        bb, cc, dd, pcs = b[sel], c[sel], d[sel], pc[sel]
        pd = np.where(np.abs(dd) < OFF, pos[np.clip(dd + OFF, 0, 2 * OFF)], -1)
        for kind, mask in (("mono", pd > pcs), ("closure", pd < 0)):
            if not mask.any():
                continue
            pat_b = np.where(bb[mask] >= 0, '+', '-')
            pat_c = np.where(cc[mask] >= 0, '+', '-')
            for pb, pc_, x, y, z in zip(pat_b, pat_c, bb[mask], cc[mask], dd[mask]):
                key = (kind, pb + pc_)
                (mono if kind == "mono" else clos)[pb + pc_] += 1
                ex.setdefault(key, [])
                if len(ex[key]) < max_examples:
                    ex[key].append((a, int(x), int(y), int(z)))
    return mono, clos, ex

if __name__ == "__main__":
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    t0 = time.time()
    B = build(S)
    print(f"stages={S} |P|={len(B.P)}  built in {time.time()-t0:.0f}s", flush=True)
    mono, clos, ex = classify(B.P)
    print("monotone by middle-sign pattern:", dict(mono))
    print("closure  by middle-sign pattern:", dict(clos))
    for k, v in sorted(ex.items()):
        print(k, v)
