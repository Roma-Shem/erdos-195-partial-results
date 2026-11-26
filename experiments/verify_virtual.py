"""
Build the virtual-negatives construction for S stages and verify, with numpy,
EVERY light 4-AP (at most one negative term) whose first two listed terms are in the prefix:
  - monotone violations   : a < b < c < d in list order   (none allowed)
  - closure violations    : a < b < c listed, d absent    (d would come later -> violation)
A light AP has its (unique) negative term at an endpoint, so b and c must be >= 0.
"""
import sys, time
import numpy as np
import kk_virtual as kv

S = int(sys.argv[1]) if len(sys.argv) > 1 else 4
t0 = time.time()
B = kv.VBuilder(cap=5_000_000)
target = 0
for t in range(S):
    while target in B.pos:
        target += 1
    blk, negs = B.extend([target])
    print(f"stage {t+1}: target {target}: +{len(blk)} real (max {max(blk)}), +{len(negs)} negatives; "
          f"|P|={len(B.P)}  [{time.time()-t0:.0f}s]", flush=True)

P = np.array(B.P, dtype=np.int64)
n = len(P)
lo, hi = int(P.min()), int(P.max())
OFF = 3 * max(-lo, hi) + 10
pos = np.full(2 * OFF + 1, -1, dtype=np.int64)
pos[P + OFF] = np.arange(n)
assert len(set(B.P)) == n, "duplicate entries!"

real_idx = np.nonzero(P >= 0)[0]           # positions of nonnegative entries
mono = clos = checked = 0
examples = []
for i in range(n):
    a = int(P[i])
    js = real_idx[real_idx > i]             # b must be >= 0 and listed after a
    if js.size == 0:
        continue
    b = P[js]
    c = 2 * b - a
    d = 3 * b - 2 * a
    ok = c >= 0                             # c interior -> must be >= 0
    if a < 0:
        ok &= True                          # a is the only negative (b,c,d > 0)
    # if a >= 0, d may be negative (then it is the only negative): still light
    js, b, c, d = js[ok], b[ok], c[ok], d[ok]
    inr_c = np.abs(c) < OFF
    pc = np.where(inr_c, pos[np.clip(c + OFF, 0, 2 * OFF)], -1)
    sel = pc > js                           # a < b < c in list order
    if not sel.any():
        continue
    dd = d[sel]; pcs = pc[sel]
    inr_d = np.abs(dd) < OFF
    pd = np.where(inr_d, pos[np.clip(dd + OFF, 0, 2 * OFF)], -1)
    checked += int(sel.sum())
    m = pd > pcs
    cl = pd < 0
    mono += int(m.sum()); clos += int(cl.sum())
    if (m.any() or cl.any()) and len(examples) < 5:
        bb = b[sel]
        for k in np.nonzero(m | cl)[0][:5]:
            examples.append((a, int(bb[k]), int(2*bb[k]-a), int(3*bb[k]-2*a), 'mono' if m[k] else 'closure'))
print(f"|P| = {n}; light triples a<b<c checked: {checked}")
print(f"monotone light 4-APs: {mono};  closure violations: {clos}")
print("examples:", examples)
print(f"total time {time.time()-t0:.0f}s")
