# Merge criterion for Erdős #195 (derived 2026-11-26)

Notation: a *list* of a set is an ω-ordering (every element has finitely many predecessors).
x ≺ y means x is listed before y. A 4-AP v1<v2<v3<v4 is *monotone* if v1≺v2≺v3≺v4 or v4≺v3≺v2≺v1.

## Step 0: WLOG 0 is listed first
Translating every value by −a₀ preserves bijectivity and arithmetic progressions.

**Lemma 0.** If 0 is listed first, any monotone 4-AP containing 0 has 0 as its smallest term
and is (0, h, 2h, 3h) with h ≠ 0, listed in increasing position order. In particular it has
only one sign, so *mixed-sign* monotone 4-APs never contain 0.
*Proof.* Position-monotone means the first-listed term is a value endpoint. 0 is listed first,
so 0 is v1 (increasing case) or v4 (decreasing case). In the decreasing case 0 would have to be
listed last. ∎

## Step 1: the three mixed-sign shapes
Write the values in increasing order. With a, b, s, t, u ≥ 1:
- T1 (one negative):    (−u, a, 2a+u, 3a+2u)
- T2 (two negatives):   (−(2s+t), −s, t, 2t+s)
- T3 (three negatives): (−(3b+2u), −(2b+u), −b, u)

## Step 2: forced relations
Let L+ be the induced list of the positives and L− that of the negatives (≺+, ≺−).
Each shape, given the internal orders, forces one positive–negative comparison:

| shape | premise (inside one half) | forced |
|---|---|---|
| T1↑ | a ≺+ 2a+u ≺+ 3a+2u | a ≺ −u |
| T1↓ | 3a+2u ≺+ 2a+u ≺+ a | −u ≺ a |
| T2↑ | t ≺+ 2t+s and −(2s+t) ≺− −s | t ≺ −s |
| T2↓ | 2t+s ≺+ t and −s ≺− −(2s+t) | −s ≺ t |
| T3↑ | −(3b+2u) ≺− −(2b+u) ≺− −b | u ≺ −b |
| T3↓ | −b ≺− −(2b+u) ≺− −(3b+2u) | −b ≺ u |

(Each row: if the premise holds and the forced comparison failed, the 4 terms would be monotone.
Conversely, any merge obeying all rows has no mixed-sign monotone 4-AP.)

## Step 3: Merge Criterion (exact)
Let L+, L− be lists such that {0}∪L+ and {0}∪L− (0 first) have no monotone 4-AP.
A merge (list of ℤ, 0 first, extending both) with no monotone 4-AP exists **iff**
- (C+) for every u ≥ 1 the set A_u = { a ≥ 1 : a ≺+ 2a+u ≺+ 3a+2u } is finite;
- (C−) for every u ≥ 1 the set B_u = { b ≥ 1 : −b ≺− −(2b+u) ≺− −(3b+2u) } is finite;
- (X) no crossing: there are no forced p ≺ n and n′ ≺ p′ with n ≼− n′ and p′ ≼+ p.

*Proof sketch.* Necessity of (X): it would give the cycle p′ ≼ p ≺ n ≼ n′ ≺ p′. For (C+): every
a ∈ A_u is forced before −u, and −u has only finitely many predecessors. The other forced sets are
automatically finite, because their premises put the relevant elements before a fixed element of
the same half. Sufficiency: let m(n) be the number of positives listed before the negative n,
chosen with LB(n) < m(n) ≤ UB(n), non-decreasing along L− and tending to ∞. That is possible
exactly under (C±) and (X). ∎

## Consequence: a one-sided necessary condition
**The positive half of any 4-AP-free list of ℤ (normalised to start with 0) is a 4-AP-free list
of ℕ₀ satisfying (C+).**
For u = 0 the set A_0 = {a : a ≺ 2a ≺ 3a} must be *empty*: that's the usual 0-first rule.
(C+) asks that each shifted version is violated only finitely often.

So: if **no** 4-AP-free list of ℕ₀ satisfies (C+), the answer to #195 is k = 4.
If some do, they are the candidate positive halves.
