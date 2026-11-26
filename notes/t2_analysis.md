# Attacking the T2 case (session 4, 2026-11-26)

Context: Theorem A (Lean-verified) gives a list of ℤ whose monotone 4-APs all have ≥ 2 negative
terms. The next target is **Theorem B: every monotone 4-AP has ≥ 3 negative terms**. That
removes the two-negative shape T2 = (−(2s+t), −s, t, 2t+s). Theorem B plus its mirror image
in a single list would solve #195.

## 1. Reduction to four rules
Every comparison forced between a negative and a positive involves an *adjacent* pair
n < 0 ≤ p of an AP. Write x_k = n + k(p − n), so x₋₁ = 2n − p < 0 and x₂ = 2p − n, x₃ = 3p − 2n > 0.
Avoiding monotone 4-APs with ≤ 2 negatives is equivalent to (plus 4-AP-freeness of ℕ₀):

| rule | premise | forced |
|---|---|---|
| F1  | p ≺ x₂ ≺ x₃ | p ≺ n |
| F1′ | x₃ ≺ x₂ ≺ p | n ≺ p |
| F2  | x₋₁ ≺ n and p ≺ x₂ | p ≺ n |
| F2′ | n ≺ x₋₁ and x₂ ≺ p | n ≺ p |

F1/F1′ are the one-negative shape T1 (handled in Theorem A); F2/F2′ are T2.

## 2. Exact equivalence when the negatives are listed by increasing magnitude
**Proposition.** Suppose −1 ≺ −2 ≺ −3 ≺ … (as in Theorem A). Then the list has no monotone 4-AP
with ≤ 2 negative terms **iff** the list of ℕ₀ it induces is 4-AP-free and
- **(S1)** each A_u = { a : a ≺ 2a+u ≺ 3a+2u } is finite, and
- **(S2)** A_u lies entirely before B_s = { t : 2t+s ≺ t } whenever u ≤ s.

(Then the negatives can be merged in: −u goes after A_{≤u} and before B_{≥u}.)
*Proof (⇒).* F1 gives a ≺ −u for a ∈ A_u. F2′ with the magnitude order gives −s ≺ t for t ∈ B_s.
Then −u ≼ −s for u ≤ s gives a ≺ t. Finiteness holds because −u has finitely many predecessors.
*(⇐).* Case check over 0/1/2 negatives: F2 never fires (its premise contradicts the magnitude
order), and F1′ ⊆ F2′. ∎

So **Theorem B with magnitude-ordered negatives is a purely one-sided problem on ℕ₀.**

## 3. Ho's list (= Kohlmeyer–Kruer's) fails (S2)
4 ∈ A₅ (4 ≺ 13 ≺ 22), while 15 = 2·4 + 7 is listed before 4, so 4 ∈ B₇. (S2) would need 4 ≺ 4.
Concretely, the 4-AP (15, 4, −7, −18) becomes monotone whatever the interleaving.

## 4. Every element starts infinitely many "far" increasing 3-APs
**Lemma (strengthening of the Davis–Entringer–Graham–Simmons argument).** In any list (ω-order)
of ℕ₀, every element a lies in A_u for infinitely many u.
*Proof.* Take w₀ listed after a with w₀ > 2a, and set w_{k+1} = 2w_k − a. If every step goes
backwards (w_{k+1} ≺ w_k) while staying after a, these distinct elements all sit between a and
w₀, which is impossible. So either some step goes forwards (a ≺ w_k ≺ 2w_k − a, i.e.
a ∈ A_{w_k − 2a}), or the chain first lands at some w_k ≺ a. Landing needs w_k ∈ Pred(a),
and w_k = a + 2^k(w₀ − a), so only finitely many w₀ land. All other w₀ give membership with
u ≥ w₀ − 2a. ∎
(DEGS is the case where a is the first element.)

## 5. Lag exactly 2 is impossible (computer-verified for K ≤ 2)
**Lemma.** For K ∈ {0, 1, 2} there is no list of ℕ₀ without monotone 4-APs in which nothing
larger than 2t + K is listed before t.
*Proof (exhaustive).* Every prefix of such a list is *closed*: a ≺ b ≺ c forming an AP forces the
4th term before c. It also never strands a number: if the smallest unlisted z has 2z + K below the
current maximum, z can never be listed. These rules make the tree of possible prefixes finite.
It dies before listing all of {0,…,9}, {0,…,10} and {0,…,19} respectively. Two independent
implementations (`lag2_search.py` incremental DFS, `lag2_check.py` from-scratch closure test)
examine exactly the same numbers of prefixes: 148, 4,554, 493,344. ∎
K = 3 was also exhausted by a parallel version (`lag_par.py`: 41,247,397 nodes, best [0,20)).
That code reproduces the K = 2 count exactly.

**Lean status: formally verified** (`fc/ThmA/LagC.lean`, 269 lines; audit `ThmA/AuditC.lean`).
The K = 0 search is evaluated by the kernel with plain `decide` (`search_ok`, axioms
[propext, Quot.sound]). Soundness, scaling and both statements `thmC_nat` / `thmC_int` use
only [propext, Classical.choice, Quot.sound]. Comparison: for ℕ this goes beyond Lopez et al.'s
L1 (ratio < 2). For ℤ it is weaker than their SAT-certified L2 (ratio ≤ 9/2), but it is
kernel-checked.

**Theorem C (all K).** For every K, no list of ℕ₀ without monotone 4-APs satisfies
"y listed before t ⇒ y ≤ 2t + K". The same holds for lists of ℤ, by restricting to ℕ₀.
*Proof.* Keep only the multiples of m = K+1, in their induced order, and divide by m. This is
again a list of ℕ₀ (every element still has finitely many predecessors) without monotone 4-APs
(APs rescale). Its lag satisfies y′ ≤ 2t′ + K/m < 2t′ + 1, hence y′ ≤ 2t′. That contradicts
the computer-verified case K = 0. ∎
This extends Lopez et al.'s Theorem L1 (lag ratio < 2 is impossible) to **lag ratio exactly 2
with any additive constant**. The reversal excess R(t) = max{y − 2t : y ≺ t} is therefore
unbounded in every list of ℕ₀ without monotone 4-APs.

**Consequence for T2.** (S2) can't be made vacuous by forbidding reversals. Any Theorem-B list with
magnitude-ordered negatives contains some t with 2t + s ≺ t, s ≥ 3. From then on, (S2) forbids
every later element from starting a far increasing 3-AP with parameter ≤ s.

## 6. A second route: mirror the negatives instead of sorting them
F2/F2′ never fire if, for every far magnitude pair b > 2a,
  −b ≺ −a  ⟺  (2b − 3a) ≺ (b − 2a).
The map (a,b) ↦ (b−2a, 2b−3a) is an involution of far pairs, and (−b, −a, b−2a, 2b−3a) is
an AP. The induced order on negatives is an ω-order only if
- **(W−)** for each a ≥ 1, only finitely many p have 2p + a ≺ p.
Ho's list violates (W−) for a = 1: each stage lists its new odd numbers, including 2p+1, before
its new even numbers p. So that route needs a different positive list too.

## 7. Where this leaves T2
- Both natural ways of ordering the negatives (by magnitude, or mirrored) turn T2 into a
  **one-sided condition on the list of ℕ₀**: (S1)+(S2), or (W−).
- Ho's list fails both. By Theorem C, reversals of unbounded excess are unavoidable, so (S2) is
  always a real constraint: for every u, once some t with 2t+s ≺ t (s ≥ u) is listed, no later
  element may start an increasing 3-AP (a, 2a+u′, 3a+2u′) with u′ ≤ u.
- Binary-block constructions (Kohlmeyer–Kruer/Ho style) can't satisfy (S2): a sorted block puts
  large preferred-parity numbers before small non-preferred ones. That creates reversal excess
  beyond the negatives already listed, and the saturation step x ≤ 2y + U pushes the block
  past any bound fixed in advance.
- Open: does any 4-AP-free list of ℕ₀ satisfy (S1)+(S2)? A "yes" proves Theorem B (half of
  #195). A "no" for all negative orderings would prove that #195 has answer 4.

## 8. Simplification: (S1) is redundant, and (S2) is a prefix condition (session 5)
Write R(a) = max({0} ∪ { y − 2t : t ≼ a, y ≺ t }) for the running maximal reversal excess up
to and including a. Call a list of ℕ₀ **good** if

  for every a and every 1 ≤ u ≤ R(a):  not (a ≺ 2a+u ≺ 3a+2u).

**Proposition 8.1.** With negatives listed by magnitude, Theorem B holds **iff** some 4AP-free
list of ℕ₀ is good.
*Proof.* Let m(a) = min{u ≥ 1 : a ∈ A_u} (it exists by the lemma of section 4) and
M(t) = max({0} ∪ {s ≥ 1 : t ∈ B_s}). A violation of (S2) is a pair a ∈ A_u, t ∈ B_s with u ≤ s
and t ≼ a (t = a allowed). So (S2) ⟺ m(a) > M(t) for all t ≼ a ⟺ m(a) > R(a) for all a,
which is goodness. For (S1): R is non-decreasing along the list, and it is unbounded by
Theorem C. So {a : R(a) < u} is a finite initial segment, and A_u ⊆ {a : m(a) ≤ u} ⊆
{a : R(a) < u} is finite. ∎

So Theorem B (magnitude-ordered) is a single condition, and it can be checked on prefixes:
appending x is allowed iff, for every listed a with 1 ≤ x − 2a ≤ R(a), the reflection 2x − a
is already listed. (R(a) depends only on the prefix up to a.) Goodness is a closed condition,
like 4AP-freeness, so finite search trees can refute it.

**Structure of good lists.**
- The condition can't be vacuous. Once R > 0, any later a above the current maximum has its
  whole window (2a, 2a + R(a)] in the future. Every w of that window needs its reflection
  2w − a listed before it.
- So each window is filled from the top down. The first-listed w of the window after a has
  2w − a ≺ a or 2w − a > 2a + R(a).
- **Records jump over every window (Lemma 8.2).** If w is a record (larger than everything
  listed before it), then every a ≺ w with 2a < w has w > 2a + R(a). Otherwise u = w − 2a
  lies in [1, R(a)] and 3a + 2u = 2w − a > w comes after w, so a ∈ A_u.
  So in a good list, after some t with excess s (2t + s ≺ t), no element listed between t and
  a later record w lies in [(w − s)/2, w/2). Those numbers have to wait until after w.
  No contradiction follows from this alone. Records just have to grow fast enough.

**Searches (session 5).**
- `good_search.py` reproduces the ratio-2 node counts exactly: 147 / 4,552 / 493,341, plus 1
  root per allowed start value.
- Ratio 3, K = 0: plain and good searches both reach coverage [0, 29) to [0, 31). The best
  prefixes coincide, because they fill numbers top-down, which makes the condition vacuous.
- Random restarts at ratio 4: plain [0, 29), good [0, 24). Not conclusive.
- Exhaustive plain search at ratio 5/2, K = 0 (`par_exhaust.py`): 1.01·10⁹ nodes, best coverage
  [0, 19), and 30 of 306 subtrees still hit the 3·10⁷-node limit. **Not decided.** If it were
  exhausted, the scaling argument would give "ratio 5/2 + K is impossible" for ℕ.

## 9. Theorem A′: only the two-negative shape is left (session 5)
**Theorem A′ (Lean-verified, `fc/ThmA/Sym.lean`, audit `ThmA/AuditSym.lean`).** There is a
listing of ℤ in which every monotone 4-AP has **exactly two** negative terms. Up to
reversal, every monotone 4-AP is T2 = (−(2s+t), −s, t, 2t+s) with s ≥ 1, t ≥ 0.
`#print axioms thmA_sym` → [propext, Classical.choice, Quot.sound].

*Proof idea.* σ(x) = −1 − x swaps ℕ₀ and the negatives, maps APs to APs and keeps list order.
It turns "≤ 1 nonnegative term" (dark) into "≤ 1 negative term" (light). Theorem A's Lean
proof already shows that appending numbers of one sign never breaks the closure or
compatibility invariants of the other sign (`closed_append_neg`, `compat_append_neg`). So we
alternate the K–K extension step on the list (a block of nonnegatives) and on its mirror
image (a block of negatives). Theorem A's single bound U splits in two:
- the saturation bound is just max |x| over the prefix;
- the schedule only needs **PosReady**: every negative of magnitude ≤ some listed
  nonnegative is listed (and its mirror image for the − step).
A + step seeded with [0, max|P|] makes the mirror PosReady. A − step seeded with the mirror of
[−max|Q|, −1] restores PosReady. The proof is 445 lines on top of `Main.lean`, and the new
closure lemma `extend_closed'` is `extend_closed` with PosReady in place of U.

*Numerical check* (`experiments/sym_construct.py`, an independent Python implementation of the
same alternating steps). 5 steps give 303 entries (blocks of 1, 1, 1, 5 and 295). There are
0 monotone light APs, 0 dark ones and 0 closure violations of either kind. Exactly one
monotone 4-AP survives: (−7, −2, 3, 8), which is T2 with s = 2, t = 3. Step 6 already exceeds
4·10⁶ elements.

### The exact condition for T2
Write L₊ for the induced list of ℕ₀ and L₋ for the induced list of negatives. For s ≥ 1, t ≥ 0
put X = [−(2s+t) ≺ −s] and Y = [t ≺ 2t+s]. Then the AP (−(2s+t), −s, t, 2t+s) is not
monotone iff

  X ∧ Y ⇒ t ≺ −s,    ¬X ∧ ¬Y ⇒ −s ≺ t

(when X ≠ Y, the order of t and −s is free). Here X says L₋ has a *reversal* at s with excess t
(a magnitude 2s+t > 2s listed before s). ¬Y says L₊ has a reversal at t with excess s. For
each s only finitely many t have X, and for each t only finitely many s have ¬Y, so every
forced relation is locally finite. A merge exists iff the forced relations (T2 ones plus the
T1/T3 ones) never **cross**. A crossing means t ≺ −s forced and −s′ ≺ t′ forced, with
−s ≼ −s′ in L₋ and t′ ≼ t in L₊.

Theorem C applies to both halves (to L₋ after shifting magnitudes by 1), so both have
reversals of unbounded excess. This is where any construction gets stuck:
- **Why the alternating-block list fails.** A − block N_j is a binary-ordered saturated set,
  and its reversal excesses t reach about max|N_j|, far beyond the largest positive listed so
  far. X ∧ Y then forces such t before −s. That is impossible, unless 2t+s ≺ t in L₊, which in
  turn needs 2t+s listed earlier, and so on up a chain.
- What remains for #195 is whether T2 can be avoided *as well*. Theorem A′ shows that all
  other shapes can be avoided together. So any proof that the answer is 4 must use T2
  progressions. A listing with no monotone 4-AP at all must satisfy the T2 rule above,
  together with closure for light and dark triples.

## 10. Theorem A″ and the structure of the last shape (session 5, continued)
**Theorem A″ (Lean-verified, `fc/ThmA/SymK.lean`; audit `ThmA/AuditSym.lean`).** For every K
there is a listing of ℤ in which every monotone 4-AP has exactly two negative terms and
**all four terms have absolute value > K**. Axioms: [propext, Classical.choice, Quot.sound].

*Proof.* Run the Theorem A′ construction starting from the block [−(K+1), K] sorted by a
binary order, instead of from the empty list. `Sym.lean` now builds the list from any
admissible start P₀.
- The block is admissible (`symGood_start`). It has no monotone 3-term AP at all
  (`binary_no_three`), so both closures hold vacuously. Compatibility holds with the flipped
  preference. The mirror image is again binary-ordered, because x ↦ −1−x flips every binary
  digit (`bit_refl`).
- Suppose a monotone 4-AP (a, b, c, d) has a middle term in the block. If c is in the block,
  then a, b, c sit in the block in index order: a monotone 3-AP, impossible. If b is in the
  block, so is a. By Theorem A′ the middles have opposite signs, which puts c in [−K, K]. Now
  the first case applies. The outer terms are larger in absolute value than the middles.

*Comparison.* Thompson (arXiv:2609.13350) proves that for every finite A ⊂ ℤ there is a
listing with no 4-AP in occurrence order whose first term lies in A. Taking K ≥ max |A|,
Theorem A″ implies this main statement (not his refinement about the first entries
0, 1, 3, …, 2^(n−1)−1), and adds the exact-two-negatives structure.

### The last shape in symmetric coordinates
Use v(x) = x for x ≥ 0 and v(x) = −1−x for x < 0, so that both halves become lists L₊, L₋ of
ℕ₀. Write R(x, y) for "2x+y+1 is listed before x in x's own half" (a *far reversal* at x with
gap y). For x in one half and y in the other, these are all the cross-sign rules (from T1,
T3, T2):
- (A) x ≺ 2x+y+1 ≺ 3x+2y+2 (in x's half) ⇒ x comes before the opposite element y;
- (B) 3x+2y+2 ≺ 2x+y+1 ≺ x ⇒ the opposite element y comes before x;
- (C) R(x, y) and not R(y, x) ⇒ the opposite element y comes before x.
So **an element with a far reversal of gap y must come after the opposite element y**,
unless the opposite element has the matching reversal of gap x (a *mutual rescue*). A mutually
rescued T2 progression has both outer terms listed before the middle ones, so it is never
monotone, whatever the merge.

Theorem C applies to both halves, so both have far reversals of unbounded gap. Two heuristic
consequences (not proofs):
- Without mutual rescues, each half's reversal gaps must already be covered by the other
  half. If both halves grow at a balanced rate, that keeps the merged list's lag ratio near 3.
  Lopez et al.'s SAT result (lag ratio ≤ 9/2 is impossible for listings of ℤ) then rules this
  out. So a listing of ℤ with no monotone 4-AP probably needs mutual rescues on a large scale,
  or very unbalanced growth.
- In the Theorem A′ construction, the preferences at non-branching nodes are forced by
  compatibility. So the order of t and 2t+s inside a block is not free, and the rule fails
  (example (−7, −2, 3, 8)).

## 11. Attacking the last shape: three findings (session 5, continued)

### 11.1 Folded listings
A listing is *folded* if each x is listed right next to −1−x. Every 4-AP then becomes a
pattern in a single list L of ℕ₀ (in v-coordinates). L must avoid monotone copies of
(a, a+d, a+2d, a+3d), (y, x, 2x+y+1, 3x+2y+2) and (2p+t+1, p, t, 2t+p+1).
`folded_search.py` runs an exhaustive search under the lag bound v(y) ≤ c·v(t) for every y
listed before t:
- c = 2: the tree dies at coverage 3 (30 nodes).
- c = 3: the tree dies at coverage 5 (25,074 nodes).
- c = 4 and c = 5: coverage 10, not exhausted after 2·10⁶ nodes.
This is consistent with Lopez et al.'s SAT result that lag ratio ≤ 9/2 is impossible for any
listing of ℤ, and it adds nothing new.

### 11.2 Opposite preferences remove the last shape inside a block
**Lemma (proof below, not yet in Lean).** Let e be a preference. In any list of a finite
set S ⊂ ℤ whose nonnegatives appear in the binary order of e and whose negatives appear in
the binary order of ¬e, **no 4-AP is monotone, however the two signs are merged.**
*Proof.* Let (a, b, c, d) be an AP with difference D = 2^k·odd. Every consecutive pair splits
at the same level k. Moreover a ≡ c (mod 2^(k+1)), so the pairs (a, b) and (c, d) split at the
same node η = (k, a mod 2^k), with a and c on the same side (bit β), and b and d on the other.
- Consecutive same-sign pairs (a,b), (b,c) are ordered oppositely (`binary_no_three`). So a
  monotone AP needs a sign change between every two consecutive pairs, which leaves only the
  pattern (−, −, +, +) or its reverse.
- For that pattern: a ≺ b iff β = ¬e(η), and c ≺ d iff β = e(η). Exactly one of the two holds,
  so the progression is not monotone. ∎
Checked numerically on [−40, 39] for 20 random (e, merge) pairs: 0 monotone 4-APs.

So a construction whose two halves use *opposite* preferences (in ℤ-coordinates) at every
shared node would never have to fix the last shape by merging.

### 11.3 Why the Theorem A′ construction cannot get opposite preferences everywhere
In ℤ-coordinates, the two halves of the Theorem A′ list end up with these preferences at
the 302 branching nodes of the 303-entry prefix:
- **256 opposite.** These are "fresh" nodes, where both branches received their first
  elements in the same block. Both halves' adapt rule gives the empty-class default, and the
  mirror map turns that into opposite preferences.
- **46 same.** These are nodes where one branch already held elements before the node
  branched. K–K's rules force every side to prefer the branch *without* old elements (adapt,
  then the nextPreference flip). Since both halves see the same old elements, they prefer the
  same branch.
The surviving progression (−7, −2, 3, 8) has difference 5, so it sits at the parity node
(0, 0), a "same" node. Every node at a deep enough level eventually becomes "same", because a
small x is always listed long before x + 2^k. So inside K–K-type constructions the last shape
has to be handled by the order in which the two signs are merged, which is the rule of §9.
