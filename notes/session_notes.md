# Erdős #195 / #196: session notes (2026-11-26)

## 1. Context checked online

- **Riemann Hypothesis**: claimed proof by Levent Alpöge with Claude, announced 2026-11-20,
  released as a ~17M-line Lean library. The Lean/Mathlib community confirmed the formal statement
  matches Mathlib's RH. Clay still lists it as unsolved, and the human-readable argument is not yet
  digested.
- **Navier–Stokes**: OpenAI (Sept 2026) proved blow-up for a variant. Quanta notes it misses the
  exact Clay formulation (smooth forcing), so it is a partial result.
- **Erdős problems database** (teorth/erdosproblems, 1221 problems): 570 still marked "completely
  open"; many recent solves are AI-assisted.

## 2. Problem chosen: Erdős #195

> What is the largest k such that every permutation of ℤ (bijection ℕ → ℤ) contains a
> monotone k-term arithmetic progression?

Known: k ≥ 3 (Davis–Entringer–Graham–Simmons 1977), k ≤ 4 (Adenwalla 2022). Open question:
**is there a list of ℤ with no monotone 4-AP?**

Why this one: its sibling **#196** (same question for ℕ) was *just* solved (Sept 2026):
- B. S. Ho, arXiv:2609.12780 (priority)
- Kohlmeyer–Kruer (Purdue, with OpenAI Codex), Lean proof in `lkruer/conjectures`
- `coleski/erdos196` (independent)

### Frontier on #195 (as of Nov 2026)
- Geneson, arXiv:2608.12604: β_ℤ(4) = 1 (sets of lower density → 1 admit 4-AP-free lists).
- Thompson, arXiv:2609.13350: lists of ℤ avoiding 4-APs whose *first term* lies in any fixed
  finite set.
- Lopez + Claude agents (github.com/Alex-lop/erdos-195-197-paper, draft 2026-11-12/16):
  lists of ℤ avoiding monotone 4-APs for all odd d, all d with 4∤d, all d with 2^t∤d, and a
  density-one subset of ℤ avoiding all; plus obstructions: lag ratio ≤ 9/2 impossible (SAT
  certified), "dead band" window certificates, and closed routes (splicing Ho's list with its
  mirror, homogeneous key orders, Thompson-style prefix certificates...).
  Their verdict: "We do not have evidence for either answer."

## 3. What I did

### 3a. Executable Kohlmeyer–Kruer construction (`experiments/kk196.py`)
- Implemented the construction literally (compatible preferences, adapted assignment,
  minimal saturated closure, blocks sorted by the binary residue order).
- Generated a 354-element prefix:
  `0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575, ...`
  Brute-force check: **0 monotone 4-APs, 0 closure violations.**
- Value 8 first appears right after 2623. That's the same 2623 the Lopez draft quotes for Ho's
  list, which suggests the two constructions coincide at least at the start.

### 3b. Why the ℕ method fails on ℤ (concrete)
The ℕ proof needs a finite "saturated" set: at each old branching node, a new non-preferred
value y must bring in the reflections 2y − x of the preferred values x. In ℕ these reflections
stop at 0. In ℤ, two reflection centres y₁, y₂ compose to the translation x ↦ x + 2(y₂ − y₁),
so the closure is infinite. Running the same algorithm on ℤ (`python kk196.py 10 Z`)
**blows up at the 4th element**: 3¹⁰ = 59,049 non-preferred points at node (1,1) after
hitting the 200k cap.

Interleaving (making the preferred set placed *before* each y symmetric about y, the
"reflection merge" idea) keeps each block finite at one node. But the nested nodes create
prerequisite cascades, and that's exactly the route the Lopez team reports as obstructed
(Thompson-style prefix certificates).

### 3c. Independent Lean check of the #196 proof
See section 4.

## 4. Lean verification of Kohlmeyer–Kruer #196: **PASSED**

Their repository marks the Lean proof "Uploaded; not checked", and the Formal Conjectures commit
the paper pins (`8432eac…`) **does not exist** publicly, so the original build can't be
reproduced as described. Independent check done here:

- File: `fc/Verify196_standalone.lean`
- Environment: google-deepmind/formal-conjectures @ `9097e2f` (2026-11-24), Lean **v4.33.1**,
  its pinned Mathlib.
- Proof body: lines 1–629 of `Erdos196.lean`, byte-for-byte. SHA-256 `e65c98a9…2826` matches
  the authors' SHA256SUMS **and** the version at commit `8ede860` that Formal Conjectures links.
  Only their `target` wrapper (needs a private `TaskSupport` macro) is dropped.
- The definitions `List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP` (plus two small
  lemma blocks, with proofs) are copied verbatim from
  `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
- Proved: `theorem erdos196_official_form : ¬ ∀ (f : ℕ ≃ ℕ), HasMonotoneAP f 4`, which is exactly
  the current official statement of `Erdos196.erdos_196`.
- Result: **exit code 0**, compile time 458 s,
  `#print axioms` → `[propext, Classical.choice, Quot.sound]` (no `sorryAx`).
- First attempt failed only because the body uses FC's lemma `List.IsAPOfLength.length`
  (dot notation `hap.length`); adding that lemma verbatim fixed it. No proof text changed.
- Building via `import FormalConjectures.ErdosProblems.«196»` (`fc/Verify196.lean`) failed on
  this laptop because the parallel build ran out of memory (15 GB RAM, 16 cores → transient
  "failed to read file" errors on different .olean files each run), not because of the proof.
  To rerun later: close other programs, then `lake build "FormalConjectures.ErdosProblems.«196»"`
  and `lake env lean Verify196.lean`.

Reproduce:
```
cd fc    # your formal-conjectures checkout
lake env lean Verify196_standalone.lean
```

## 4b. Session 2: the "joint halves" approach to #195

Files: `experiments/merge_theory.md`, `experiments/theorem_one_negative.md`,
`experiments/kk_virtual.py`, `experiments/verify_virtual.py`, `experiments/ho.py`.

1. **Merge Criterion (exact).** With 0 listed first, a 4-AP-free list of ℤ is the same thing as
   4-AP-free lists L+ (positives) and L− (negatives) plus a merge. A merge exists iff
   (C+) every A_u = {a : a ≺ 2a+u ≺ 3a+2u} is finite, (C−) the mirror condition holds, and
   (X) no two forced cross relations "cross". All forced relations come from just three
   mixed-sign shapes (one, two or three negative terms).
2. **Ho's list = Kohlmeyer–Kruer's list** on the first 354 terms (same prefix
   0,1,3,2,11,7,15,9,5,6,4,2063,…). The next stage explodes (normalized block of 10⁶ at
   recursion depth 6), so these ℕ-lists can't be explored numerically beyond 354 terms.
3. **Fixed-completion frameworks die on ℤ** (Ho-style "safe words" with the fixed 2-adic tail
   order): a safe word starting with −1 can contain nothing else, by the expanding maps
   y ↦ 2y+1, 3y+2. So once −1 is listed, its deep residue classes freeze. This is probably
   what the Lopez draft means by "Thompson's prefix certificates can't all hold".
4. **Theorem A (new partial result, formalized in Lean, not peer-reviewed):** there is a list of
   ℤ in which **every monotone 4-AP has at least two negative terms**. Lean: `fc/ThmA/`
   (844 lines), `thmA` uses only the standard axioms [propext, Classical.choice, Quot.sound]. Proof: KK construction with
   the negatives inserted as "virtual old elements" in magnitude blocks, saturation bound
   x ≤ 2y + U. Numerical check: 4 stages = 951,882 entries, all light 4-APs checked,
   0 violations (checker validated on planted violations).
   The remaining obstruction is exactly the APs with ≥ 2 negative terms. The schedule forces
   small negatives to be listed early, while 4-AP-free one-sided lists list small values very
   late. That tension is where the problem lives.

## 4c. Session 4: attacking T2 (two-negative progressions)
File: `experiments/t2_analysis.md`.
- All cross-sign constraints reduce to 4 rules (F1, F1′, F2, F2′) on adjacent pairs n < 0 ≤ p.
- **Equivalence:** with negatives listed by magnitude, "every monotone 4-AP has ≥ 3 negatives"
  (Theorem B) ⟺ a one-sided condition on the ℕ₀-list: (S1) A_u finite, (S2) A_u before B_s
  (u ≤ s). Ho's list fails (S2) (witness: AP 15, 4, −7, −18).
- **Lemma:** every element of any ω-list of ℕ₀ starts infinitely many increasing 3-APs
  (a, 2a+u, 3a+2u) (strengthening of the DEGS argument).
- **Theorem C (new for ℕ, Lean-verified):** no list of ℕ₀ or ℤ without monotone 4-APs has lag
  y ≤ 2t + K, for any K. Base K=0 is a finite search evaluated by the Lean kernel (`decide`);
  all K by restricting to multiples of K+1. `fc/ThmA/LagC.lean` (269 lines), standard axioms
  only. Extends Lopez et al.'s L1 (ratio < 2) to ratio exactly 2 for ℕ.
- T2 itself is **not solved**. Theorem B is open. Both natural negative orderings reduce it to
  one-sided conditions that known constructions fail.

## 5. Bottom line

- #195 is **not solved** here. Several AI-assisted teams are attacking it right now with large
  SAT/compute budgets, and they report no evidence for either answer.
- What this session produced: a concrete explanation (with a running demo) of why the ℕ method
  fails on ℤ, a numerical check of the #196 construction, and an **independent Lean verification
  of the #196 proof** against the official statement, which its own repository lists as unchecked.
- Possible next steps: (1) report the verification (and the missing pinned commit) to the
  authors / the erdosproblems #196 thread; (2) check whether the Kohlmeyer–Kruer list equals Ho's
  list beyond the first 354 terms; (3) for #195, the one route the Lopez draft lists as untried:
  building the positive and negative halves *jointly* under the forced merge rule.

## 6. Session 5: release package and a simpler form of Theorem B
- **Release package:** `release/` (README, Lean files, scripts, notes, SHA256SUMS) and
  `erdos195_release.zip`. Not published anywhere. `gh` is not installed, so publishing to GitHub
  needs the user's own account.
- **Theorem B simplified** (`experiments/t2_analysis.md` §8). With negatives listed by
  magnitude, Theorem B ⟺ there is a 4AP-free list of ℕ₀ that is *good*: for all a and
  1 ≤ u ≤ R(a), not (a ≺ 2a+u ≺ 3a+2u), where R(a) is the running maximal reversal excess.
  (S1) is redundant: it follows from (S2) plus Theorem C. Goodness can be checked on prefixes.
- **Records lemma:** every record w jumps over every window (2a, 2a+R(a)] with a ≺ w, 2a < w.
- Searches: `good_search.py` (sequential, matches the earlier ratio-2 counts exactly),
  `par_exhaust.py` (parallel exhaustive), `good_random.py` (random restarts).
- **Published 2026-11-26:** https://github.com/Roma-Shem/erdos-195-partial-results (public,
  Apache-2.0; local clone `repo/`). Commit by Roma-Shem (noreply email), with a Claude
  Co-Authored-By line. The K–K #196 proof is not redistributed: `lean/verify196/assemble.py`
  downloads it and checks its hash.
- Ratio-5/2 exhaustive search: 1.01·10⁹ nodes, best [0,19), 30/306 subtrees hit the limit.
  Undecided.
- **Theorem A′ (new, Lean-verified):** a listing of ℤ whose monotone 4-APs all have exactly two
  negative terms (shape (−(2s+t), −s, t, 2t+s)). Alternates the Theorem A step on the list and
  its mirror x ↦ −1−x. `fc/ThmA/Sym.lean`, standard axioms. Details and the exact T2 merge
  condition: `experiments/t2_analysis.md` §9.
- **Theorem A″ (new, Lean-verified):** for every K, a listing of ℤ whose monotone 4-APs have exactly
  two negative terms and all terms of absolute value > K. Start the A′ construction from
  [−(K+1), K] in a binary order. Implies Thompson's main theorem (arXiv:2609.13350).
  `fc/ThmA/SymK.lean`. Notes: `experiments/t2_analysis.md` §10 (rules A/B/C, mutual rescue).
- Attack on the last shape (no new theorem): folded listings die at lag ratio 3 (search).
  Lemma: positives sorted by a binary order e and negatives by ¬e give no monotone 4-AP for
  ANY merge. Diagnosis: in the A′ construction, 256 of 302 branching nodes get opposite
  preferences in the two halves and 46 get the same, including the parity node of the
  surviving (−7, −2, 3, 8). `experiments/t2_analysis.md` §11.
