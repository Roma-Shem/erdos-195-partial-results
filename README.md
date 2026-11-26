# Erdős #195: Lean-verified partial results

> **Status:** research notes, **not peer-reviewed**. Every theorem below is checked by Lean 4.
> No mathematician has reviewed the arguments yet, and novelty has only been checked against
> the sources listed at the end. Corrections and comments are welcome: please open an issue.

## The problem

[Erdős problem #195](https://www.erdosproblems.com/195) asks for the largest k such that every
listing of the integers (a bijection f : ℕ → ℤ) contains a *monotone* k-term arithmetic
progression: k terms of an AP that appear in the list in increasing order, or in decreasing
order. It is known that 3 ≤ k ≤ 4, so the open question is:

> **Is there a listing of ℤ with no monotone 4-term arithmetic progression?**

The same question for ℕ (problem #196) was answered "yes" in September 2026, by B. S. Ho
(arXiv:2609.12780) and, independently and with a Lean proof, by Kohlmeyer and Kruer.

## Results

### Theorem A′: only one shape of progression is left

```lean
theorem thmA_sym :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2
```

There is a listing of ℤ in which every monotone 4-AP has **exactly two** negative terms. Up to
reversal, such a progression is (−(2s+t), −s, t, 2t+s) with s ≥ 1 and t ≥ 0. All other sign
patterns can be avoided at the same time, so any proof that the answer to #195 is 4 has to
use progressions of this one shape.

*Idea.* The map x ↦ −1 − x swaps the nonnegative and the negative integers, sends APs to APs
and keeps the list order. Theorem A's proof shows that appending numbers of one sign never
breaks the invariants that protect the other sign. So the construction alternates Theorem A's
extension step on the list (a block of nonnegatives) and on its mirror image (a block of
negatives). Theorem A's single bound splits into a saturation bound and a weaker schedule.
File: [`lean/ThmA/Sym.lean`](lean/ThmA/Sym.lean) (it builds on Theorem A's files).

### Theorem A″: and all of its terms can be pushed outside any [−K, K]

```lean
theorem thmA_symK (K : ℕ) :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2 ∧
        (K : ℤ) < |f i| ∧ (K : ℤ) < |f j| ∧ (K : ℤ) < |f k| ∧ (K : ℤ) < |f l|
```

For every K there is a listing of ℤ in which every monotone 4-AP has exactly two negative
terms, and all four of its terms have absolute value greater than K.

*Idea.* Start the Theorem A′ construction from the block [−(K+1), K] sorted by a binary order.
A binary order contains no monotone 3-term AP, and its mirror image is again a binary order,
because x ↦ −1−x flips every binary digit. A monotone 4-AP with a middle term in the block
would put three of its terms inside the block in monotone order.

This implies the main theorem of W. Thompson (arXiv:2609.13350): for every finite A ⊂ ℤ there
is a listing with no 4-AP in occurrence order whose first term lies in A. (His refinement
about the first entries 0, 1, 3, … is not covered.) File:
[`lean/ThmA/SymK.lean`](lean/ThmA/SymK.lean).

### Theorem A: every monotone 4-AP can be forced to use at least two negative numbers

```lean
theorem thmA :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      2 ≤ ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length
```

There is a listing of ℤ in which every monotone 4-AP has at least two negative terms. So
#195 comes down to the progressions with two, three or four negative terms.

*Idea.* Start from the Kohlmeyer–Kruer construction for ℕ (binary residue orders, adapted
preference assignments, saturated finite extensions). After each stage, insert the negative
numbers of the next magnitude block as "virtual old elements", and relax the saturation bound
to x ≤ 2y + U. Files: [`lean/ThmA/Bits.lean`](lean/ThmA/Bits.lean),
[`lean/ThmA/Main.lean`](lean/ThmA/Main.lean).

### Theorem C: a listing can't keep its lag at ratio 2

```lean
theorem thmC_nat (K : ℕ) : ¬ ∃ f : ℕ ≃ ℕ,
    (∀ i j k l : ℕ, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False) ∧
    ∀ i j : ℕ, i < j → f i ≤ 2 * f j + K

theorem thmC_int (K : ℕ) : ¬ ∃ f : ℕ ≃ ℤ,
    (∀ i j k l : ℕ, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False) ∧
    ∀ i j : ℕ, i < j → |f i| ≤ 2 * |f j| + K
```

A listing with no monotone 4-AP can't keep every earlier entry at most 2·(any later
entry) + K, for any constant K. In other words, it has to list some very large numbers very
early.

*Idea.* The case K = 0 is a finite search tree whose branches all die within 11 steps. The Lean
kernel evaluates it with plain `decide`. General K reduces to K = 0: keep only the multiples
of K + 1, in their listed order, and divide by K + 1.

For ℕ this extends the "lag ratio < 2" obstruction in the Lopez et al. draft to ratio exactly 2,
with any additive constant. For ℤ it is weaker than their SAT-certified ratio-9/2 bound, but it
is checked by the Lean kernel. File: [`lean/ThmA/LagC.lean`](lean/ThmA/LagC.lean).

### Independent check of the #196 Lean proof

[`lean/verify196/`](lean/verify196/) rebuilds Kohlmeyer–Kruer's Lean proof against the
definitions of Google DeepMind's Formal Conjectures, and proves the official statement:

```lean
theorem erdos196_official_form : ¬ ∀ (f : ℕ ≃ ℕ), HasMonotoneAP f 4
```

Their repository lists the proof as "uploaded; not checked". It compiles, using only standard
axioms. The Formal Conjectures commit their paper pins (`8432eac`) can't be found, so the check
uses commit `9097e2f`. Their repository has no license, so their proof is not copied here:
`assemble.py` downloads it and checks its SHA-256 against their own SHA256SUMS. It takes
lines 1–629 (dropping only their `target` wrapper, which needs a private macro), and adds the
header and footer from this folder.

### Axioms

`#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for `thmA_symK`, `thmA_sym`, `thmA`,
`thmA'`, `thmC_nat`, `thmC_int` and `erdos196_official_form`. The kernel search `LagC.search_ok` uses
only `[propext, Quot.sound]`. No `sorry`, no `native_decide`. See
[`lean/ThmA/Audit.lean`](lean/ThmA/Audit.lean) and [`lean/ThmA/AuditC.lean`](lean/ThmA/AuditC.lean).

## Reproducing

You need Lean `v4.33.1` and the Mathlib pinned by
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
cd fc
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
```

Copy `lean/ThmA/` to `fc/ThmA/`, then append this to `fc/lakefile.toml`:

```toml
[[lean_lib]]
name = "ThmA"
globs = ["ThmA.+"]
```

Then, from `fc/`:

```sh
lake build ThmA
lake env lean ThmA/Audit.lean
lake env lean ThmA/AuditC.lean
lake env lean ThmA/AuditSym.lean

python <this repo>/lean/verify196/assemble.py Verify196_standalone.lean
lake env lean Verify196_standalone.lean
```

The #196 check imports all of Mathlib and took about 8 minutes on a 16-core laptop. The
`ThmA` files use targeted imports and build much faster.

## What is still open

After Theorem A′, only the shape (−(2s+t), −s, t, 2t+s) is left. Write L₊ and L₋ for the
orders induced on the nonnegatives and on the negatives. Put X = [−(2s+t) comes before −s] and
Y = [t comes before 2t+s]. This progression is not monotone if and only if

> X and Y ⇒ t comes before −s,  and  (not X) and (not Y) ⇒ −s comes before t.

X is a "reversal" in L₋ (a number of magnitude 2s+t > 2s listed before −s), and "not Y" is a
reversal in L₊. By Theorem C, both halves must have reversals of unbounded size. In the
Theorem A′ listing, the reversals inside each block of negatives force some positive numbers
too early. In the first 303 entries, exactly one monotone 4-AP survives: (−7, −2, 3, 8).
Theorem A″ shows that such progressions can be pushed to have all terms of absolute value > K,
for any fixed K. In symmetric coordinates the rule says: a number listed after a much larger
number of its own sign must come after a certain number of the other sign, unless the matching
reversal also occurs on the other side (a "mutual rescue"). See `notes/t2_analysis.md`,
sections 9 and 10.

An earlier reduction (section 8) treats the case where the negative numbers are listed in
order of size. There, "every monotone 4-AP has at least three negative terms" is equivalent to
a single condition on listings of ℕ that can be checked one step at a time:

> there is a listing of ℕ₀ without monotone 4-APs such that, for every a and every
> 1 ≤ u ≤ R(a), the terms a, 2a+u, 3a+2u do **not** appear in this order,

where R(a) is the largest "reversal excess" y − 2t over all t listed up to a and all y listed
before t. The Ho / Kohlmeyer–Kruer listing fails this condition (witness: 15, 4, −7, −18).
Computer searches have found neither a contradiction nor such a listing.

## Contents

| path | contents |
|---|---|
| `lean/ThmA/Bits.lean`, `Main.lean` | Theorem A |
| `lean/ThmA/Sym.lean` | Theorem A′ (the construction from any admissible start) |
| `lean/ThmA/SymK.lean` | Theorem A″ |
| `lean/ThmA/LagC.lean` | Theorem C |
| `lean/ThmA/Audit.lean`, `AuditC.lean`, `AuditSym.lean` | exact statements and axiom audits |
| `lean/verify196/` | #196 proof check (header, footer, download-and-assemble script) |
| `experiments/` | Python: the K–K and Ho constructions, numerical checks of Theorems A and A′, lag and "good listing" searches |
| `notes/` | working notes: merge criterion, Theorem A proof, two-negative analysis, session log |

## How this was made

**Authors:** [Roma-Shem](https://github.com/Roma-Shem) and Claude (Anthropic).

The work was directed by Roma-Shem and carried out with Claude in Claude Code, in November 2026. Claude wrote the arguments, the code and the Lean proofs. Lean checked the
final statements. The session notes in `notes/` record the process, including dead ends.

## Sources

- Erdős problem #195: https://www.erdosproblems.com/195
- B. S. Ho, arXiv:2609.12780 (Erdős #196)
- Kohlmeyer–Kruer, #196 with a Lean proof: https://github.com/lkruer/conjectures
- A. Lopez et al., draft on #195–#197: https://github.com/Alex-lop/erdos-195-197-paper
- J. Geneson, arXiv:2608.12604
- W. Thompson, *Avoiding four-term progressions from finitely many starts*, arXiv:2609.13350
- Davis, Entringer, Graham, Simmons, *On permutations containing no long arithmetic
  progressions*, Acta Arith. 34 (1977)
- Google DeepMind, Formal Conjectures: https://github.com/google-deepmind/formal-conjectures

## License

Apache License 2.0 (see `LICENSE`). `lean/verify196/header.lean` contains definitions and
lemmas copied verbatim from Formal Conjectures, Copyright 2025 The Formal Conjectures Authors,
Apache 2.0. See `NOTICE`.
