# Theorem A: a list of ℤ whose monotone 4-APs all have ≥ 2 negative terms

Status: proof written 2026-11-26 by adapting Kohlmeyer–Kruer (KK, Erdős #196).
**Formalized and checked in Lean 4** (v4.33.1, the Mathlib pinned by google-deepmind/
formal-conjectures @ 9097e2f): `fc/ThmA/Bits.lean` (215 lines) + `fc/ThmA/Main.lean`
(629 lines). Theorem `thmA` depends only on `[propext, Classical.choice, Quot.sound]`.
There's no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Build:
`lake build ThmA.Main`, audit: `lake env lean ThmA/Audit.lean`. **Not peer-reviewed by a
human.**

Lean statement (self-contained, uses only core definitions):
```lean
theorem thmA :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      2 ≤ ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length
``` Checked numerically (`verify_virtual.py`): the
first 4 stages give a prefix of **951,882 entries** (63,866 nonnegatives up to 888,027 and all
negatives down to −888,027). Every light 4-AP whose first two listed terms lie in it was
checked: **0 monotone, 0 closure violations** (170 s). The checker was validated on planted
violations (it catches all light ones and correctly ignores APs with ≥ 2 negatives). As far as I could find it isn't stated in the 2026 literature on #195
(Thompson 2609.13350, Geneson 2608.12604, Lopez et al.), but it's a fairly direct
extension of KK, so treat novelty with caution.

**Theorem A.** There is a bijection p : ℕ → ℤ such that every monotone 4-term arithmetic
progression in p has at least two negative terms. (Negating all values: there's also one in
which every monotone 4-AP has at least two positive terms.)

Call a 4-AP *light* if at most one of its terms is negative.

## Why light monotone APs are of only three kinds
In a monotone 4-AP the position order equals the value order or its reverse. With exactly one
negative term, that term is the minimum value, hence first in position (values increasing) or
last in position (values decreasing). So light monotone 4-APs are:
- (K0) all terms ≥ 0;
- (K1) (−u, a, b, c) listed in this order, values increasing;
- (K2) (c, b, a, −u) listed in this order, values decreasing.

## Setup (KK notation; see the KK paper §§2–5)
Binary residue nodes η = (k, r) on ℤ, bit_η, first-differing node η(a,b), binary orders ≺_e:
all of KK §2 holds verbatim on ℤ (2-adic digits). Lemma 2.2 (alternation) and Lemma 2.3 (no
3-AP in ≺_e) are sign-free. Only the inequalities "c ≤ 2b, d ≤ 2c" used a, b ≥ 0.

A finite list P of distinct integers is **admissible** if
- (i) *Closure:* for every light AP (a, b, c, d) with a <_P b <_P c: d ∈ P and d <_P c;
- (ii) *Compatibility:* there is e₀ with e₀(η(a,b)) = bit_{η(a,b)}(b) whenever a <_P b, the AP
  (a, b, 2b−a, 3b−2a) is light, and c = 2b−a, d = 3b−2a are ≥ 0 and not in P;
- (iii) *Schedule invariant:* P ∩ ℤ_{<0} = {−1, …, −M}, where M = max(P ∩ ℕ₀) (M = 0 if empty).

Note: (i) applied to (K2) says a decreasing triple (3x+2u, 2x+u, x) in P forces −u ∈ P
*before* x. So "insert −u early enough" is part of closure.

## Extension step
Given admissible P (old set S = supp P, U = M) and a finite F ⊆ ℕ₀:
1. Adapted assignment e exactly as KK §4. Rule (ii) ("prefer the child containing old entries")
   counts negative old entries too.
2. **Saturation with shift U:** choose finite A ⊆ ℕ₀, A ⊇ (S ∩ ℕ₀) ∪ F, such that for every
   η ∈ R(P) and x, y ∈ C_η ∩ ℕ₀ with bit(x) = e(η) ≠ bit(y), x ≤ 2y + U, y ∈ A: x ∈ A.
   Exists by KK Lemma 3.1 with weight w(n) = 2^{ρ(n)}(n + U):
   ρ(x) < ρ(y) and x ≤ 2y + U give w(x) ≤ 2^{ρ(x)}·2(y+U) ≤ w(y).
3. B = A∖S sorted by ≺_e; M′ = max(S ∪ A) ∩ ℕ₀; N = (−(M+1), −(M+2), …, −M′).
4. Q = P ∥ B ∥ N.

**Claim: Q is admissible.** (iii) holds by construction.

*Closure.* Let (a, b, c, d) be light with a <_Q b <_Q c.
- A negative term of a light AP is an endpoint, so b, c ∉ N. If a ∈ N then b ∈ N (N is last),
  which is impossible. So a, b, c ∈ P ∪ B.
- c ∈ P: then a, b ∈ P, so use closure of P.
- a, b, c ∈ B: impossible by Lemma 2.3.
- c ∈ B, a ∈ P, and d < 0: then d is the only negative, so the values decrease: a = c+2r,
  b = c+r, d = c−r with r > c ≥ 0. So a ≥ 2r and a ≤ M, giving u = −d ≤ r ≤ M/2. By (iii)
  for P, d ∈ P, so d precedes c. ✓ (**This is where the schedule is used.**)
- c ∈ B, a ∈ P, d ≥ 0, d ∉ S. Here b ≥ 0 (b is not an endpoint), so d = 2c − b ≤ 2c.
  KK Cases 1 and 2 go through verbatim: η(a,b) ∈ R(P), d has the preferred bit, and
  saturation (y = c, x = d ≤ 2c ≤ 2c+U) gives d ∈ B with d ≺_e c. ✓
  In Case 2 the conclusion η ∈ R(P) uses rule (ii) with the old entry a, which may be negative.

*Compatibility* with e⁺ = (e on R(P), 1−e elsewhere), exactly KK formula (5.2):
take a <_Q b with c, d ≥ 0 outside Q and the AP light. Then b ≥ 0, so b ∈ P ∪ B, so a ∉ N,
so a ∈ P ∪ B.
- η ∈ R(P), b ∈ P: then a ∈ P; use compatibility of P.
- η ∈ R(P), b ∈ B, bit(b) ≠ e(η): c has the preferred bit and c = 2b − a ≤ 2b + U because
  a ≥ −U by (iii). Saturation gives c ∈ A ⊆ Q, a contradiction.
- η ∉ R(P): KK verbatim (a ∈ P: rule (ii); a ∈ B: a ≺_e b).
Elements of N never occur as the first term of a requirement, because nothing real follows
them in Q. So e⁺ remains compatible after appending N. ∎

## The list
Start from the empty list. At stage t apply the step with F = {least n ≥ 0 not yet listed}.
Every nonnegative is eventually listed. M′ → ∞, so every negative is eventually listed.
Every element keeps its finite position. A light monotone 4-AP would lie inside some stage Q,
contradicting closure (i). ∎

## What this does and doesn't give for #195
- Every monotone 4-AP must contain **at least two negative terms**: the two-negative shape
  T2 (−(2s+t), −s, t, 2t+s), the three-negative shape T3, or all-negative APs.
- The negatives are listed in increasing magnitude blocks (−(M+1) … −M′). That's why
  all-negative and T3 progressions are not controlled. The schedule *forces* every −u with
  u ≤ M/2 to be present once the positives reach M (see the closure case above). A one-sided
  4-AP-free list of the negatives, like Ho's, lists small magnitudes very late (8 after 2623),
  so the two requirements pull against each other. That is the exact place where the
  "joint halves" approach is stuck.
