/-
Standalone independent check of the Kohlmeyer–Kruer Lean proof of Erdős #196.

* Imports only Mathlib (the version pinned by google-deepmind/formal-conjectures @ 9097e2f,
  Lean v4.33.1).
* The three definitions below are copied VERBATIM from
  formal-conjectures/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean
  (lines 51-52, 129-130, 246-247; lemmas 73-92, 158-181 with proofs), inside the same `variable {α} [AddCommMonoid α]` context.
* The proof body is lines 1-629 of lkruer/conjectures problems/erdos-196/lean/Erdos196.lean,
  byte-for-byte (sha256 e65c98a9...2826); only their `target` wrapper is dropped.
-/
import Mathlib

section FCDefs
variable {α : Type*} [AddCommMonoid α]

/--
A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
when considering images under arbitrary functions.
-/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`.
-/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

-- Lemmas copied verbatim (with proofs) from the same file, lines 73-92 and 158-181:
namespace List.IsAPOfLengthWith

variable {s : List α} {l : ℕ} {a d : α}

theorem length (h : s.IsAPOfLengthWith l a d) : s.length = l := by
  cases h <;> simp_all

/-- An arithmetic progression with first term `a` and difference `d` is of length zero if and only
if `s` is empty. -/
@[simp]
theorem zero : s.IsAPOfLengthWith 0 a d ↔ s = [] := by
  simp [IsAPOfLengthWith]

/-- An arithmetic progression with first term `a` and difference `d` is of length one if and only
if `s` is a singleton. -/
@[simp]
theorem one : s.IsAPOfLengthWith 1 a d ↔ s = [a] := by
  simp [IsAPOfLengthWith]

end List.IsAPOfLengthWith
namespace List.IsAPOfLength

open List.IsAPOfLengthWith

variable {s : List α} {l : ℕ}

theorem length (h : s.IsAPOfLength l) : s.length = l := by
  obtain ⟨_, _, h⟩ := h
  exact h.length

/-- Only the empty list is a finite arithmetic progression of length $0$. -/
@[simp] theorem zero : s.IsAPOfLength 0 ↔ s = [] := by simp [IsAPOfLength]

/-- Only singletons are finite arithmetic progressions of length $1$. -/
@[simp] theorem one : s.IsAPOfLength 1 ↔ ∃ a, s = [a] := by simp [IsAPOfLength]

/-- If a list is an arithmetic progression of lengths `l₁` and `l₂`, then the lengths are
equal. -/
theorem congr {s : List α} {l₁ l₂ : ℕ}
    (h₁ : s.IsAPOfLength l₁) (h₂ : s.IsAPOfLength l₂) :
    l₁ = l₂ := by
  rw [← h₁.length, h₂.length]

end List.IsAPOfLength

end FCDefs

/-- Official Formal Conjectures statement of Erdős #196 (as of commit 9097e2f), verbatim
proposition: `theorem erdos_196 : ¬ ∀ (f : ℕ ≃ ℕ), HasMonotoneAP f 4`. -/
def Erdos196Statement : Prop := ¬ ∀ (f : ℕ ≃ ℕ), HasMonotoneAP f 4

namespace Bounty
