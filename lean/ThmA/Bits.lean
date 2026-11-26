/-
Theorem A (partial result towards Erdős #195), part 1: 2-adic digits on ℤ and binary orders.

This adapts the ℕ-based bit machinery of Kohlmeyer–Kruer (Erdős #196, Lean file
`Erdos196.lean`) to the integers, using residues modulo powers of two instead of `Nat.testBit`.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ThmA

/-- Residue of `a` modulo `2^k` (in `[0, 2^k)`); it names the binary residue node at depth `k`. -/
def low (a : ℤ) (k : ℕ) : ℤ := a % 2 ^ k

/-- `a` and `b` agree on their lowest `k` binary (2-adic) digits. -/
def LowEq (k : ℕ) (a b : ℤ) : Prop := Int.ModEq (2 ^ k) a b

/-- The 2-adic digit of `a` at position `k` (two's complement for negative `a`). -/
def bit (a : ℤ) (k : ℕ) : Bool := decide (a % 2 ^ (k + 1) ≠ a % 2 ^ k)

lemma low_eq_iff {k : ℕ} {a b : ℤ} : low a k = low b k ↔ LowEq k a b := Iff.rfl

lemma LowEq.symm {k : ℕ} {a b : ℤ} (h : LowEq k a b) : LowEq k b a := Int.ModEq.symm h

lemma LowEq.trans {k : ℕ} {a b c : ℤ} (h : LowEq k a b) (h' : LowEq k b c) :
    LowEq k a c := Int.ModEq.trans h h'

lemma LowEq.mono {k l : ℕ} {a b : ℤ} (h : LowEq k a b) (hl : l ≤ k) : LowEq l a b :=
  Int.ModEq.of_dvd (pow_dvd_pow 2 hl) h

lemma lowEq_zero (a b : ℤ) : LowEq 0 a b := by
  simp [LowEq, Int.ModEq]

/-- A residue modulo `2m` is the residue modulo `m`, possibly plus `m`. -/
lemma emod_two_mul_cases (x m : ℤ) (hm : 0 < m) :
    x % (2 * m) = x % m ∨ x % (2 * m) = x % m + m := by
  have h1 : x % (2 * m) % m = x % m := Int.emod_emod_of_dvd x (dvd_mul_left m 2)
  have hy0 : 0 ≤ x % (2 * m) := Int.emod_nonneg _ (by omega)
  have hy1 : x % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
  have h2 := Int.emod_add_mul_ediv (x % (2 * m)) m
  have hq0 : 0 ≤ x % (2 * m) / m := Int.ediv_nonneg hy0 hm.le
  have hq1 : x % (2 * m) / m < 2 := Int.ediv_lt_of_lt_mul hm (by linarith)
  rw [h1] at h2
  rcases (show x % (2 * m) / m = 0 ∨ x % (2 * m) / m = 1 by omega) with h | h
  · left
    rw [h] at h2
    linarith
  · right
    rw [h] at h2
    linarith

/-- Two numbers agreeing below position `k` agree at position `k` iff they agree below `k+1`. -/
lemma bit_eq_iff {k : ℕ} {a b : ℤ} (h : LowEq k a b) :
    bit a k = bit b k ↔ LowEq (k + 1) a b := by
  have hm : (0 : ℤ) < 2 ^ k := by positivity
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold bit LowEq Int.ModEq at *
  rw [hpow]
  rcases emod_two_mul_cases a (2 ^ k) hm with ha | ha <;>
    rcases emod_two_mul_cases b (2 ^ k) hm with hb | hb <;>
    rw [ha, hb] <;> simp only [decide_eq_decide] <;> clear ha hb <;>
    generalize a % 2 ^ k = ra at * <;> generalize b % 2 ^ k = rb at * <;>
    generalize (2 : ℤ) ^ k = m at * <;> omega

lemma LowEq.bit_eq {k i : ℕ} {a b : ℤ} (h : LowEq k a b) (hi : i < k) : bit a i = bit b i :=
  (bit_eq_iff (h.mono hi.le)).mpr (h.mono (by omega))

lemma ap_low {a b c : ℤ} {k : ℕ} (h : a + c = 2 * b) (hl : LowEq k a b) :
    LowEq (k + 1) a c := by
  unfold LowEq at *
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨t, ht⟩ := hl
  refine ⟨t, ?_⟩
  rw [pow_succ]
  linear_combination 2 * ht + h

lemma first_difference {a b : ℤ} (hne : a ≠ b) :
    ∃ k, LowEq k a b ∧ bit a k ≠ bit b k := by
  classical
  have hex : ∃ k, ¬ LowEq (k + 1) a b := by
    refine ⟨(b - a).natAbs, ?_⟩
    intro h
    unfold LowEq at h
    rw [Int.modEq_iff_dvd] at h
    have hlt : (b - a).natAbs < ((2 : ℤ) ^ ((b - a).natAbs + 1)).natAbs := by
      rw [Int.natAbs_pow]
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [h2]
      have := Nat.lt_two_pow_self (n := (b - a).natAbs + 1)
      omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hlt
    exact hne (by linarith)
  have hlow : LowEq (Nat.find hex) a b := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      exact lowEq_zero a b
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [hj]
      exact not_not.mp hmin
  refine ⟨Nat.find hex, hlow, ?_⟩
  intro hb
  exact Nat.find_spec hex ((bit_eq_iff hlow).mp hb)

/-- In a 3-term AP `a, b, c`, the first differing node of `(a,b)` is shared by `(b,c)`,
and the digits alternate there. -/
lemma ap3_bits {a b c : ℤ} {k : ℕ} (h : a + c = 2 * b) (hl : LowEq k a b) :
    LowEq k b c ∧ bit c k = bit a k := by
  have hac := ap_low h hl
  refine ⟨hl.symm.trans (hac.mono (Nat.le_succ k)), ?_⟩
  exact ((bit_eq_iff (hac.mono (Nat.le_succ k))).mpr hac).symm

lemma progression_bits {a b c d : ℤ} {k : ℕ} (h₁ : a + c = 2 * b)
    (h₂ : b + d = 2 * c) (hl : LowEq k a b) :
    low b k = low a k ∧ low c k = low a k ∧ low d k = low a k ∧
      bit c k = bit a k ∧ bit d k = bit b k := by
  have hac := ap_low h₁ hl
  have hbc : LowEq k b c := hl.symm.trans (hac.mono (Nat.le_succ k))
  have hbd := ap_low h₂ hbc
  refine ⟨(low_eq_iff.mpr hl).symm,
    (low_eq_iff.mpr (hac.mono (Nat.le_succ k))).symm,
    (low_eq_iff.mpr (hbd.mono (Nat.le_succ k))).symm.trans (low_eq_iff.mpr hl).symm,
    ((bit_eq_iff (hac.mono (Nat.le_succ k))).mpr hac).symm,
    ((bit_eq_iff (hbd.mono (Nat.le_succ k))).mpr hbd).symm⟩

/-! ## Binary orders (as in Kohlmeyer–Kruer §2), now on ℤ -/

/-- A preference assignment: at node `(k, r)` it names the preferred digit. -/
abbrev Preference := ℕ → ℤ → Bool

def key (e : Preference) (a : ℤ) (k : ℕ) : Bool :=
  if bit a k = e k (low a k) then false else true

def code (e : Preference) (a : ℤ) : Lex (ℕ → Bool) :=
  toLex (key e a)

lemma key_eq_of_low {e : Preference} {a b : ℤ} {k : ℕ} (h : LowEq k a b) :
    ∀ i < k, key e a i = key e b i := by
  intro i hi
  have hw : low a i = low b i := low_eq_iff.mpr (h.mono (Nat.le_of_lt hi))
  simp only [key, h.bit_eq hi, hw]

lemma code_lt_of_split {e : Preference} {a b : ℤ} {k : ℕ}
    (hl : LowEq k a b) (hne : bit a k ≠ bit b k)
    (hp : bit a k = e k (low a k)) : code e a < code e b := by
  change ∃ i, (∀ j, j < i → key e a j = key e b j) ∧ key e a i < key e b i
  refine ⟨k, key_eq_of_low hl, ?_⟩
  have hb : bit b k ≠ e k (low b k) := by
    rw [← low_eq_iff.mpr hl, ← hp]
    exact hne.symm
  simp [key, hp, hb]

lemma code_lt_iff_split {e : Preference} {a b : ℤ} {k : ℕ}
    (hl : LowEq k a b) (hne : bit a k ≠ bit b k) :
    code e a < code e b ↔ bit a k = e k (low a k) := by
  constructor
  · intro hab
    by_contra hp
    have hb : bit b k = e k (low b k) := by
      rw [← low_eq_iff.mpr hl]
      cases ha : bit a k <;> cases hb : bit b k <;>
        cases he : e k (low a k) <;> simp_all
    exact lt_asymm hab (code_lt_of_split hl.symm hne.symm hb)
  · exact code_lt_of_split hl hne

lemma code_injective (e : Preference) : Function.Injective (code e) := by
  intro a b heq
  by_contra hne
  obtain ⟨k, hl, hd⟩ := first_difference hne
  have hk : key e a k = key e b k := congrFun heq k
  have hw := low_eq_iff.mpr hl
  simp only [key, hw] at hk
  cases ha : bit a k <;> cases hb : bit b k <;>
    cases hp : e k (low b k) <;> simp_all

/-- Binary orders contain no monotone 3-term progression (KK Lemma 2.3). -/
lemma binary_no_three {e : Preference} {a b c : ℤ}
    (hab : code e a < code e b) (hbc : code e b < code e c)
    (hap : a + c = 2 * b) : False := by
  have hne : a ≠ b := fun h => (ne_of_lt hab) (congrArg (code e) h)
  obtain ⟨k, hl, hd⟩ := first_difference hne
  obtain ⟨hlow, hbit⟩ := ap3_bits hap hl
  have hdiff : bit b k ≠ bit c k := by rw [hbit]; exact hd.symm
  have ha := (code_lt_iff_split hl hd).mp hab
  have hb := (code_lt_iff_split hlow hdiff).mp hbc
  rw [← low_eq_iff.mpr hl] at hb
  exact hd (ha.trans hb.symm)

def shortCode (e : Preference) (K : ℕ) (a : ℤ) : Lex (Fin K → Bool) :=
  toLex (fun i => key e a i)

noncomputable def rank (e : Preference) (K : ℕ) (a : ℤ) : ℕ :=
  ((Fintype.orderIsoFinOfCardEq (Lex (Fin K → Bool)) rfl).symm (shortCode e K a)).val

lemma rank_lt_of_split {e : Preference} {K k : ℕ} {a b : ℤ} (hk : k < K)
    (hl : LowEq k a b) (hne : bit a k ≠ bit b k)
    (hp : bit a k = e k (low a k)) : rank e K a < rank e K b := by
  have hshort : shortCode e K a < shortCode e K b := by
    change ∃ i : Fin K, (∀ j, j < i → key e a j = key e b j) ∧
      key e a i < key e b i
    refine ⟨⟨k, hk⟩, fun j hj => key_eq_of_low hl j hj, ?_⟩
    have hb : bit b k ≠ e k (low b k) := by
      rw [← low_eq_iff.mpr hl, ← hp]
      exact hne.symm
    simp [key, hp, hb]
  exact (Fintype.orderIsoFinOfCardEq (Lex (Fin K → Bool)) rfl).symm.strictMono hshort

end ThmA
