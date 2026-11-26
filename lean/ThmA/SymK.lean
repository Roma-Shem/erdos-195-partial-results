/-
Theorem A″: Theorem A′ with all terms of every monotone 4-AP outside [-K, K].

For every `K` there is a listing of ℤ in which every monotone 4-term arithmetic progression has
exactly two negative terms, and all four of its terms have absolute value `> K`. (In
particular no monotone 4-AP starts, or ends, in a prescribed finite set.)

Method: start the Theorem A′ construction (`ThmA.Sym`) from the block `[-(K+1), K]` sorted by a
binary order. A binary order has no monotone 3-term AP at all. The start block is admissible
(`symGood_start`): its mirror image is again a binary order, because `x ↦ -1 - x` flips every
binary digit (`bit_refl`). A monotone 4-AP with a middle term in the block would put three
terms in the block in monotone order (`thmA_symK_main`).
-/
import ThmA.Sym

namespace ThmA
namespace Sym

/-! ## `x ↦ -1 - x` flips every binary digit -/

lemma emod_refl (x m : ℤ) (hm : 0 < m) : (-1 - x) % m = m - 1 - x % m := by
  have h1 := Int.emod_add_mul_ediv x m
  have h0 := Int.emod_nonneg x (ne_of_gt hm)
  have hlt := Int.emod_lt_of_pos x hm
  have he : -1 - x = (m - 1 - x % m) + m * (-(x / m) - 1) := by linear_combination h1
  rw [he, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma bit_refl (x : ℤ) (k : ℕ) : bit (refl x) k = !bit x k := by
  have hm : (0 : ℤ) < 2 ^ k := by positivity
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold bit refl
  rw [h2, emod_refl x (2 * 2 ^ k) (by omega), emod_refl x (2 ^ k) hm]
  rcases emod_two_mul_cases x (2 ^ k) hm with h | h
  · rw [h]
    have hne : (2 * 2 ^ k - 1 - x % 2 ^ k) ≠ (2 ^ k - 1 - x % 2 ^ k) := by omega
    simp [hne]
  · rw [h]
    have heq : (2 * 2 ^ k - 1 - (x % 2 ^ k + 2 ^ k)) = (2 ^ k - 1 - x % 2 ^ k) := by ring
    have hne : x % 2 ^ k + 2 ^ k ≠ x % 2 ^ k := by omega
    simp [heq, hne]

lemma lowEq_refl {k : ℕ} {a b : ℤ} (h : LowEq k a b) : LowEq k (refl a) (refl b) := by
  unfold refl
  exact Int.ModEq.sub_left _ h

lemma low_low (a : ℤ) (k : ℕ) : LowEq k (low a k) a := by
  show low a k % 2 ^ k = a % 2 ^ k
  exact Int.emod_emod_of_dvd a (dvd_refl _)

/-! ## The start block: `[-(K+1), K]` in a binary order -/

def e₀ : Preference := fun _ _ => false

def startSet (K : ℕ) : Finset ℤ := Finset.Icc (-(K : ℤ) - 1) K

lemma startBlock_exists (K : ℕ) : ∃ B : List ℤ, B.Nodup ∧ (∀ x, x ∈ B ↔ x ∈ startSet K) ∧
    ∀ a b, Before B a b → code e₀ a < code e₀ b := by
  obtain ⟨B, hN, hmem, ho⟩ := sorted_block e₀ [] (startSet K)
  exact ⟨B, hN, fun x => by simpa using hmem x, ho⟩

noncomputable def startBlock (K : ℕ) : List ℤ := Classical.choose (startBlock_exists K)

lemma startBlock_spec (K : ℕ) : (startBlock K).Nodup ∧
    (∀ x, x ∈ startBlock K ↔ x ∈ startSet K) ∧
    ∀ a b, Before (startBlock K) a b → code e₀ a < code e₀ b :=
  Classical.choose_spec (startBlock_exists K)

lemma before_of_mirror {P : List ℤ} {a b : ℤ} (h : Before (mirror P) a b) :
    Before P (refl a) (refl b) :=
  before_mirror.mp (by rw [refl_refl, refl_refl]; exact h)

lemma symGood_start (K : ℕ) : SymGood (startBlock K) := by
  obtain ⟨hN, hmem, ho⟩ := startBlock_spec K
  refine ⟨hN, ?_, ?_, ⟨fun k w => !(e₀ k w), ?_⟩, ⟨fun k w => e₀ k (low (refl w) k), ?_⟩, ?_⟩
  · intro a b c d hab hbc h₁ _ _ _
    exact (binary_no_three (ho a b hab) (ho b c hbc) h₁).elim
  · intro a b c d hab hbc h₁ _ _ _
    exact (binary_no_three (ho _ _ (before_of_mirror hab)) (ho _ _ (before_of_mirror hbc))
      (by simp only [refl]; omega)).elim
  · intro a b c d k hab _ _ _ _ _ _ _ hl hbit
    have hp := (code_lt_iff_split hl hbit).mp (ho a b hab)
    show (!(e₀ k (low a k))) = bit b k
    rw [← hp]
    exact bool_not_other hbit
  · intro a b c d k hab _ _ _ _ _ _ _ hl hbit
    have hl' := lowEq_refl hl
    have hbit' : bit (refl a) k ≠ bit (refl b) k := by
      rw [bit_refl, bit_refl]
      intro h
      apply hbit
      simpa using h
    have hp := (code_lt_iff_split hl' hbit').mp (ho _ _ (before_of_mirror hab))
    show e₀ k (low (refl (low a k)) k) = bit b k
    have hlow : low (refl (low a k)) k = low (refl a) k := low_eq_iff.mpr (lowEq_refl (low_low a k))
    rw [hlow, ← hp, bit_refl]
    exact bool_not_other hbit
  · intro x hx hx0 y hy1 hy2
    have hxs := (hmem x).mp hx
    apply (hmem y).mpr
    simp only [startSet, Finset.mem_Icc] at hxs ⊢
    omega

noncomputable def startP (K : ℕ) : {Q : List ℤ // SymGood Q} := ⟨startBlock K, symGood_start K⟩

/-! ## No monotone 4-AP has a middle term in the start block -/

lemma mem_start_of_abs {K : ℕ} {x : ℤ} (h : |x| ≤ K) : x ∈ (startP K).val := by
  apply ((startBlock_spec K).2.1 x).mpr
  simp only [startSet, Finset.mem_Icc]
  rcases abs_le.mp h with ⟨h1, h2⟩
  omega

lemma thmA_symK_main (K i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : permFun (startP K) i + permFun (startP K) k = 2 * permFun (startP K) j)
    (h₂ : permFun (startP K) j + permFun (startP K) l = 2 * permFun (startP K) k) :
    ([permFun (startP K) i, permFun (startP K) j, permFun (startP K) k,
        permFun (startP K) l].filter (fun x => decide (x < 0))).length = 2 ∧
      (K : ℤ) < |permFun (startP K) i| ∧ (K : ℤ) < |permFun (startP K) j| ∧
      (K : ℤ) < |permFun (startP K) k| ∧ (K : ℤ) < |permFun (startP K) l| := by
  set P₀ := startP K with hP₀
  set f := permFun P₀ with hf
  obtain ⟨hN, hmem, ho⟩ := startBlock_spec K
  have hlight : ¬ (0 ≤ f j ∧ 0 ≤ f k) := fun h =>
    permFun_no_light P₀ i j k l hij hjk hkl h₁ h₂ h.1 h.2
  have hdark : ¬ (f j < 0 ∧ f k < 0) := fun h =>
    permFun_no_dark P₀ i j k l hij hjk hkl h₁ h₂ h.1 h.2
  -- three entries of the start block in index order would form a monotone 3-AP
  have no_three : ∀ a b c : ℕ, a < b → b < c → c < P₀.val.length →
      f a + f c = 2 * f b → False := by
    intro a b c hab hbc hc hap
    have hb : b < P₀.val.length := lt_trans hbc hc
    have ha : a < P₀.val.length := lt_trans hab hb
    have h1 : Before P₀.val (f a) (f b) := by
      rw [hf, permFun_start P₀ a ha, permFun_start P₀ b hb]
      exact before_get hN ha hb hab
    have h2 : Before P₀.val (f b) (f c) := by
      rw [hf, permFun_start P₀ b hb, permFun_start P₀ c hc]
      exact before_get hN hb hc hbc
    exact binary_no_three (ho _ _ h1) (ho _ _ h2) hap
  have hk : ¬ |f k| ≤ K := by
    intro hk
    have hkn := index_of_mem_start P₀ (mem_start_of_abs hk)
    exact no_three i j k hij hjk hkn h₁
  have hj : ¬ |f j| ≤ K := by
    intro hj
    have hjn := index_of_mem_start P₀ (mem_start_of_abs hj)
    have hin : i < P₀.val.length := lt_trans hij hjn
    have hiP : f i ∈ P₀.val := by
      rw [hf, permFun_start P₀ i hin]
      exact List.getElem_mem hin
    have his := (hmem _).mp hiP
    simp only [startSet, Finset.mem_Icc] at his
    apply hk
    rcases abs_le.mp hj with ⟨hj1, hj2⟩
    rw [abs_le]
    constructor <;> by_contra hc <;> push Not at hc <;> omega
  have hk' := lt_abs.mp (not_le.mp hk)
  have hj' := lt_abs.mp (not_le.mp hj)
  refine ⟨exactly_two_negative h₁ h₂ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact hdark ⟨by omega, by omega⟩ |>.elim
  · by_contra hc
    push Not at hc
    exact hlight ⟨by omega, by omega⟩ |>.elim
  all_goals
    apply lt_abs.mpr
    by_contra hc
    push Not at hc
    omega

end Sym
end ThmA

open ThmA.Sym in
/-- **Theorem A″.** For every `K` there is a listing `f : ℕ ≃ ℤ` of the integers such that
every 4-term arithmetic progression occurring in index order `i < j < k < l` (increasing or
decreasing) has exactly two negative terms, and all four of its terms have absolute value
greater than `K`. -/
theorem thmA_symK (K : ℕ) :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2 ∧
        (K : ℤ) < |f i| ∧ (K : ℤ) < |f j| ∧ (K : ℤ) < |f k| ∧ (K : ℤ) < |f l| := by
  refine ⟨Equiv.ofBijective (permFun (startP K))
    ⟨permFun_injective (startP K), permFun_surjective (startP K)⟩, ?_⟩
  intro i j k l hij hjk hkl h₁ h₂
  exact thmA_symK_main K i j k l hij hjk hkl h₁ h₂
