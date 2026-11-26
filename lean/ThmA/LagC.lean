/-
Theorem C: no listing of the natural numbers (or the integers) without monotone 4-term
arithmetic progressions has "lag" `y ≤ 2t + K` (every number listed before `t` is at most
`2t + K`), for any constant `K`.

Proof: the case `K = 0` is a finite exhaustive search, evaluated here by the Lean kernel
(`search_ok`). Every prefix of such a listing is a node of a finite search tree whose branches
all die within 11 steps (soundness: `base`). General `K` reduces to `K = 0` by restricting to the
multiples of `K + 1` and re-enumerating them (`core`).
-/
import Mathlib.Order.OrderIsoNat
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Unbundled.Abs

namespace LagC

/-! ## The finite search (K = 0) -/

/-- The least natural number missing from `P` (it is `≤ P.length`). -/
def lo (P : List ℕ) : ℕ := ((List.range (P.length + 1)).filter (fun v => decide (v ∉ P))).headD 0

/-- Appending `x` keeps the prefix closed: whenever `a, b, x` occur in this order as a 3-AP,
the fourth term `2x - b` (if it is a natural number) is already listed. -/
def legal (P : List ℕ) (x : ℕ) : Bool :=
  P.all fun b => decide (x ≤ 2 * b → 2 * b - x ∈ P → P.idxOf (2 * b - x) < P.idxOf b →
    b ≤ 2 * x → 2 * x - b ∈ P)

def maxl (P : List ℕ) : ℕ := P.foldr max 0

/-- Possible next entries: none if the least missing number is already stranded
(`2 * lo P < max P`), otherwise all unlisted `x ≤ 2 * lo P` that keep the prefix closed. -/
def cands (P : List ℕ) : List ℕ :=
  if 2 * lo P < maxl P then [] else
    (List.range (2 * lo P + 1)).filter fun x => decide (x ∉ P) && legal P x

/-- `safe n P`: every chain of admissible extensions of `P` dies within `n` steps. -/
def safe : ℕ → List ℕ → Bool
  | 0, P => (cands P).isEmpty
  | n + 1, P => (cands P).all fun x => safe n (P ++ [x])

set_option maxRecDepth 100000 in
/-- The exhaustive search, checked by the kernel. -/
theorem search_ok : safe 11 [0] = true := by decide

/-! ## Soundness of the search -/

lemma lo_not_mem (P : List ℕ) : lo P ∉ P := by
  classical
  set F := (List.range (P.length + 1)).filter (fun v => decide (v ∉ P)) with hF
  have hne : F ≠ [] := by
    intro h
    rw [hF, List.filter_eq_nil_iff] at h
    have hsub : Finset.range (P.length + 1) ⊆ P.toFinset := by
      intro v hv
      have := h v (List.mem_range.mpr (Finset.mem_range.mp hv))
      simpa using this
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le P
    rw [Finset.card_range] at h1
    omega
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have hlo : lo P = x := by
    unfold lo
    rw [← hF, hx]
    rfl
  have hmem : x ∈ F := by rw [hx]; exact List.mem_cons_self
  rw [hF, List.mem_filter] at hmem
  rw [hlo]
  simpa using hmem.2

lemma maxl_le {P : List ℕ} {c : ℕ} (h : ∀ v ∈ P, v ≤ c) : maxl P ≤ c := by
  induction P with
  | nil => simp [maxl]
  | cons a t ih =>
      simp only [maxl, List.foldr_cons] at ih ⊢
      exact max_le (h a List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem a hv))

section Soundness

variable (f : ℕ ≃ ℕ)

/-- The first `n` entries of the listing `f`. -/
def pre (n : ℕ) : List ℕ := (List.range n).map f

lemma mem_pre {n v : ℕ} : v ∈ pre f n ↔ ∃ i < n, f i = v := by
  simp [pre]

lemma pre_succ (n : ℕ) : pre f (n + 1) = pre f n ++ [f n] := by
  simp [pre, List.range_succ]

lemma pre_nodup (n : ℕ) : (pre f n).Nodup :=
  List.Nodup.map f.injective List.nodup_range

lemma idx_pre {n i : ℕ} (hi : i < n) : (pre f n).idxOf (f i) = i := by
  have hlen : i < (pre f n).length := by simpa [pre] using hi
  have hget : (pre f n)[i] = f i := by simp [pre]
  have := (pre_nodup f n).idxOf_getElem i hlen
  rwa [hget] at this

variable {f}

/-- The next entry of the listing is always an admissible candidate. -/
lemma next_mem_cands
    (hAP : ∀ i j k l, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False)
    (hlag : ∀ i j, i < j → f i ≤ 2 * f j) (n : ℕ) : f n ∈ cands (pre f n) := by
  classical
  set P := pre f n with hP
  -- the least missing number is listed at some position m ≥ n
  obtain ⟨m, hm⟩ := f.surjective (lo P)
  have hmn : n ≤ m := by
    by_contra h
    exact lo_not_mem P ((mem_pre f).mpr ⟨m, by omega, hm⟩)
  have hmax : ¬ 2 * lo P < maxl P := by
    apply not_lt.mpr
    apply maxl_le
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (mem_pre f).mp hv
    have := hlag i m (by omega)
    rw [hm] at this
    exact this
  have hbound : f n < 2 * lo P + 1 := by
    rcases Nat.eq_or_lt_of_le hmn with h | h
    · subst h
      rw [hm]
      omega
    · have := hlag n m h
      rw [hm] at this
      omega
  have hnot : f n ∉ P := by
    intro h
    obtain ⟨i, hi, hfi⟩ := (mem_pre f).mp h
    have := f.injective hfi
    omega
  have hlegal : legal P (f n) = true := by
    unfold legal
    rw [List.all_eq_true]
    intro b hb
    apply decide_eq_true
    intro h1 h2 h3 h4
    obtain ⟨j, hj, rfl⟩ := (mem_pre f).mp hb
    obtain ⟨i, hi, hfi⟩ := (mem_pre f).mp h2
    rw [← hfi, idx_pre f hi, idx_pre f hj] at h3
    -- the 4th term 2 f(n) - f(j) is listed somewhere, necessarily before position n
    obtain ⟨l, hl⟩ := f.surjective (2 * f n - f j)
    rcases lt_trichotomy l n with hln | hln | hln
    · exact (mem_pre f).mpr ⟨l, hln, hl⟩
    · subst hln
      have : f j = f l := by omega
      have := f.injective this
      omega
    · exact (hAP i j n l h3 hj hln (by omega) (by omega)).elim
  unfold cands
  rw [if_neg hmax]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hbound, by simp [hnot, hlegal]⟩

/-- **Base case (K = 0).** -/
theorem base
    (hAP : ∀ i j k l, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False)
    (hlag : ∀ i j, i < j → f i ≤ 2 * f j) : False := by
  have h0 : f 0 = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := f.surjective 0
    have hm0 : m ≠ 0 := by
      intro h
      subst h
      exact hne hm
    have := hlag 0 m (Nat.pos_of_ne_zero hm0)
    rw [hm] at this
    omega
  have hstart : pre f 1 = [0] := by simp [pre, h0]
  have chain : ∀ m, m ≤ 11 → safe (11 - m) (pre f (m + 1)) = true := by
    intro m
    induction m with
    | zero => intro _; rw [hstart]; exact search_ok
    | succ m ih =>
        intro hm
        have h := ih (by omega)
        have h11 : 11 - m = (11 - (m + 1)) + 1 := by omega
        rw [h11, safe, List.all_eq_true] at h
        have := h (f (m + 1)) (next_mem_cands hAP hlag (m + 1))
        rwa [← pre_succ] at this
  have h := chain 11 le_rfl
  simp only [Nat.sub_self, safe, List.isEmpty_iff] at h
  have hmem := next_mem_cands hAP hlag 12
  rw [h] at hmem
  simp at hmem

end Soundness

/-! ## From position functions to listings, and scaling -/

/-- Any injective "position" function `p : ℕ → ℕ` determines a listing `g` of ℕ in the order of
positions. -/
lemma enum (p : ℕ → ℕ) (hp : Function.Injective p) :
    ∃ g : ℕ ≃ ℕ, ∀ i j, i < j ↔ p (g i) < p (g j) := by
  have : Infinite (Set.range p) := (Set.infinite_range_of_injective hp).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (Set.range p)
  refine ⟨e.toEquiv.trans (Equiv.ofInjective p hp).symm, fun i j => ?_⟩
  simp only [Equiv.trans_apply, Equiv.apply_ofInjective_symm]
  change i < j ↔ ((e i : Set.range p) : ℕ) < ((e j : Set.range p) : ℕ)
  rw [Subtype.coe_lt_coe, e.lt_iff_lt]

/-- Base case in position form. -/
lemma base_pos (p : ℕ → ℕ) (hp : Function.Injective p)
    (hAP : ∀ a b c d, a + c = 2 * b → b + d = 2 * c → p a < p b → p b < p c → p c < p d → False)
    (hlag : ∀ y t, p y < p t → y ≤ 2 * t) : False := by
  obtain ⟨g, hg⟩ := enum p hp
  exact base (f := g)
    (fun i j k l hij hjk hkl h₁ h₂ =>
      hAP _ _ _ _ h₁ h₂ ((hg i j).mp hij) ((hg j k).mp hjk) ((hg k l).mp hkl))
    (fun i j hij => hlag _ _ ((hg i j).mp hij))

/-- General `K`, by restricting to multiples of `K + 1`. -/
lemma core (K : ℕ) (p : ℕ → ℕ) (hp : Function.Injective p)
    (hAP : ∀ a b c d, a + c = 2 * b → b + d = 2 * c → p a < p b → p b < p c → p c < p d → False)
    (hlag : ∀ y t, p y < p t → y ≤ 2 * t + K) : False := by
  apply base_pos (fun v => p ((K + 1) * v))
  · intro a b h
    have := hp h
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos K) this
  · intro a b c d h₁ h₂ hab hbc hcd
    exact hAP _ _ _ _ (by rw [← mul_add, h₁]; ring) (by rw [← mul_add, h₂]; ring) hab hbc hcd
  · intro y t h
    have h' := hlag _ _ h
    by_contra hy
    push Not at hy
    have := Nat.mul_le_mul_left (K + 1) hy
    nlinarith

end LagC

open LagC

/-- **Theorem C (ℕ).** For every `K`, no bijection `f : ℕ ≃ ℕ` (a listing of ℕ) without monotone
4-term arithmetic progressions satisfies `f i ≤ 2 * f j + K` for all `i < j`. -/
theorem thmC_nat (K : ℕ) :
    ¬ ∃ f : ℕ ≃ ℕ,
      (∀ i j k l : ℕ, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False) ∧
      ∀ i j : ℕ, i < j → f i ≤ 2 * f j + K := by
  rintro ⟨f, hAP, hlag⟩
  apply core K f.symm f.symm.injective
  · intro a b c d h₁ h₂ hab hbc hcd
    exact hAP _ _ _ _ hab hbc hcd (by simpa using h₁) (by simpa using h₂)
  · intro y t h
    simpa using hlag _ _ h

/-- **Theorem C (ℤ).** For every `K`, no bijection `f : ℕ ≃ ℤ` without monotone 4-term arithmetic
progressions satisfies `|f i| ≤ 2 * |f j| + K` for all `i < j`. -/
theorem thmC_int (K : ℕ) :
    ¬ ∃ f : ℕ ≃ ℤ,
      (∀ i j k l : ℕ, i < j → j < k → k < l → f i + f k = 2 * f j → f j + f l = 2 * f k → False) ∧
      ∀ i j : ℕ, i < j → |f i| ≤ 2 * |f j| + K := by
  rintro ⟨f, hAP, hlag⟩
  apply core K (fun v : ℕ => f.symm (v : ℤ))
  · intro a b h
    have := f.symm.injective h
    exact_mod_cast this
  · intro a b c d h₁ h₂ hab hbc hcd
    refine hAP _ _ _ _ hab hbc hcd ?_ ?_
    · simp only [Equiv.apply_symm_apply]; exact_mod_cast h₁
    · simp only [Equiv.apply_symm_apply]; exact_mod_cast h₂
  · intro y t h
    have := hlag _ _ h
    simp only [Equiv.apply_symm_apply, Nat.abs_cast] at this
    exact_mod_cast this
