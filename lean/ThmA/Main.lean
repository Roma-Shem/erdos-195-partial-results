/-
Theorem A (partial result towards Erdős #195), part 2: the construction.

There is a bijection `f : ℕ ≃ ℤ` such that every 4-term arithmetic progression appearing in
`f` in index order (i < j < k < l, increasing or decreasing) has at least two negative terms.

Method: the Kohlmeyer–Kruer finite-extension construction for Erdős #196, run on the
nonnegative integers, with the negative integers inserted as "virtual old elements" in blocks
of increasing magnitude. The saturation bound becomes `x ≤ 2y + U`.
An AP is *light* (at most one negative term) iff its two middle terms are `≥ 0`.
-/
import ThmA.Bits
import Mathlib.Tactic.Push
import Mathlib.Logic.Equiv.Basic

namespace ThmA

/-! ## Saturation with an additive shift -/

lemma finite_saturation (ρ : ℤ → ℕ) (U : ℕ) (F : Finset ℤ) (hF : ∀ x ∈ F, 0 ≤ x) :
    ∃ A : Finset ℤ, F ⊆ A ∧ (∀ x ∈ A, 0 ≤ x) ∧
      ∀ a b, 0 ≤ a → 0 ≤ b → ρ a < ρ b → a ≤ 2 * b + U → b ∈ A → a ∈ A := by
  classical
  let w : ℤ → ℤ := fun n => 2 ^ ρ n * (n + U)
  have hU : (0 : ℤ) ≤ U := by positivity
  have hn : ∀ n, 0 ≤ n → n ≤ w n := by
    intro n hn0
    have hp : (1 : ℤ) ≤ 2 ^ ρ n := one_le_pow₀ (by norm_num)
    dsimp [w]
    nlinarith
  have hm : ∀ a b, 0 ≤ a → 0 ≤ b → ρ a < ρ b → a ≤ 2 * b + U → w a ≤ w b := by
    intro a b ha hb hr hab
    have hp : (2 : ℤ) ^ (ρ a + 1) ≤ 2 ^ ρ b :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hr)
    rw [pow_succ] at hp
    have hpos : (0 : ℤ) < 2 ^ ρ a := by positivity
    have h1 : 2 ^ ρ a * (a + U) ≤ 2 ^ ρ a * 2 * (b + U) := by nlinarith
    have h2 : 2 ^ ρ a * 2 * (b + U) ≤ 2 ^ ρ b * (b + U) :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    dsimp [w]
    linarith
  let M : ℕ := F.sup (fun n => (w n).toNat)
  let A := (Finset.Icc (0 : ℤ) M).filter (fun n => w n ≤ M)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n hnF
    have h0 := hF n hnF
    have hw : (w n).toNat ≤ M := Finset.le_sup (f := fun n => (w n).toNat) hnF
    have hwn : w n ≤ (w n).toNat := Int.self_le_toNat _
    have hnw := hn n h0
    have hwM : w n ≤ (M : ℤ) := by
      have : ((w n).toNat : ℤ) ≤ (M : ℤ) := by exact_mod_cast hw
      linarith
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h0, by linarith⟩, hwM⟩
  · intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  · intro a b ha hb hr hab hbA
    have hwb : w b ≤ M := (Finset.mem_filter.mp hbA).2
    have hwa : w a ≤ M := (hm a b ha hb hr hab).trans hwb
    have hav := hn a ha
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ha, by linarith⟩, hwa⟩

/-! ## Branching nodes -/

def Branch (P : List ℤ) (k : ℕ) (w : ℤ) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, low a k = w ∧ low b k = w ∧ bit a k ≠ bit b k

lemma branches_bounded (P : List ℤ) : ∃ K, ∀ k w, Branch P k w → k < K := by
  classical
  let S := P.toFinset.sup (fun x => x.natAbs)
  refine ⟨2 * S + 1, ?_⟩
  intro k w ⟨a, ha, b, hb, hwa, hwb, hd⟩
  by_contra hk
  have hlow : LowEq k a b := low_eq_iff.mp (hwa.trans hwb.symm)
  have hdvd : (2 : ℤ) ^ k ∣ b - a := Int.modEq_iff_dvd.mp hlow
  have ha' : a.natAbs ≤ S := Finset.le_sup (f := fun x => x.natAbs) (List.mem_toFinset.mpr ha)
  have hb' : b.natAbs ≤ S := Finset.le_sup (f := fun x => x.natAbs) (List.mem_toFinset.mpr hb)
  have hsub : (b - a).natAbs ≤ b.natAbs + a.natAbs := Int.natAbs_sub_le b a
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hlt : (b - a).natAbs < ((2 : ℤ) ^ k).natAbs := by
    rw [Int.natAbs_pow]
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]
    omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  have hab : a = b := by linarith
  subst hab
  exact hd rfl

/-! ## Positions in a list -/

def Before (P : List ℤ) (a b : ℤ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ P.idxOf a < P.idxOf b

lemma Before.ne {P : List ℤ} {a b : ℤ} (h : Before P a b) : a ≠ b := by
  intro he
  subst b
  exact (lt_irrefl _) h.2.2

lemma Before.asymm {P : List ℤ} {a b : ℤ} (h : Before P a b)
    (h' : Before P b a) : False := lt_asymm h.2.2 h'.2.2

lemma before_append_old {P B : List ℤ} {a b : ℤ} (h : Before P a b) :
    Before (P ++ B) a b := by
  refine ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, ?_⟩
  simpa only [List.idxOf_append, if_pos h.1, if_pos h.2.1] using h.2.2

lemma before_append_old_iff {P B : List ℤ} {a b : ℤ} (ha : a ∈ P) (hb : b ∈ P) :
    Before (P ++ B) a b ↔ Before P a b := by
  constructor
  · intro h
    refine ⟨ha, hb, ?_⟩
    simpa only [List.idxOf_append, if_pos ha, if_pos hb] using h.2.2
  · exact before_append_old

lemma old_of_before_old {P B : List ℤ} {a b : ℤ}
    (h : Before (P ++ B) a b) (hb : b ∈ P) : a ∈ P := by
  by_contra ha
  have hi := h.2.2
  simp only [List.idxOf_append, if_neg ha, if_pos hb] at hi
  have hj := List.idxOf_lt_length_iff.mpr hb
  omega

lemma before_append_new_iff {P B : List ℤ} {a b : ℤ} (ha : a ∉ P) (hb : b ∉ P) :
    Before (P ++ B) a b ↔ Before B a b := by
  simp [Before, List.idxOf_append, ha, hb]

lemma before_old_new {P B : List ℤ} {a b : ℤ} (ha : a ∈ P)
    (hb : b ∈ B) (hb' : b ∉ P) : Before (P ++ B) a b := by
  refine ⟨List.mem_append_left _ ha, List.mem_append_right _ hb, ?_⟩
  rw [List.idxOf_append, List.idxOf_append, if_pos ha, if_neg hb']
  have hi := List.idxOf_lt_length_iff.mpr ha
  omega

/-! ## Admissible prefixes (light progressions only) -/

/-- Closure for light progressions: if `a, b, c` (with `b, c ≥ 0`) occur in this order,
the fourth term is already listed before `c`. -/
def Closed (P : List ℤ) : Prop :=
  ∀ a b c d, Before P a b → Before P b c →
    a + c = 2 * b → b + d = 2 * c → 0 ≤ b → 0 ≤ c → Before P d c

def Compatible (P : List ℤ) (e : Preference) : Prop :=
  ∀ a b c d k, Before P a b → a + c = 2 * b → b + d = 2 * c →
    c ∉ P → d ∉ P → 0 ≤ b → 0 ≤ c → 0 ≤ d → LowEq k a b → bit a k ≠ bit b k →
    e k (low a k) = bit b k

/-- Admissible prefix: closure, compatibility, and the schedule invariant
(all entries in `[-U, U]`, and every negative `≥ -U` already listed). -/
def Good (P : List ℤ) : Prop :=
  P.Nodup ∧ Closed P ∧ (∃ e, Compatible P e) ∧
    ∃ U : ℕ, (∀ x ∈ P, -(U : ℤ) ≤ x ∧ x ≤ U) ∧ (∀ x : ℤ, -(U : ℤ) ≤ x → x < 0 → x ∈ P)

noncomputable def adapt (P : List ℤ) (e : Preference) : Preference := by
  classical
  exact fun k w => if Branch P k w then e k w else
    decide (∃ a ∈ P, low a k = w ∧ bit a k = true)

lemma adapt_branch {P : List ℤ} {e : Preference} {k : ℕ} {w : ℤ}
    (h : Branch P k w) : adapt P e k w = e k w := by
  classical
  simp [adapt, h]

lemma adapt_old {P : List ℤ} {e : Preference} {k : ℕ} {a w : ℤ}
    (hn : ¬ Branch P k w) (ha : a ∈ P) (hw : low a k = w) :
    adapt P e k w = bit a k := by
  classical
  cases hv : bit a k with
  | false =>
      have he : ¬ ∃ b ∈ P, low b k = w ∧ bit b k = true := by
        rintro ⟨b, hb, hbw, hbv⟩
        apply hn
        exact ⟨a, ha, b, hb, hw, hbw, by simp [hv, hbv]⟩
      simp [adapt, hn, he]
  | true =>
      have he : ∃ b ∈ P, low b k = w ∧ bit b k = true := ⟨a, ha, hw, hv⟩
      simp [adapt, hn, he]

lemma adapt_compatible {P : List ℤ} {e : Preference} (h : Compatible P e) :
    Compatible P (adapt P e) := by
  intro a b c d k hab h₁ h₂ hc hd hb0 hc0 hd0 hl hbit
  have hbr : Branch P k (low a k) :=
    ⟨a, hab.1, b, hab.2.1, rfl, (low_eq_iff.mpr hl).symm, hbit⟩
  rw [adapt_branch hbr]
  exact h a b c d k hab h₁ h₂ hc hd hb0 hc0 hd0 hl hbit

def Saturated (P : List ℤ) (e : Preference) (A : Finset ℤ) (U : ℕ) : Prop :=
  ∀ k w a b, Branch P k w → low a k = w → low b k = w →
    bit a k = e k w → bit b k ≠ e k w → 0 ≤ a → 0 ≤ b → a ≤ 2 * b + U → b ∈ A → a ∈ A

lemma saturated_exists (P : List ℤ) (e : Preference) (U : ℕ) (F : Finset ℤ)
    (hF : ∀ x ∈ F, 0 ≤ x) :
    ∃ A : Finset ℤ, F ⊆ A ∧ (∀ x ∈ A, 0 ≤ x) ∧ Saturated P e A U := by
  obtain ⟨K, hK⟩ := branches_bounded P
  obtain ⟨A, hFA, hA0, hA⟩ := finite_saturation (rank e K) U F hF
  refine ⟨A, hFA, hA0, ?_⟩
  intro k w a b hbr ha hb hpa hpb ha0 hb0 hab hmem
  apply hA a b ha0 hb0 _ hab hmem
  apply rank_lt_of_split (hK k w hbr) (low_eq_iff.mp (ha.trans hb.symm))
  · intro he
    exact hpb (he.symm.trans hpa)
  · simpa only [ha] using hpa

lemma sorted_block (e : Preference) (P : List ℤ) (A : Finset ℤ) :
    ∃ B : List ℤ, B.Nodup ∧ (∀ x, x ∈ B ↔ x ∈ A ∧ x ∉ P) ∧
      ∀ a b, Before B a b → code e a < code e b := by
  classical
  let r : ℤ → ℤ → Prop := fun a b => code e a ≤ code e b
  let : IsTrans ℤ r := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  let : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => code_injective e (le_antisymm h₁ h₂)⟩
  let : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let B := (A \ P.toFinset).sort r
  refine ⟨B, Finset.sort_nodup _ _, ?_, ?_⟩
  · intro x
    simp [B]
  · intro a b hab
    have hi := List.idxOf_lt_length_iff.mpr hab.1
    have hj := List.idxOf_lt_length_iff.mpr hab.2.1
    have hp := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (A \ P.toFinset) r)
      (B.idxOf a) (B.idxOf b) hi hj hab.2.2
    have ha := List.getElem_idxOf hi
    have hb := List.getElem_idxOf hj
    change code e (B[B.idxOf a]) ≤ code e (B[B.idxOf b]) at hp
    rw [ha, hb] at hp
    exact lt_of_le_of_ne hp (fun h => hab.ne (code_injective e h))

lemma before_of_code {e : Preference} {B : List ℤ} {a b : ℤ}
    (ho : ∀ x y, Before B x y → code e x < code e y)
    (ha : a ∈ B) (hb : b ∈ B) (h : code e a < code e b) : Before B a b := by
  refine ⟨ha, hb, ?_⟩
  rcases lt_trichotomy (B.idxOf a) (B.idxOf b) with hi | hi | hi
  · exact hi
  · have hva := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
    have hvb := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
    have hab : a = b := by
      have hva' : B[B.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = a := by
        simpa only [hi] using hva
      exact hva'.symm.trans hvb
    exact False.elim ((ne_of_lt h) (congrArg (code e) hab))
  · exact False.elim (lt_asymm h (ho b a ⟨hb, ha, hi⟩))

/-! ## The extension step -/

lemma extend_closed {P B : List ℤ} {e : Preference} {A : Finset ℤ} {U : ℕ}
    (hP : Closed P) (he : Compatible P e)
    (hae : ∀ k w a, ¬ Branch P k w → a ∈ P → low a k = w → e k w = bit a k)
    (hs : Saturated P e A U)
    (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ∉ P)
    (hbd : ∀ x ∈ P, -(U : ℤ) ≤ x ∧ x ≤ U)
    (hneg : ∀ x : ℤ, -(U : ℤ) ≤ x → x < 0 → x ∈ P)
    (ho : ∀ a b, Before B a b → code e a < code e b) : Closed (P ++ B) := by
  intro a b c d hab hbc h₁ h₂ hb0 hc0
  by_cases hc : c ∈ P
  · have hb := old_of_before_old hbc hc
    have ha := old_of_before_old hab hb
    exact before_append_old (hP a b c d
      ((before_append_old_iff ha hb).mp hab) ((before_append_old_iff hb hc).mp hbc)
      h₁ h₂ hb0 hc0)
  have hcm : c ∈ B := (List.mem_append.mp hbc.2.1).resolve_left hc
  have hcA : c ∈ A := ((hB c).mp hcm).1
  by_cases hd : d ∈ P
  · exact before_old_new hd hcm hc
  -- the schedule: if the first term is old, the fourth term is nonnegative
  have hd0_of : a ∈ P → 0 ≤ d := by
    intro ha
    by_contra hneg'
    have haU := (hbd a ha).2
    exact hd (hneg d (by omega) (by omega))
  have finish (k : ℕ) (hl : LowEq k a b) (hbit : bit a k ≠ bit b k)
      (hbr : Branch P k (low a k)) (hp : bit b k = e k (low a k)) (hd0 : 0 ≤ d) :
      Before (P ++ B) d c := by
    obtain ⟨hwb, hwc, hwd, hcb, hdb⟩ := progression_bits h₁ h₂ hl
    have hdA : d ∈ A := hs k (low a k) d c hbr hwd hwc
      (hdb.trans hp) (by rw [hcb, ← hp]; exact hbit) hd0 hc0 (by omega) hcA
    have hdm : d ∈ B := (hB d).mpr ⟨hdA, hd⟩
    have hdc : code e d < code e c := by
      apply code_lt_of_split (low_eq_iff.mp (hwd.trans hwc.symm))
      · rw [hdb, hcb]
        exact hbit.symm
      · simpa only [hwd] using hdb.trans hp
    exact (before_append_new_iff hd hc).mpr (before_of_code ho hdm hcm hdc)
  obtain ⟨k, hl, hbit⟩ := first_difference hab.ne
  by_cases hb : b ∈ P
  · have ha := old_of_before_old hab hb
    have hd0 := hd0_of ha
    apply finish k hl hbit
    · exact ⟨a, ha, b, hb, rfl, (low_eq_iff.mpr hl).symm, hbit⟩
    · exact (he a b c d k ((before_append_old_iff ha hb).mp hab) h₁ h₂ hc hd
        hb0 hc0 hd0 hl hbit).symm
    · exact hd0
  have hbcT := ho b c ((before_append_new_iff hb hc).mp hbc)
  by_cases ha : a ∈ P
  · obtain ⟨hwb, hwc, _, hcb, _⟩ := progression_bits h₁ h₂ hl
    have hlbc : LowEq k b c := low_eq_iff.mp (hwb.trans hwc.symm)
    have hbitbc : bit b k ≠ bit c k := by rw [hcb]; exact hbit.symm
    have hp : bit b k = e k (low a k) := by
      simpa only [hwb] using (code_lt_iff_split hlbc hbitbc).mp hbcT
    apply finish k hl hbit _ hp (hd0_of ha)
    by_contra hbr
    have hpa := hae k (low a k) a hbr ha rfl
    exact hbit (hpa.symm.trans hp.symm)
  · exact False.elim (binary_no_three
      (ho a b ((before_append_new_iff ha hb).mp hab)) hbcT h₁)

lemma bool_other {x y z : Bool} (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

lemma bool_not_other {x y : Bool} (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> simp_all

noncomputable def nextPreference (P : List ℤ) (e : Preference) : Preference := by
  classical
  exact fun k w => if Branch P k w then e k w else !(e k w)

lemma extend_compatible {P B : List ℤ} {e : Preference} {A : Finset ℤ} {U : ℕ}
    (he : Compatible P e)
    (hae : ∀ k w a, ¬ Branch P k w → a ∈ P → low a k = w → e k w = bit a k)
    (hs : Saturated P e A U)
    (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ∉ P)
    (hA0 : ∀ x ∈ A, 0 ≤ x)
    (hbd : ∀ x ∈ P, -(U : ℤ) ≤ x ∧ x ≤ U)
    (ho : ∀ a b, Before B a b → code e a < code e b) :
    Compatible (P ++ B) (nextPreference P e) := by
  classical
  intro a b c d k hab h₁ h₂ hc hd hb0 hc0 hd0 hl hbit
  have hcP : c ∉ P := fun h => hc (List.mem_append_left _ h)
  have hdP : d ∉ P := fun h => hd (List.mem_append_left _ h)
  by_cases hbr : Branch P k (low a k)
  · simp only [nextPreference, if_pos hbr]
    by_cases hb : b ∈ P
    · have ha := old_of_before_old hab hb
      exact he a b c d k ((before_append_old_iff ha hb).mp hab) h₁ h₂ hcP hdP
        hb0 hc0 hd0 hl hbit
    · by_contra hp
      have hpa : bit a k = e k (low a k) := bool_other hbit (Ne.symm hp)
      obtain ⟨hwb, hwc, _, hcb, _⟩ := progression_bits h₁ h₂ hl
      have hbB : b ∈ B := (List.mem_append.mp hab.2.1).resolve_left hb
      have hbA : b ∈ A := ((hB b).mp hbB).1
      have ha0 : -(U : ℤ) ≤ a := by
        rcases List.mem_append.mp hab.1 with haP | haB
        · exact (hbd a haP).1
        · have := hA0 a ((hB a).mp haB).1
          omega
      have hcA : c ∈ A := hs k (low a k) c b hbr hwc hwb
        (hcb.trans hpa) (Ne.symm hp) hc0 hb0 (by omega) hbA
      exact hc (List.mem_append_right _ ((hB c).mpr ⟨hcA, hcP⟩))
  · simp only [nextPreference, if_neg hbr]
    have hb : b ∉ P := by
      intro hb
      have ha := old_of_before_old hab hb
      exact hbr ⟨a, ha, b, hb, rfl, (low_eq_iff.mpr hl).symm, hbit⟩
    by_cases ha : a ∈ P
    · have hp := hae k (low a k) a hbr ha rfl
      exact bool_not_other (by rw [hp]; exact hbit)
    · have hT := ho a b ((before_append_new_iff ha hb).mp hab)
      have hp := (code_lt_iff_split hl hbit).mp hT
      exact bool_not_other (by rw [← hp]; exact hbit)

/-! ## Appending negative numbers is harmless: they are never middle terms of light APs -/

lemma closed_append_neg {L N : List ℤ} (hL : Closed L) (hN : ∀ x ∈ N, x < 0) :
    Closed (L ++ N) := by
  intro a b c d hab hbc h₁ h₂ hb0 hc0
  have hcL : c ∈ L := by
    rcases List.mem_append.mp hbc.2.1 with h | h
    · exact h
    · have := hN c h
      omega
  have hbL := old_of_before_old hbc hcL
  have haL := old_of_before_old hab hbL
  exact before_append_old (hL a b c d ((before_append_old_iff haL hbL).mp hab)
    ((before_append_old_iff hbL hcL).mp hbc) h₁ h₂ hb0 hc0)

lemma compat_append_neg {L N : List ℤ} {e : Preference} (hL : Compatible L e)
    (hN : ∀ x ∈ N, x < 0) : Compatible (L ++ N) e := by
  intro a b c d k hab h₁ h₂ hc hd hb0 hc0 hd0 hl hbit
  have hbL : b ∈ L := by
    rcases List.mem_append.mp hab.2.1 with h | h
    · exact h
    · have := hN b h
      omega
  have haL := old_of_before_old hab hbL
  exact hL a b c d k ((before_append_old_iff haL hbL).mp hab) h₁ h₂
    (fun h => hc (List.mem_append_left _ h)) (fun h => hd (List.mem_append_left _ h))
    hb0 hc0 hd0 hl hbit

/-- Every admissible prefix extends to an admissible prefix containing any finite set of
nonnegative integers. -/
lemma finite_extension (P : List ℤ) (hP : Good P) (F : Finset ℤ) (hF : ∀ x ∈ F, 0 ≤ x) :
    ∃ Q : List ℤ, Good Q ∧ P <+: Q ∧ ∀ x ∈ F, x ∈ Q := by
  classical
  obtain ⟨hPN, hPC, ⟨e₀, he₀⟩, U, hbd, hneg⟩ := hP
  let e := adapt P e₀
  have he : Compatible P e := adapt_compatible he₀
  have hae : ∀ k w a, ¬ Branch P k w → a ∈ P → low a k = w → e k w = bit a k :=
    fun _ _ _ hn ha hw => adapt_old hn ha hw
  let seed : Finset ℤ := P.toFinset.filter (fun x => 0 ≤ x) ∪ F
  have hseed0 : ∀ x ∈ seed, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact hF x h
  obtain ⟨A, hseed, hA0, hs⟩ := saturated_exists P e U seed hseed0
  obtain ⟨B, hBN, hB, ho⟩ := sorted_block e P A
  have hLC : Closed (P ++ B) := extend_closed hPC he hae hs hB hbd hneg ho
  have hLE : Compatible (P ++ B) (nextPreference P e) :=
    extend_compatible he hae hs hB hA0 hbd ho
  let U' : ℕ := max U (A.sup (fun x => x.toNat))
  have hUU' : U ≤ U' := le_max_left _ _
  let N : List ℤ := (Finset.Icc (-(U' : ℤ)) (-(U : ℤ) - 1)).toList
  have hNmem : ∀ x, x ∈ N ↔ -(U' : ℤ) ≤ x ∧ x ≤ -(U : ℤ) - 1 := by
    intro x
    simp [N]
  have hNneg : ∀ x ∈ N, x < 0 := by
    intro x hx
    have := (hNmem x).mp hx
    omega
  have hBmem : ∀ x ∈ B, 0 ≤ x ∧ x ≤ U' := by
    intro x hx
    have hxA := ((hB x).mp hx).1
    refine ⟨hA0 x hxA, ?_⟩
    have h1 : x.toNat ≤ A.sup (fun x => x.toNat) := Finset.le_sup (f := fun x => x.toNat) hxA
    have h2 : A.sup (fun x => x.toNat) ≤ U' := le_max_right _ _
    have h3 : x ≤ (x.toNat : ℤ) := Int.self_le_toNat x
    have h4 : (x.toNat : ℤ) ≤ (U' : ℤ) := by exact_mod_cast h1.trans h2
    linarith
  refine ⟨P ++ B ++ N, ⟨?_, closed_append_neg hLC hNneg,
    ⟨nextPreference P e, compat_append_neg hLE hNneg⟩, U', ?_, ?_⟩, ?_, ?_⟩
  · -- no repetitions
    have hsep : ∀ a ∈ P, ∀ b ∈ B, a ≠ b := by
      intro a ha b hb hab
      subst b
      exact ((hB a).mp hb).2 ha
    have hL : (P ++ B).Nodup := List.nodup_append.mpr ⟨hPN, hBN, hsep⟩
    have hNN : N.Nodup := Finset.nodup_toList _
    have hsep' : ∀ a ∈ P ++ B, ∀ b ∈ N, a ≠ b := by
      intro a ha b hb hab
      subst b
      have hb' := (hNmem a).mp hb
      rcases List.mem_append.mp ha with haP | haB
      · have := (hbd a haP).1
        omega
      · have := (hBmem a haB).1
        omega
    exact List.nodup_append.mpr ⟨hL, hNN, hsep'⟩
  · -- bounds
    intro x hx
    rcases List.mem_append.mp hx with hx | hxN
    · rcases List.mem_append.mp hx with hxP | hxB
      · have := hbd x hxP
        constructor <;> omega
      · have := hBmem x hxB
        constructor <;> omega
    · have := (hNmem x).mp hxN
      constructor <;> omega
  · -- every negative `≥ -U'` is listed
    intro x hx1 hx2
    by_cases hxU : -(U : ℤ) ≤ x
    · exact List.mem_append_left _ (List.mem_append_left _ (hneg x hxU hx2))
    · exact List.mem_append_right _ ((hNmem x).mpr ⟨hx1, by omega⟩)
  · exact (List.prefix_append P B).trans (List.prefix_append (P ++ B) N)
  · intro x hx
    have hxA : x ∈ A := hseed (Finset.mem_union_right _ hx)
    by_cases hxP : x ∈ P
    · exact List.mem_append_left _ (List.mem_append_left _ hxP)
    · exact List.mem_append_left _ (List.mem_append_right _ ((hB x).mpr ⟨hxA, hxP⟩))

lemma good_nil : Good [] := by
  refine ⟨by simp, ?_, ⟨fun _ _ => false, ?_⟩, 0, ?_, ?_⟩
  · simp [Closed, Before]
  · simp [Compatible, Before]
  · simp
  · intro x hx1 hx2
    simp at hx1
    omega

/-! ## The infinite list -/

noncomputable def nextStage (P : {Q : List ℤ // Good Q}) (n : ℕ) :
    {Q : List ℤ // Good Q} :=
  ⟨Classical.choose (finite_extension P.val P.property {(n : ℤ)} (by simp)),
    (Classical.choose_spec (finite_extension P.val P.property {(n : ℤ)} (by simp))).1⟩

lemma nextStage_prefix (P : {Q : List ℤ // Good Q}) (n : ℕ) :
    P.val <+: (nextStage P n).val :=
  (Classical.choose_spec (finite_extension P.val P.property {(n : ℤ)} (by simp))).2.1

lemma nextStage_mem (P : {Q : List ℤ // Good Q}) (n : ℕ) :
    (n : ℤ) ∈ (nextStage P n).val :=
  (Classical.choose_spec (finite_extension P.val P.property {(n : ℤ)} (by simp))).2.2 n
    (by simp)

noncomputable def stage : ℕ → {Q : List ℤ // Good Q}
  | 0 => ⟨[], good_nil⟩
  | n + 1 => nextStage (stage n) n

lemma stage_prefix_succ (n : ℕ) : (stage n).val <+: (stage (n + 1)).val :=
  nextStage_prefix (stage n) n

lemma stage_mem_succ (n : ℕ) : (n : ℤ) ∈ (stage (n + 1)).val := nextStage_mem (stage n) n

lemma stage_prefix {m n : ℕ} (h : m ≤ n) : (stage m).val <+: (stage n).val := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      exact List.prefix_refl _
  | succ n ih =>
      by_cases hm : m ≤ n
      · exact (ih hm).trans (stage_prefix_succ n)
      · have hm' : m = n + 1 := by omega
        subst m
        exact List.prefix_refl _

lemma stage_contains {a n : ℕ} (h : a < n) : (a : ℤ) ∈ (stage n).val :=
  (stage_prefix (Nat.succ_le_of_lt h)).subset (stage_mem_succ a)

lemma stage_length (n : ℕ) : n ≤ (stage n).val.length := by
  classical
  have hs : (Finset.range n).image (fun a : ℕ => (a : ℤ)) ⊆ (stage n).val.toFinset := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (stage_contains (Finset.mem_range.mp ha))
  have hcard : ((Finset.range n).image (fun a : ℕ => (a : ℤ))).card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  calc
    n = ((Finset.range n).image (fun a : ℕ => (a : ℤ))).card := hcard.symm
    _ ≤ (stage n).val.toFinset.card := Finset.card_le_card hs
    _ ≤ (stage n).val.length := List.toFinset_card_le _

lemma stage_index_bound (n : ℕ) : n < (stage (n + 1)).val.length :=
  lt_of_lt_of_le (Nat.lt_succ_self n) (stage_length (n + 1))

noncomputable def permFun (n : ℕ) : ℤ := (stage (n + 1)).val[n]'(stage_index_bound n)

lemma permFun_agrees (t i : ℕ) (hi : i < (stage t).val.length) :
    permFun i = (stage t).val[i] := by
  by_cases ht : i + 1 ≤ t
  · exact (stage_prefix ht).getElem (stage_index_bound i)
  · have ht' : t ≤ i + 1 := by omega
    exact ((stage_prefix ht').getElem hi).symm

lemma permFun_injective : Function.Injective permFun := by
  intro i j h
  let t := i + j + 1
  have hlen := stage_length t
  have hi : i < (stage t).val.length :=
    lt_of_lt_of_le (show i < t by dsimp [t]; omega) hlen
  have hj : j < (stage t).val.length :=
    lt_of_lt_of_le (show j < t by dsimp [t]; omega) hlen
  have hv : (stage t).val[i] = (stage t).val[j] :=
    (permFun_agrees t i hi).symm.trans (h.trans (permFun_agrees t j hj))
  have hidx := congrArg (fun x => (stage t).val.idxOf x) hv
  simpa only [(stage t).property.1.idxOf_getElem] using hidx

lemma mem_stage_surj {x : ℤ} {t : ℕ} (hx : x ∈ (stage t).val) : ∃ i, permFun i = x := by
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, (permFun_agrees t i hi).trans hv⟩

lemma permFun_surjective : Function.Surjective permFun := by
  intro x
  by_cases hx : 0 ≤ x
  · have hmem := stage_mem_succ x.toNat
    rw [Int.toNat_of_nonneg hx] at hmem
    exact mem_stage_surj hmem
  · -- a negative number: listed once the nonnegatives reach |x|
    let m := (-x).toNat
    have hm : (m : ℤ) = -x := Int.toNat_of_nonneg (by omega)
    have hmem := stage_mem_succ m
    obtain ⟨_, _, _, U, hbd, hneg⟩ := (stage (m + 1)).property
    have hmU := (hbd (m : ℤ) hmem).2
    exact mem_stage_surj (hneg x (by omega) (by omega))

lemma before_get {P : List ℤ} (hP : P.Nodup) {i j : ℕ}
    (hi : i < P.length) (hj : j < P.length) (hij : i < j) : Before P P[i] P[j] := by
  refine ⟨List.getElem_mem hi, List.getElem_mem hj, ?_⟩
  simpa only [hP.idxOf_getElem] using hij

/-- No light progression (both middle terms `≥ 0`) occurs in index order. -/
lemma permFun_no_light (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : permFun i + permFun k = 2 * permFun j)
    (h₂ : permFun j + permFun l = 2 * permFun k)
    (hb0 : 0 ≤ permFun j) (hc0 : 0 ≤ permFun k) : False := by
  let t := l + 1
  have hlen := stage_length t
  have hi : i < (stage t).val.length :=
    lt_of_lt_of_le (show i < t by dsimp [t]; omega) hlen
  have hj : j < (stage t).val.length :=
    lt_of_lt_of_le (show j < t by dsimp [t]; omega) hlen
  have hk : k < (stage t).val.length :=
    lt_of_lt_of_le (show k < t by dsimp [t]; omega) hlen
  have hl : l < (stage t).val.length :=
    lt_of_lt_of_le (show l < t by dsimp [t]; omega) hlen
  have hP := (stage t).property
  have hab : Before (stage t).val (permFun i) (permFun j) := by
    rw [permFun_agrees t i hi, permFun_agrees t j hj]
    exact before_get hP.1 hi hj hij
  have hbc : Before (stage t).val (permFun j) (permFun k) := by
    rw [permFun_agrees t j hj, permFun_agrees t k hk]
    exact before_get hP.1 hj hk hjk
  have hcd : Before (stage t).val (permFun k) (permFun l) := by
    rw [permFun_agrees t k hk, permFun_agrees t l hl]
    exact before_get hP.1 hk hl hkl
  exact hcd.asymm (hP.2.1 _ _ _ _ hab hbc h₁ h₂ hb0 hc0)

/-- If a middle term of a 4-AP is negative, at least two terms are negative. -/
lemma two_negative {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (h : b < 0 ∨ c < 0) :
    2 ≤ ([a, b, c, d].filter (fun x => decide (x < 0))).length := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases hc : c < 0 <;>
    by_cases hd : d < 0 <;> simp [List.filter, ha, hb, hc, hd] <;> omega

end ThmA

open ThmA in
/-- **Theorem A.** There is a bijection `f : ℕ → ℤ` (a listing of all integers, each in a
finite position) such that every 4-term arithmetic progression occurring in index order
`i < j < k < l` — increasing or decreasing — has at least two negative terms. -/
theorem thmA :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      2 ≤ ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length := by
  refine ⟨Equiv.ofBijective permFun ⟨permFun_injective, permFun_surjective⟩, ?_⟩
  intro i j k l hij hjk hkl h₁ h₂
  apply two_negative h₁ h₂
  by_contra hcon
  push Not at hcon
  exact permFun_no_light i j k l hij hjk hkl h₁ h₂ hcon.1 hcon.2
