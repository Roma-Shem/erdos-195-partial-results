/-
Theorem A′ (symmetric form of Theorem A).

There is a listing `f : ℕ ≃ ℤ` of the integers in which every monotone 4-term arithmetic
progression has EXACTLY two negative terms. Up to reversal, such a progression is
`(-(2s+t), -s, t, 2t+s)` with `s ≥ 1`, `t ≥ 0`. So Erdős #195 reduces to this single shape.

Method: `refl x = -1 - x` swaps the nonnegative and the negative integers, maps APs to APs and
keeps list order. Alternate the Theorem A extension step on the list (a block of nonnegatives)
and on its mirror image (a block of negatives). Appending numbers of one sign never breaks
the closure/compatibility invariants of the other side (`closed_append_neg`,
`compat_append_neg`). The schedule invariant of Theorem A is weakened to `PosReady`: every
negative of magnitude at most a listed nonnegative is listed.
-/
import ThmA.Main

namespace ThmA
namespace Sym

/-! ## The mirror map -/

def refl (x : ℤ) : ℤ := -1 - x

lemma refl_refl (x : ℤ) : refl (refl x) = x := by simp [refl]

lemma refl_injective : Function.Injective refl := by
  intro x y h
  simp only [refl] at h
  omega

def mirror (P : List ℤ) : List ℤ := P.map refl

lemma mirror_append (P B : List ℤ) : mirror (P ++ B) = mirror P ++ mirror B :=
  List.map_append

lemma mirror_mirror (P : List ℤ) : mirror (mirror P) = P := by
  simp [mirror, List.map_map, Function.comp_def, refl_refl]

lemma mem_mirror {P : List ℤ} {x : ℤ} : x ∈ mirror P ↔ refl x ∈ P := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    simpa [refl_refl] using hy
  · intro h
    exact List.mem_map.mpr ⟨refl x, h, refl_refl x⟩

lemma refl_mem_mirror {P : List ℤ} {x : ℤ} : refl x ∈ mirror P ↔ x ∈ P := by
  rw [mem_mirror, refl_refl]

lemma nodup_mirror {P : List ℤ} : (mirror P).Nodup ↔ P.Nodup :=
  List.nodup_map_iff refl_injective

lemma idxOf_mirror (P : List ℤ) (x : ℤ) : (mirror P).idxOf (refl x) = P.idxOf x := by
  induction P with
  | nil => simp [mirror]
  | cons y P ih =>
      by_cases h : y = x
      · subst h
        simp [mirror]
      · have h' : refl y ≠ refl x := fun h' => h (refl_injective h')
        have ih' : (List.map refl P).idxOf (refl x) = P.idxOf x := ih
        simp [mirror, h, h', ih']

lemma before_mirror {P : List ℤ} {a b : ℤ} :
    Before (mirror P) (refl a) (refl b) ↔ Before P a b := by
  simp only [Before, refl_mem_mirror, idxOf_mirror]

lemma mirror_nonneg_neg {B : List ℤ} (hB : ∀ x ∈ B, 0 ≤ x) : ∀ x ∈ mirror B, x < 0 := by
  intro x hx
  have := hB _ (mem_mirror.mp hx)
  simp only [refl] at this
  omega

/-! ## The weakened schedule -/

/-- Every negative number of magnitude at most some listed nonnegative number is listed. -/
def PosReady (P : List ℤ) : Prop :=
  ∀ x ∈ P, 0 ≤ x → ∀ y : ℤ, -x ≤ y → y < 0 → y ∈ P

/-- `extend_closed` with the schedule `PosReady` in place of the single bound `U`. -/
lemma extend_closed' {P B : List ℤ} {e : Preference} {A : Finset ℤ} {U : ℕ}
    (hP : Closed P) (he : Compatible P e)
    (hae : ∀ k w a, ¬ Branch P k w → a ∈ P → low a k = w → e k w = bit a k)
    (hs : Saturated P e A U)
    (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ x ∉ P)
    (hready : PosReady P)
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
    have ha0 : 0 ≤ a := by omega
    exact hd (hready a ha ha0 d (by omega) (by omega))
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

/-! ## One extension step (a block of nonnegative numbers) -/

lemma natAbs_le_sup {P : List ℤ} {x : ℤ} (hx : x ∈ P) :
    x.natAbs ≤ P.toFinset.sup Int.natAbs :=
  Finset.le_sup (f := Int.natAbs) (List.mem_toFinset.mpr hx)

lemma pos_step (P : List ℤ) (hN : P.Nodup) (hC : Closed P) (e₀ : Preference)
    (hE : Compatible P e₀) (hR : PosReady P) (F : Finset ℤ) (hF : ∀ x ∈ F, 0 ≤ x) :
    ∃ B : List ℤ, (∀ x ∈ B, 0 ≤ x) ∧ (P ++ B).Nodup ∧ Closed (P ++ B) ∧
      (∃ e, Compatible (P ++ B) e) ∧ ∀ x ∈ F, x ∈ P ++ B := by
  classical
  let U : ℕ := P.toFinset.sup Int.natAbs
  have hbd : ∀ x ∈ P, -(U : ℤ) ≤ x ∧ x ≤ U := by
    intro x hx
    have h := natAbs_le_sup hx
    have h' : (x.natAbs : ℤ) ≤ (U : ℤ) := by exact_mod_cast h
    constructor <;> cases Int.natAbs_eq x <;> omega
  let e := adapt P e₀
  have he : Compatible P e := adapt_compatible hE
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
  have hLC : Closed (P ++ B) := extend_closed' hC he hae hs hB hR ho
  have hLE : Compatible (P ++ B) (nextPreference P e) :=
    extend_compatible he hae hs hB hA0 hbd ho
  refine ⟨B, fun x hx => hA0 x ((hB x).mp hx).1, ?_, hLC, ⟨_, hLE⟩, ?_⟩
  · have hsep : ∀ a ∈ P, ∀ b ∈ B, a ≠ b := by
      intro a ha b hb hab
      subst b
      exact ((hB a).mp hb).2 ha
    exact List.nodup_append.mpr ⟨hN, hBN, hsep⟩
  · intro x hx
    have hxA : x ∈ A := hseed (Finset.mem_union_right _ hx)
    by_cases hxP : x ∈ P
    · exact List.mem_append_left _ hxP
    · exact List.mem_append_right _ ((hB x).mpr ⟨hxA, hxP⟩)

/-! ## The symmetric invariant and one round (+ step, then − step) -/

def SymGood (P : List ℤ) : Prop :=
  P.Nodup ∧ Closed P ∧ Closed (mirror P) ∧ (∃ e, Compatible P e) ∧
    (∃ e, Compatible (mirror P) e) ∧ PosReady P

lemma symGood_nil : SymGood [] := by
  refine ⟨by simp, ?_, ?_, ⟨fun _ _ => false, ?_⟩, ⟨fun _ _ => false, ?_⟩, ?_⟩
  · simp [Closed, Before]
  · simp [Closed, Before, mirror]
  · simp [Compatible, Before]
  · simp [Compatible, Before, mirror]
  · simp [PosReady]

lemma round_exists (P : List ℤ) (hP : SymGood P) (n : ℕ) :
    ∃ Q : List ℤ, SymGood Q ∧ P <+: Q ∧ (n : ℤ) ∈ Q ∧ refl n ∈ Q := by
  classical
  obtain ⟨hN, hC, hCm, ⟨e₁, hE₁⟩, ⟨e₂, hE₂⟩, hR⟩ := hP
  -- + step: nonnegatives, seeded with `n` and `[0, M]`, `M` bounding `P`
  let M : ℕ := P.toFinset.sup Int.natAbs
  let F₁ : Finset ℤ := insert (n : ℤ) (Finset.Icc 0 (M : ℤ))
  have hF₁ : ∀ x ∈ F₁, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact Int.natCast_nonneg n
    · exact (Finset.mem_Icc.mp h).1
  obtain ⟨B, hB0, hN₁, hC₁, ⟨e₃, hE₃⟩, hF₁mem⟩ := pos_step P hN hC e₁ hE₁ hR F₁ hF₁
  let Q₁ := P ++ B
  have hBm := mirror_nonneg_neg hB0
  have hCm₁ : Closed (mirror Q₁) := by
    show Closed (mirror (P ++ B))
    rw [mirror_append]
    exact closed_append_neg hCm hBm
  have hEm₁ : Compatible (mirror Q₁) e₂ := by
    show Compatible (mirror (P ++ B)) e₂
    rw [mirror_append]
    exact compat_append_neg hE₂ hBm
  have hRm₁ : PosReady (mirror Q₁) := by
    intro x hx hx0 y hy1 hy2
    have hq : refl x ∈ Q₁ := mem_mirror.mp hx
    have hqneg : refl x < 0 := by simp only [refl]; omega
    have hqP : refl x ∈ P := by
      rcases List.mem_append.mp hq with h | h
      · exact h
      · have := hB0 _ h
        omega
    have hM := natAbs_le_sup hqP
    have hM' : ((refl x).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    apply mem_mirror.mpr
    apply hF₁mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_Icc.mpr
    simp only [refl] at hqneg hM' ⊢
    constructor <;> cases Int.natAbs_eq (-1 - x) <;> omega
  -- − step: the same on the mirror image, seeded with `n` and `[0, M₁]`
  let M₁ : ℕ := Q₁.toFinset.sup Int.natAbs
  let F₂ : Finset ℤ := insert (n : ℤ) (Finset.Icc 0 (M₁ : ℤ))
  have hF₂ : ∀ x ∈ F₂, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; exact Int.natCast_nonneg n
    · exact (Finset.mem_Icc.mp h).1
  obtain ⟨B', hB'0, hN₂, hC₂, ⟨e₄, hE₄⟩, hF₂mem⟩ :=
    pos_step (mirror Q₁) (nodup_mirror.mpr hN₁) hCm₁ e₂ hEm₁ hRm₁ F₂ hF₂
  let Q := Q₁ ++ mirror B'
  have hB'm := mirror_nonneg_neg hB'0
  have hmQ : mirror Q = mirror Q₁ ++ B' := by
    show mirror (Q₁ ++ mirror B') = _
    rw [mirror_append, mirror_mirror]
  have hmemQ : ∀ x ∈ F₂, refl x ∈ Q := by
    intro x hx
    have : x ∈ mirror Q := by rw [hmQ]; exact hF₂mem x hx
    exact mem_mirror.mp this
  refine ⟨Q, ⟨?_, ?_, ?_, ⟨e₃, ?_⟩, ⟨e₄, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [← nodup_mirror, hmQ]; exact hN₂
  · exact closed_append_neg hC₁ hB'm
  · rw [hmQ]; exact hC₂
  · exact compat_append_neg hE₃ hB'm
  · rw [hmQ]; exact hE₄
  · -- PosReady Q
    intro x hx hx0 y hy1 hy2
    have hxQ₁ : x ∈ Q₁ := by
      rcases List.mem_append.mp hx with h | h
      · exact h
      · have := hB'm x h
        omega
    have hM := natAbs_le_sup hxQ₁
    have hM' : (x.natAbs : ℤ) ≤ (M₁ : ℤ) := by exact_mod_cast hM
    have hry : refl y ∈ F₂ := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_Icc.mpr
      simp only [refl]
      constructor <;> cases Int.natAbs_eq x <;> omega
    have := hmemQ _ hry
    rwa [refl_refl] at this
  · exact (List.prefix_append P B).trans (List.prefix_append Q₁ (mirror B'))
  · exact List.mem_append_left _ (hF₁mem _ (Finset.mem_insert_self _ _))
  · exact hmemQ _ (Finset.mem_insert_self _ _)

/-! ## The infinite list, started from any admissible prefix `P₀` -/

noncomputable def nextStage (P : {Q : List ℤ // SymGood Q}) (n : ℕ) :
    {Q : List ℤ // SymGood Q} :=
  ⟨Classical.choose (round_exists P.val P.property n),
    (Classical.choose_spec (round_exists P.val P.property n)).1⟩

lemma nextStage_spec (P : {Q : List ℤ // SymGood Q}) (n : ℕ) :
    P.val <+: (nextStage P n).val ∧ (n : ℤ) ∈ (nextStage P n).val ∧
      refl n ∈ (nextStage P n).val :=
  (Classical.choose_spec (round_exists P.val P.property n)).2

section Stages

variable (P₀ : {Q : List ℤ // SymGood Q})

noncomputable def stage : ℕ → {Q : List ℤ // SymGood Q}
  | 0 => P₀
  | n + 1 => nextStage (stage n) n

lemma stage_prefix_succ (n : ℕ) : (stage P₀ n).val <+: (stage P₀ (n + 1)).val :=
  (nextStage_spec (stage P₀ n) n).1

lemma stage_mem_succ (n : ℕ) : (n : ℤ) ∈ (stage P₀ (n + 1)).val :=
  (nextStage_spec (stage P₀ n) n).2.1

lemma stage_refl_mem_succ (n : ℕ) : refl n ∈ (stage P₀ (n + 1)).val :=
  (nextStage_spec (stage P₀ n) n).2.2

lemma stage_prefix {m n : ℕ} (h : m ≤ n) : (stage P₀ m).val <+: (stage P₀ n).val := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      exact List.prefix_refl _
  | succ n ih =>
      by_cases hm : m ≤ n
      · exact (ih hm).trans (stage_prefix_succ P₀ n)
      · have hm' : m = n + 1 := by omega
        subst m
        exact List.prefix_refl _

lemma stage_contains {a n : ℕ} (h : a < n) : (a : ℤ) ∈ (stage P₀ n).val :=
  (stage_prefix P₀ (Nat.succ_le_of_lt h)).subset (stage_mem_succ P₀ a)

lemma stage_length (n : ℕ) : n ≤ (stage P₀ n).val.length := by
  classical
  have hs : (Finset.range n).image (fun a : ℕ => (a : ℤ)) ⊆ (stage P₀ n).val.toFinset := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (stage_contains P₀ (Finset.mem_range.mp ha))
  have hcard : ((Finset.range n).image (fun a : ℕ => (a : ℤ))).card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  calc
    n = ((Finset.range n).image (fun a : ℕ => (a : ℤ))).card := hcard.symm
    _ ≤ (stage P₀ n).val.toFinset.card := Finset.card_le_card hs
    _ ≤ (stage P₀ n).val.length := List.toFinset_card_le _

lemma stage_index_bound (n : ℕ) : n < (stage P₀ (n + 1)).val.length :=
  lt_of_lt_of_le (Nat.lt_succ_self n) (stage_length P₀ (n + 1))

noncomputable def permFun (n : ℕ) : ℤ :=
  (stage P₀ (n + 1)).val[n]'(stage_index_bound P₀ n)

lemma permFun_agrees (t i : ℕ) (hi : i < (stage P₀ t).val.length) :
    permFun P₀ i = (stage P₀ t).val[i] := by
  by_cases ht : i + 1 ≤ t
  · exact (stage_prefix P₀ ht).getElem (stage_index_bound P₀ i)
  · have ht' : t ≤ i + 1 := by omega
    exact ((stage_prefix P₀ ht').getElem hi).symm

lemma permFun_injective : Function.Injective (permFun P₀) := by
  intro i j h
  let t := i + j + 1
  have hlen := stage_length P₀ t
  have hi : i < (stage P₀ t).val.length :=
    lt_of_lt_of_le (show i < t by dsimp [t]; omega) hlen
  have hj : j < (stage P₀ t).val.length :=
    lt_of_lt_of_le (show j < t by dsimp [t]; omega) hlen
  have hv : (stage P₀ t).val[i] = (stage P₀ t).val[j] :=
    (permFun_agrees P₀ t i hi).symm.trans (h.trans (permFun_agrees P₀ t j hj))
  have hidx := congrArg (fun x => (stage P₀ t).val.idxOf x) hv
  simpa only [(stage P₀ t).property.1.idxOf_getElem] using hidx

lemma mem_stage_surj {x : ℤ} {t : ℕ} (hx : x ∈ (stage P₀ t).val) :
    ∃ i, permFun P₀ i = x := by
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, (permFun_agrees P₀ t i hi).trans hv⟩

lemma permFun_surjective : Function.Surjective (permFun P₀) := by
  intro x
  by_cases hx : 0 ≤ x
  · have hmem := stage_mem_succ P₀ x.toNat
    rw [Int.toNat_of_nonneg hx] at hmem
    exact mem_stage_surj P₀ hmem
  · let m := (-1 - x).toNat
    have hm : (m : ℤ) = -1 - x := Int.toNat_of_nonneg (by omega)
    have hmem := stage_refl_mem_succ P₀ m
    have hrx : refl (m : ℤ) = x := by rw [hm]; simp only [refl]; omega
    rw [hrx] at hmem
    exact mem_stage_surj P₀ hmem

/-- Two indices in order, read off at a stage long enough to contain them. -/
lemma before_at_stage {i j : ℕ} (hij : i < j) (t : ℕ) (hj : j < (stage P₀ t).val.length) :
    Before (stage P₀ t).val (permFun P₀ i) (permFun P₀ j) := by
  have hi : i < (stage P₀ t).val.length := lt_trans hij hj
  rw [permFun_agrees P₀ t i hi, permFun_agrees P₀ t j hj]
  exact before_get (stage P₀ t).property.1 hi hj hij

lemma permFun_no_light (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : permFun P₀ i + permFun P₀ k = 2 * permFun P₀ j)
    (h₂ : permFun P₀ j + permFun P₀ l = 2 * permFun P₀ k)
    (hb0 : 0 ≤ permFun P₀ j) (hc0 : 0 ≤ permFun P₀ k) : False := by
  let t := l + 1
  have hl : l < (stage P₀ t).val.length :=
    lt_of_lt_of_le (show l < t by dsimp [t]; omega) (stage_length P₀ t)
  have hk : k < (stage P₀ t).val.length := lt_trans hkl hl
  have hj : j < (stage P₀ t).val.length := lt_trans hjk hk
  have hab := before_at_stage P₀ hij t hj
  have hbc := before_at_stage P₀ hjk t hk
  have hcd := before_at_stage P₀ hkl t hl
  exact hcd.asymm ((stage P₀ t).property.2.1 _ _ _ _ hab hbc h₁ h₂ hb0 hc0)

lemma permFun_no_dark (i j k l : ℕ) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : permFun P₀ i + permFun P₀ k = 2 * permFun P₀ j)
    (h₂ : permFun P₀ j + permFun P₀ l = 2 * permFun P₀ k)
    (hb0 : permFun P₀ j < 0) (hc0 : permFun P₀ k < 0) : False := by
  let t := l + 1
  have hl : l < (stage P₀ t).val.length :=
    lt_of_lt_of_le (show l < t by dsimp [t]; omega) (stage_length P₀ t)
  have hk : k < (stage P₀ t).val.length := lt_trans hkl hl
  have hj : j < (stage P₀ t).val.length := lt_trans hjk hk
  have hab := before_mirror.mpr (before_at_stage P₀ hij t hj)
  have hbc := before_mirror.mpr (before_at_stage P₀ hjk t hk)
  have hcd := before_at_stage P₀ hkl t hl
  have hcl := (stage P₀ t).property.2.2.1 _ _ _ (refl (permFun P₀ l)) hab hbc
    (by simp only [refl]; omega) (by simp only [refl]; omega)
    (by simp only [refl]; omega) (by simp only [refl]; omega)
  exact hcd.asymm (before_mirror.mp hcl)

/-- The starting prefix stays in place: its entries are the first entries of the list. -/
lemma permFun_start (i : ℕ) (hi : i < P₀.val.length) : permFun P₀ i = P₀.val[i] :=
  permFun_agrees P₀ 0 i hi

lemma index_of_mem_start {m : ℕ} (hm : permFun P₀ m ∈ P₀.val) : m < P₀.val.length := by
  obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hm
  have h := permFun_injective P₀ ((permFun_start P₀ i hi).trans hv)
  omega

end Stages

/-- If neither both middle terms are `≥ 0` nor both are `< 0`, exactly two terms are
negative. -/
lemma exactly_two_negative {a b c d : ℤ} (h₁ : a + c = 2 * b) (h₂ : b + d = 2 * c)
    (h : (b < 0 ∨ c < 0) ∧ (0 ≤ b ∨ 0 ≤ c)) :
    ([a, b, c, d].filter (fun x => decide (x < 0))).length = 2 := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> by_cases hc : c < 0 <;>
    by_cases hd : d < 0 <;> simp [List.filter, ha, hb, hc, hd] <;> omega

end Sym
end ThmA

open ThmA.Sym in
/-- **Theorem A′.** There is a listing `f : ℕ ≃ ℤ` of the integers such that every 4-term
arithmetic progression occurring in index order `i < j < k < l` (increasing or decreasing)
has exactly two negative terms. -/
theorem thmA_sym :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2 := by
  let P₀ : {Q : List ℤ // SymGood Q} := ⟨[], symGood_nil⟩
  refine ⟨Equiv.ofBijective (permFun P₀) ⟨permFun_injective P₀, permFun_surjective P₀⟩, ?_⟩
  intro i j k l hij hjk hkl h₁ h₂
  apply exactly_two_negative h₁ h₂
  constructor
  · by_contra hcon
    push Not at hcon
    exact permFun_no_light P₀ i j k l hij hjk hkl h₁ h₂ hcon.1 hcon.2
  · by_contra hcon
    push Not at hcon
    exact permFun_no_dark P₀ i j k l hij hjk hkl h₁ h₂ hcon.1 hcon.2
