import ThmA.Main

/-! Audit of Theorem A: print the exact statement and the axioms it depends on. -/

#check @thmA
#print axioms thmA

/-- Restatement with the AP written as `a, a+r, a+2r, a+3r` (r ≠ 0, any sign), to make
explicit that both increasing and decreasing progressions are covered. -/
theorem thmA' :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l → ∀ a r : ℤ, r ≠ 0 →
      f i = a → f j = a + r → f k = a + 2 * r → f l = a + 3 * r →
      2 ≤ ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length := by
  obtain ⟨f, hf⟩ := thmA
  refine ⟨f, fun i j k l hij hjk hkl a r _ hi hj hk hl => ?_⟩
  exact hf i j k l hij hjk hkl (by rw [hi, hj, hk]; ring) (by rw [hj, hk, hl]; ring)

#print axioms thmA'
