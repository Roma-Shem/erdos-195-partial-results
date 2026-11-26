
theorem erdos196_official_form : Erdos196Statement := by
  intro h
  obtain ⟨f, hf⟩ := Construction196.counterexample
  exact hf (h f)

end Bounty

#print axioms Bounty.erdos196_official_form
