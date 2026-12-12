module

public import NormAttainment.Nuclear.Defs

/-!
# The Schur property from the slack between stages

Blueprint `blueprint/Nuclear.md`, §5.5 (Lemma `schur` of the draft). A normalized weakly null
sequence eventually has distance `> 1/3` from each finite stage; choosing late terms, their
approximations in later stages and functionals `h` from (slack), one builds compatible
functionals `fₖ` of norm `≤ 1` on the stages whose limit (extended by density) stays bounded
away from zero on a subsequence. General weakly convergent sequences reduce to this case
(weakly convergent sequences are bounded).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Schur property.** -/
theorem hasSchur_of_slack [CompleteSpace X] {E : ℕ → Submodule ℝ X} (hmono : Monotone E)
    (hfin : ∀ m, FiniteDimensional ℝ (E m)) (hdense : Dense (⋃ m, (E m : Set X))) {η : ℝ}
    (hη : η < 1) (hslack : ∀ m m', m ≤ m' → Slack (E m) (E m') η) : HasSchur ℝ X := by
  sorry

end NormAttainment.Nuclear
