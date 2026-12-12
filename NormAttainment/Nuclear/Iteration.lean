module

public import NormAttainment.Nuclear.Round
public import NormAttainment.Nuclear.Simultaneous

/-!
# The iteration and the limit pair

Blueprint `blueprint/Nuclear.md`, §5.3. Starting from two one-dimensional spaces with the pairing
`b(s, t) = s t`, apply `RoundProperty` in rounds `m = 0, 1, 2, …` (recursion on bundled finite
stages), take the direct limit of the isometric embeddings and complete (`X, Y : Type`), and
transport every round property to the limit: norming (from the norming summands and density),
the requests, `g` on the stages, the free summands, and the slack (compose the `η`-extensions
between two stages, then Hahn–Banach).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-- **The limit pair** from the rounds. -/
theorem exists_construction_of_roundProperty {G M L η : ℝ} (hG : Real.sqrt 3 ≤ G) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (h : RoundProperty G M L η) :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace X ∧
      TopologicalSpace.SeparableSpace X ∧
      ∃ (b : X →L[ℝ] Y →L[ℝ] ℝ) (E : ℕ → Submodule ℝ X) (F : ℕ → Submodule ℝ Y)
        (J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X), IsConstruction b E F J G M L η := by
  sorry

/-- **Section 5 of the draft.** The pair `X, Y` with all the properties used in Sections 6–7. -/
theorem exists_construction :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace X ∧
      TopologicalSpace.SeparableSpace X ∧
      ∃ (b : X →L[ℝ] Y →L[ℝ] ℝ) (E : ℕ → Submodule ℝ X) (F : ℕ → Submodule ℝ Y)
        (J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X) (G M L η : ℝ),
        1 ≤ G ∧ 0 ≤ M ∧ 1 ≤ L ∧ η < 1 ∧ IsConstruction b E F J G M L η := by
  obtain ⟨G, α, η, hG, hα, hα1, hη, hη1, hsim⟩ := exists_simProperty
  obtain ⟨X, Y, i1, i2, i3, i4, hc, hs, b, E, F, J, hC⟩ :=
    exists_construction_of_roundProperty hG hη hη1.le
      (roundProperty_of_simProperty hG hα hα1 hη hη1 hsim)
  refine ⟨X, Y, i1, i2, i3, i4, hc, hs, b, E, F, J, G, 4 * α⁻¹ ^ 2, 2 * α⁻¹, η, ?_, by positivity,
    ?_, hη1, hC⟩
  · have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · have : 1 ≤ α⁻¹ := one_le_inv₀ hα |>.2 hα1
    linarith

end NormAttainment.Nuclear
