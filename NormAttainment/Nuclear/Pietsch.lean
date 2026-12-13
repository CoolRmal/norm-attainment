module

public import NormAttainment.Nuclear.Nuc.PietschForm
public import NormAttainment.Nuclear.Nuc.GramSchmidt

/-!
# Pietsch factorization through `ℓ²`

Blueprint `blueprint/Nuclear.md`, §7.1. If `π₂(S) ≤ L` on a separable Banach space then
`S = B A` with `A : X → ℓ²`, `‖A‖ ≤ 1`, `‖B‖ ≤ L`. Concretely: a positive semidefinite form `a`
with `a(x, x) ≤ ‖x‖²` and `‖S x‖² ≤ L² a(x, x)` (finite convex combinations of `f ⊗ f` on initial
segments of a dense sequence, then a pointwise limit), and Gram–Schmidt for `a` on the dense
sequence gives `A x = (a(x, uₖ))ₖ`, `B eₖ = S uₖ`.

## Proof of `exists_factor`

If `L = 0`, testing `π₂(S) ≤ 0` on the one-column operator `e₀ ↦ x` gives `S x = 0`, and the zero
form works. If `L > 0`, `exists_form_of_pi2` (`Nuc/PietschForm.lean`: separation on finite lists,
then a cluster point of the admissible forms in the compact box `|a(x, y)| ≤ ‖x‖ ‖y‖`) gives an
admissible form `a` with `‖S x‖² ≤ L² a(x, x)`; as a bilinear map it is fed to
`exists_factor_of_form` (`Nuc/GramSchmidt.lean`: Gram–Schmidt for `a` on a dense sequence `u`,
giving `A x = (a(x, vₖ))ₖ` with `‖A‖ ≤ 1` by Bessel and `B c = ∑ cₖ S vₖ` with `‖B‖ ≤ L`; the
remainders of the `uₖ` are `a`-null and hence killed by `S`, so `B A = S` on `u` and by density
everywhere).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Pietsch factorization.** -/
theorem exists_factor [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (S : X →L[ℝ] X)
    {L : ℝ} (hL : 0 ≤ L) (h : HasPi2Bound S L) :
    ∃ (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ L ∧ S = B.comp A := by
  have hform : ∃ β : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ x y, β x y = β y x) ∧ (∀ x, 0 ≤ β x x) ∧
      (∀ x, β x x ≤ ‖x‖ ^ 2) ∧ ∀ x, ‖S x‖ ^ 2 ≤ L ^ 2 * β x x := by
    rcases hL.eq_or_lt with hL0 | hL0
    · refine ⟨0, fun _ _ => rfl, fun _ => le_rfl, fun x => ?_, fun x => ?_⟩
      · simp only [LinearMap.zero_apply]
        positivity
      · have h1 := h 1 (ofCols fun _ : Fin 1 => x)
        rw [Fin.sum_univ_one, ofCols_uvec, ← hL0, zero_pow two_ne_zero, zero_mul] at h1
        simpa only [LinearMap.zero_apply, mul_zero] using h1
    · obtain ⟨a, ha, hSa⟩ := exists_form_of_pi2 S hL0 h
      exact ⟨LinearMap.mk₂ ℝ a ha.add_left ha.smul_left ha.add_right ha.smul_right, ha.symm,
        ha.nonneg, ha.le_norm, hSa⟩
  obtain ⟨β, hsymm, hpos, hle, hS⟩ := hform
  exact exists_factor_of_form S hL hsymm hpos hle hS

end NormAttainment.Nuclear
