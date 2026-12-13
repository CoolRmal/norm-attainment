module

public import Mathlib

/-!
# A Banach space with the scalar-plus-nuclear property: the statement

This file imports only Mathlib. It is the independent specification of the second statement of
the repository (Theorem 2); its Comparator configuration is `comparator-nuclear.json`. The theorem
has a deliberate proof hole. Its formalization is **in progress**: the proof is being developed in
`NormAttainment/Nuclear/` and is collected in `SolutionNuclear`, which does not import this file.

The theorem below states the main theorem and two of the three supplementary checks (the isometric copy of
`ℓ₁` and the failure of the approximation property) of the second research draft
*A proposed construction of a Banach space with the scalar-plus-nuclear property* (unpublished,
12 December 2026), which proposes an affirmative answer to Problem 2 of G. Pisier, *Finite rank
projections on Banach spaces and a conjecture of Grothendieck* (Proceedings of the ICM, Warsaw
1983, §5): is there an infinite-dimensional Banach space on which every bounded operator is a
scalar multiple of the identity plus a nuclear operator? An operator `S` is *nuclear* if
`S x = ∑ j, f j x • y j` for functionals `f j` and vectors `y j` with `∑ j, ‖f j‖ * ‖y j‖ < ∞`
(a *nuclear representation* of cost `∑ j, ‖f j‖ * ‖y j‖`); the nuclear norm `ν(S)` is the
infimum of the costs. These notions are spelled out inside the statements, which use no
definitions beyond Mathlib. A space has the *Schur property* if weakly convergent sequences
converge in norm, and the *approximation property* if the identity is a uniform limit of
finite-rank operators on every compact set.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

/-- **Theorem 2** (scalar plus nuclear). Over `𝕜 = ℝ` or `𝕜 = ℂ` there is a separable,
infinite-dimensional Banach space `X` with the Schur property and a constant `C` such that every
bounded operator `T` on `X` is `T = c I + S` with `S` nuclear and `|c| + ν(S) ≤ C ‖T‖`, the
decomposition `𝓛(X) = 𝕜 I ⊕ 𝓝(X)` being unique; on `X` the compact, the approximable (norm
limits of finite-rank) and the nuclear operators coincide, `X` fails the approximation property,
and `X` contains `ℓ₁` isometrically. The bound is stated with an explicit nuclear representation
of `T - c I` whose cost is at most `C ‖T‖ - |c|`; this is equivalent to `|c| + ν(S) ≤ C ‖T‖` up
to the value of `C`. (The draft checks the isometric copy of `ℓ₁` for the real space; over `ℂ` its
complexification is isomorphic to complex `ℓ₁`, and an equivalent renorming that keeps the other
properties, with a larger `C`, makes it isometric.) -/
theorem exists_scalar_plus_nuclear (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      (∀ (u : ℕ → X) (x : X),
        (∀ f : StrongDual 𝕜 X, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) →
          Filter.Tendsto u Filter.atTop (nhds x)) ∧
      (∃ C : ℝ, ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X),
        Summable (fun j => ‖f j‖ * ‖y j‖) ∧
        (∀ x, HasSum (fun j => f j x • y j) (T x - c • x)) ∧
        ‖c‖ + ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖T‖) ∧
      (∀ T : X →L[𝕜] X, ∃! p : 𝕜 × (X →L[𝕜] X),
        (∃ (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X), Summable (fun j => ‖f j‖ * ‖y j‖) ∧
          ∀ x, HasSum (fun j => f j x • y j) (p.2 x)) ∧
        T = p.1 • ContinuousLinearMap.id 𝕜 X + p.2) ∧
      (∀ T : X →L[𝕜] X,
        (IsCompactOperator T ↔
          T ∈ closure {F : X →L[𝕜] X |
            FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X))}) ∧
        (IsCompactOperator T ↔ ∃ (f : ℕ → StrongDual 𝕜 X) (y : ℕ → X),
          Summable (fun j => ‖f j‖ * ‖y j‖) ∧ ∀ x, HasSum (fun j => f j x • y j) (T x))) ∧
      ¬ (∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ F : X →L[𝕜] X,
          FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X)) ∧ ∀ x ∈ K, ‖F x - x‖ < ε) ∧
      Nonempty (lp (fun _ : ℕ => 𝕜) 1 →ₗᵢ[𝕜] X) := by
  sorry

end NormAttainment
