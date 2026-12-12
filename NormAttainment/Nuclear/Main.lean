module

public import NormAttainment.Defs

/-!
# Theorems 2 and 3: a Banach space with the scalar-plus-nuclear property (interface)

The statements of `Challenge.lean`, word for word, proved in `NormAttainment/Nuclear/` from the
draft *A proposed construction of a Banach space with the scalar-plus-nuclear property*
(unpublished, 12 December 2026). See `PLAN.md`, Part N.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

universe u

/-- **Theorem 2** (scalar plus nuclear). Over `𝕜 = ℝ` or `𝕜 = ℂ` there is a separable,
infinite-dimensional Banach space `X` with the Schur property and a constant `C` such that every
bounded operator `T` on `X` is `T = c I + S` with `S` nuclear and `|c| + ν(S) ≤ C ‖T‖`, the
decomposition `𝓛(X) = 𝕜 I ⊕ 𝓝(X)` being unique; on `X` the compact, the approximable (norm
limits of finite-rank) and the nuclear operators coincide, and `X` fails the approximation
property. The bound is stated with an explicit nuclear representation of `T - c I` whose cost
is at most `C ‖T‖ - |c|`; this is equivalent to `|c| + ν(S) ≤ C ‖T‖` up to the value of `C`. -/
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
          FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] X)) ∧ ∀ x ∈ K, ‖F x - x‖ < ε) := by
  sorry

/-- **Theorem 3** (the real case). Over `ℝ` the space can moreover be taken to contain `ℓ₁`
isometrically: there is a separable, infinite-dimensional real Banach space with all the
properties of Theorem 2 and a linear isometry `ℓ₁ → X`. -/
theorem exists_scalar_plus_nuclear_real :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧
      ¬ FiniteDimensional ℝ X ∧
      (∀ (u : ℕ → X) (x : X),
        (∀ f : StrongDual ℝ X, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x))) →
          Filter.Tendsto u Filter.atTop (nhds x)) ∧
      (∃ C : ℝ, ∀ T : X →L[ℝ] X, ∃ (c : ℝ) (f : ℕ → StrongDual ℝ X) (y : ℕ → X),
        Summable (fun j => ‖f j‖ * ‖y j‖) ∧
        (∀ x, HasSum (fun j => f j x • y j) (T x - c • x)) ∧
        ‖c‖ + ∑' j, ‖f j‖ * ‖y j‖ ≤ C * ‖T‖) ∧
      (∀ T : X →L[ℝ] X, ∃! p : ℝ × (X →L[ℝ] X),
        (∃ (f : ℕ → StrongDual ℝ X) (y : ℕ → X), Summable (fun j => ‖f j‖ * ‖y j‖) ∧
          ∀ x, HasSum (fun j => f j x • y j) (p.2 x)) ∧
        T = p.1 • ContinuousLinearMap.id ℝ X + p.2) ∧
      (∀ T : X →L[ℝ] X,
        (IsCompactOperator T ↔
          T ∈ closure {F : X →L[ℝ] X |
            FiniteDimensional ℝ (LinearMap.range (F : X →ₗ[ℝ] X))}) ∧
        (IsCompactOperator T ↔ ∃ (f : ℕ → StrongDual ℝ X) (y : ℕ → X),
          Summable (fun j => ‖f j‖ * ‖y j‖) ∧ ∀ x, HasSum (fun j => f j x • y j) (T x))) ∧
      ¬ (∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ F : X →L[ℝ] X,
          FiniteDimensional ℝ (LinearMap.range (F : X →ₗ[ℝ] X)) ∧ ∀ x ∈ K, ‖F x - x‖ < ε) ∧
      Nonempty (lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) := by
  sorry

end NormAttainment
