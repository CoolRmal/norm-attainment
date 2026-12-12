module

public import Mathlib

/-!
# A Banach space on which every operator attains its norm: the statement

This file imports only Mathlib. It states Theorem 1 of the research draft
*An infinite-dimensional Banach space on which every bounded operator attains its norm*
(unpublished, 12 December 2026). The theorem below has a deliberate proof hole; the proof is in
`Solution`, which does not import this file.

The draft proposes an affirmative answer to Problem 12.1 of M. I. Ostrovskii in
*Some open problems on functional analysis and function theory* (Extracta Math. 20 (2005)),
which asks whether some infinite-dimensional Banach space has the property that every bounded
linear operator on it attains its norm.

Theorem 1 asserts that, over `ℝ` and over `ℂ`, there is a separable infinite-dimensional
reflexive Banach space `X` such that

* `𝓛(X) = 𝕜 I ⊕ 𝓚(X)`: every bounded operator `T` on `X` is, in exactly one way, a scalar
  multiple of the identity plus a compact operator;
* the Banach space `𝓛(X)` of all bounded operators on `X`, with the operator norm, is reflexive;
* every bounded operator `T` on `X` attains its norm: `‖T x‖ = ‖T‖` for some unit vector `x`.

Reflexivity of a normed space `E` is the surjectivity of the canonical isometric embedding
`NormedSpace.inclusionInDoubleDual 𝕜 E : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` of `E` into
its double dual (Mathlib's `StrongDual 𝕜 E` is the space of continuous linear functionals on
`E` with the dual norm).

Theorems 2 and 3 state the main theorem and the supplementary checks of the second research draft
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

/-- **Theorem 1.** Over `𝕜 = ℝ` or `𝕜 = ℂ` there is a separable, infinite-dimensional, reflexive
Banach space `X` on which every bounded operator is, in exactly one way, a scalar multiple of the
identity plus a compact operator (`𝓛(X) = 𝕜 I ⊕ 𝓚(X)`), whose operator space `𝓛(X)` is reflexive,
and on which every bounded operator attains its norm. -/
theorem exists_reflexive_space_every_operator_attains_norm (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧
      ¬ FiniteDimensional 𝕜 X ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      (∀ T : X →L[𝕜] X, ∃! p : 𝕜 × (X →L[𝕜] X),
        IsCompactOperator p.2 ∧ T = p.1 • ContinuousLinearMap.id 𝕜 X + p.2) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X →L[𝕜] X)) ∧
      ∀ T : X →L[𝕜] X, ∃ x : X, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  sorry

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
