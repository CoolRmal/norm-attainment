module

public import NormAttainment.Defs
public import NormAttainment.Nuclear.Real
public import NormAttainment.Nuclear.Complexify
public import NormAttainment.Nuclear.Renorm

/-!
# Theorem 2: a Banach space with the scalar-plus-nuclear property (interface)

The statement of `ChallengeNuclear.lean`, word for word, proved in `NormAttainment/Nuclear/` from the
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
  obtain ⟨X, _, _, hX, ⟨j⟩⟩ := Nuclear.exists_good_real
  have := hX.separable
  obtain ⟨Z, _, _, ι, hc⟩ := Nuclear.exists_isComplexification 𝕜 X
  obtain ⟨J, hJ⟩ := hc.exists_l1 j
  obtain ⟨Z', _, _, ⟨e⟩, ⟨j'⟩⟩ := Nuclear.exists_renorm_l1 J (c := 1 / 2) (by norm_num)
    (fun a => by linarith [(hJ a).1])
  have hZ' := (hc.isGood hX).of_equiv e
  obtain ⟨h1, h2, h3, h4, h5⟩ := hZ'.challenge
  exact ⟨Z', _, _, hZ'.complete, hZ'.separable, hZ'.infinite, h1, h2, h3, h4, h5, ⟨j'⟩⟩

end NormAttainment
