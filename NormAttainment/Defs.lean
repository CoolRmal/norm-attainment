module

public import Mathlib

/-!
# Definitions shared by the development

* `IsReflexive 𝕜 E`: the canonical embedding of `E` into its double dual is onto.
* `WeakTendsto 𝕜 u x`: the sequence `u` converges weakly to `x`.
* `WeakStarTendsto u f`: the sequence of functionals `u` converges weak-star to `f`.
* `ev x f`: the functional `T ↦ f (T x)` on `𝓛(X)`, the elementary tensor `x ⊗ f`.
* `projTensor 𝕜 X`: the closed linear span of the `ev x f` in `𝓛(X)*`. For reflexive `X`
  this is an isometric copy of the projective tensor product `X ⊗̂_π X*`, whose dual is
  `𝓛(X)`; the development never needs the abstract tensor product.
* `HasScalarTrace 𝕜 X`: some `z ∈ projTensor 𝕜 X` has `z I = 1` and vanishes on compact
  operators (the tensor `z` of the draft).
* `IsScalarPlusCompact 𝕜 X`: every operator is a scalar multiple of the identity plus a compact
  operator.
* `IsUKK ν conv`: the uniform Kadec–Klee property of `ν` for the sequential convergence
  `conv`, in the sequential formulation of the draft (Section 3).
* `HasEquivUKKNorm 𝕜 E conv`: `E` has an equivalent norm with `IsUKK`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable (𝕜 : Type*) [RCLike 𝕜]

/-- A normed space is *reflexive* when its canonical embedding into the double dual is onto. -/
def IsReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)

/-- Weak convergence of a sequence: `f (u n) → f x` for every continuous linear functional. -/
def WeakTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : ℕ → E) (x : E) :
    Prop :=
  ∀ f : StrongDual 𝕜 E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))

variable {𝕜}

/-- Weak-star convergence of a sequence of functionals. -/
def WeakStarTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : ℕ → StrongDual 𝕜 E) (f : StrongDual 𝕜 E) : Prop :=
  ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (f x))

/-- The functional `T ↦ f (T x)` on `𝓛(X)`: the elementary tensor `x ⊗ f` of `X ⊗̂_π X*`
acting on `𝓛(X) = (X ⊗̂_π X*)*`. -/
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (f : StrongDual 𝕜 X) :
    StrongDual 𝕜 (X →L[𝕜] X) :=
  f.comp (ContinuousLinearMap.apply 𝕜 X x)

variable (𝕜)

/-- The closed linear span in `𝓛(X)*` of the functionals `ev x f`. -/
def projTensor (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
  (Submodule.span 𝕜 (Set.range fun p : X × StrongDual 𝕜 X => ev p.1 p.2)).topologicalClosure

/-- Some `z` in the closed span of the elementary tensors satisfies `z I = 1` and `z K = 0` for
every compact operator `K`. -/
def HasScalarTrace (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ z ∈ projTensor 𝕜 X, z (ContinuousLinearMap.id 𝕜 X) = 1 ∧
    ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0

/-- Every bounded operator is a scalar multiple of the identity plus a compact operator. -/
def IsScalarPlusCompact (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (K : X →L[𝕜] X),
    IsCompactOperator K ∧ T = c • ContinuousLinearMap.id 𝕜 X + K

variable {𝕜}

/-- The uniform Kadec–Klee property of `ν` for the sequential convergence `conv`: for each
`s > 0` there is `ρ > 0` such that whenever `u n → u₀` for `conv`, `ν (u n) ≤ 1` and
`s ≤ ν (u n - u₀)` for all `n`, then `ν u₀ ≤ 1 - ρ`. -/
def IsUKK {E : Type*} [AddCommGroup E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ

variable (𝕜)

/-- `E` admits an equivalent norm (given as a seminorm `ν` with `‖x‖ ≤ ν x ≤ C ‖x‖`) which is
uniformly Kadec–Klee for the sequential convergence `conv`. -/
def HasEquivUKKNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop :=
  ∃ ν : Seminorm 𝕜 E, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧ IsUKK ν conv

end NormAttainment
