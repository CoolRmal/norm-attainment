module

public import NormAttainment.Nuclear.Defs

/-!
# Complexification (any `RCLike 𝕜`)

Blueprint `blueprint/Nuclear.md`, §9. For a separable real normed space `X` choose a norming
sequence `γₖ ∈ B_{X*}` and put `Φ(x, y) = (γₖ x + I γₖ y)ₖ ∈ ℓ∞(ℕ; 𝕜)`; the image of `Φ` is a
`𝕜`-subspace `Z : Type u` with `‖Φ(x, y)‖ = sup_θ ‖x cos θ + y sin θ‖` (the draft's norm) when
`I ≠ 0`, and `Z ≅ X` when `I = 0`. The structure `IsComplexification` records what the transfer
arguments use. The isometric copy of `ℓ₁(ℝ)` becomes a `𝕜`-linear copy of `ℓ₁(𝕜)` with
constants `1/2` and `1` (`exists_l1`); `Renorm.lean` makes it isometric.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

universe u

/-- `Z` is a complexification of the real space `X` over `𝕜` through `ι`: `ι` is real-linear and
isometric, every `z` is `ι x + I ι y`, the norm of `ι x + I ι y` lies between `‖x‖` (and `‖y‖`
when `I ≠ 0`) and `‖x‖ + ‖y‖`, and real functionals extend with the same norm by
`x + I y ↦ f x + I f y`. -/
structure IsComplexification (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (ι : X → Z) :
    Prop where
  map_add : ∀ x y, ι (x + y) = ι x + ι y
  map_smul : ∀ (r : ℝ) (x : X), ι (r • x) = (r : 𝕜) • ι x
  norm_map : ∀ x, ‖ι x‖ = ‖x‖
  surj : ∀ z : Z, ∃ x y : X, z = ι x + (RCLike.I : 𝕜) • ι y
  norm_le : ∀ x y : X, ‖ι x + (RCLike.I : 𝕜) • ι y‖ ≤ ‖x‖ + ‖y‖
  le_norm : ∀ x y : X, ‖x‖ ≤ ‖ι x + (RCLike.I : 𝕜) • ι y‖ ∧
    ((RCLike.I : 𝕜) ≠ 0 → ‖y‖ ≤ ‖ι x + (RCLike.I : 𝕜) • ι y‖)
  extend : ∀ f : StrongDual ℝ X, ∃ g : StrongDual 𝕜 Z, ‖g‖ ≤ ‖f‖ ∧
    ∀ x y : X, g (ι x + (RCLike.I : 𝕜) • ι y) = (f x : 𝕜) + RCLike.I * (f y : 𝕜)

/-- Existence of the complexification, in `Type u` for `𝕜 : Type u`, via `ℓ∞(ℕ; 𝕜)`. -/
theorem exists_isComplexification (𝕜 : Type u) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (ι : X → Z),
      IsComplexification 𝕜 X Z ι := by
  sorry

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : X → Z}

/-- **Transfer.** Completeness, separability, infinite dimension, the Schur property, the
uniform scalar-plus-nuclear bound (constant `2C`; `T` restricts to `ι ∘ T₁ + I ι ∘ T₂` with
`‖Tᵢ‖ ≤ ‖T‖`, and real rank-one terms complexify with the same cost) and the bad projections
(constant `2K`) pass from `X` to its complexification. -/
theorem IsComplexification.isGood (hX : IsGood ℝ X) (hc : IsComplexification 𝕜 X Z ι) :
    IsGood 𝕜 Z := by
  sorry

/-- The real isometric copy of `ℓ₁` gives `J : ℓ₁(𝕜) → Z`, `J a = ι (j (re a)) + I ι (j (im a))`,
with `‖a‖/2 ≤ ‖J a‖ ≤ ‖a‖`. -/
theorem IsComplexification.exists_l1 (hc : IsComplexification 𝕜 X Z ι)
    (j : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) :
    ∃ J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z, ∀ a, ‖a‖ / 2 ≤ ‖J a‖ ∧ ‖J a‖ ≤ ‖a‖ := by
  sorry

end NormAttainment.Nuclear
