module

public import NormAttainment.Construction.Space
public import NormAttainment.Defs

/-!
# The tensor `z` (Section 2.6 of the draft)

`z_t = M^{-1} ∑_{j ∈ J_t} e_j ⊗ e_j^*` (`M = 4^t`), realised as the functional
`T ↦ M^{-1} ∑_{j ∈ J_t} e_j^*(T e_j)` on `𝓛(X)` (`zTensor`). By (low:walsh),
`(8M)^{-1} ∑_i u_{ti} ⊗ v_{ti} = M^{1/8} (z_t - z_{t+1})`, so `‖z_t - z_{t+1}‖ ≤ M^{-1/8}` since
`u_{ti}` and `v_{ti}` lie in the unit balls. Hence `z = lim_t z_t` exists in the closed span of
the elementary tensors, `z(I) = 1`, and `z` vanishes on compact operators because the coordinate
functionals tend weak-star to zero, uniformly on norm-compact sets. Reflexivity is not needed.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- The tensor `z_t = M^{-1} ∑_{j ∈ J_t} e_j ⊗ e_j^*`, `M = 4^t`. -/
def zTensor (t : ℕ) : StrongDual 𝕜 (Space 𝕜 S →L[𝕜] Space 𝕜 S) :=
  ((4 ^ t : ℕ) : 𝕜)⁻¹ • ∑ j ∈ (LevelInterval.single t).coords S.t₀,
    ev (ι 𝕜 S (Finsupp.single j 1)) (coordFun 𝕜 S j)

/-- **The tensor `z`**: some `z` in the closed span of the elementary tensors has `z(I) = 1` and
vanishes on compact operators. -/
theorem hasScalarTrace_space : HasScalarTrace 𝕜 (Space 𝕜 S) := by
  sorry

end NormAttainment.Construction
