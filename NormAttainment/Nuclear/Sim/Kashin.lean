module

public import NormAttainment.Nuclear.Sim.Kashin.OpNorm
public import NormAttainment.Nuclear.Sim.Kashin.Range
public import NormAttainment.Nuclear.Sim.Kashin.Kernel

/-!
# A Kashin splitting relative to a subspace (the core of Lemma `split`, blueprint §4.4)

`exists_kashin` (leaf): for `N ≥ N₀(k)` and a subspace `W ⊆ ℝ^N` of dimension `≤ k`, the
orthogonal complement of `W` splits orthogonally into `L ⊕ L'` with
`dist_{L₁}(u, W) ≥ c ‖u‖_{L₂}` on both, for an absolute `c > 0`.

## Choice of route
The draft splits `W^⊥` into two Haar-random orthogonal halves; Mathlib has no Haar measure on
`O(N)`, and deterministic Kashin splittings with absolute constants are not known. We use a
Gaussian `N × m` matrix `Γ` (`m = ⌊N/4⌋`; product of `gaussianReal`, `Sim/Kashin/Gaussian.lean`)
and put `L' = W^⊥ ∩ ker Γᵀ` and `L = (W + L')^⊥`, which is the projection of `ran Γ` to
`W^⊥`. Only three probabilistic estimates are needed, each a union bound over volumetric nets
(`Sim/Kashin/Net.lean`), with no measurability of the bad events (outer measures):
* `exists_opNormLe`: `‖Γ‖ ≤ R √N` with probability `≥ 3/4` (Gaussian tail);
* `range_bad_le`: `dist_{L₁}(Γ y, W) ≥ c₁` for unit `y` (`Γ y` is standard Gaussian; small
  `ℓ₁` balls have Gaussian measure `≤ (C s)^N`);
* `kernel_bad_le`: no unit `u ∈ ker Γᵀ` is `L₁`-close to `W` (such `u` are near the
  low-entropy set `W + (sparse vectors)`; `Γᵀ u₀` has small-ball probability `(Cθ)ᵐ`).
Alternatives considered: Haar measure on `O(N)` or on the sphere via Gram–Schmidt or the polar
decomposition of a Gaussian matrix (needs equivariance and uniqueness of the law); random sign
matrices (only bounded-rate small-ball estimates); explicit constructions (none known with
absolute constants).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim

/-- **Kashin splitting relative to `W`** (normalized norms `l1Norm`, `l2Norm`).

*Proof.* Take `R` from `exists_opNormLe`, `c₁` from `range_bad_le R`, `c₂` from
`kernel_bad_le R (1/8)`, `N₀ ≥ 8` above the three thresholds, `m = ⌊N/4⌋` (so
`N/8 ≤ m ≤ N/4`) and `c = min(c₁/R, c₂)`. The three bad events have total probability `≤ 3/4`,
so some `Γ` avoids them. Put `L' = {u ⊥ W : Γᵀ u = 0}` and `L = (W + L')^⊥` (orthogonality for
`∑_ω f(ω) g(ω)`); then `W ⊕ L ⊕ L' = ℝ^Ω`. For `u ∈ L'` with `‖u‖_{L₂} = 1` (scaling) the kernel
event gives `‖u - w‖_{L₁} ≥ c₂`. Every `u ∈ L` is `Γ y - w_y` with `w_y ∈ W` (inside `W^⊥`,
`L'^⊥ ∩ W^⊥` is the projection of `ran Γ`), so for unit `y`:
`‖u - w‖_{L₁} = ‖Γ y - (w_y + w)‖_{L₁} ≥ c₁ ≥ (c₁/R) ‖Γ y‖_{L₂} ≥ (c₁/R) ‖u‖_{L₂}`. -/
theorem exists_kashin : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ N₀ : ℕ, ∀ (Ω : Type) [Fintype Ω],
    N₀ ≤ Fintype.card Ω → ∀ W : Submodule ℝ (Ω → ℝ), Module.finrank ℝ W ≤ k →
      ∃ L L' : Submodule ℝ (Ω → ℝ), Orth W L ∧ Orth W L' ∧ Orth L L' ∧ W ⊔ L ⊔ L' = ⊤ ∧
        (∀ u ∈ L, ∀ w ∈ W, c * l2Norm u ≤ l1Norm (u - w)) ∧
        (∀ u ∈ L', ∀ w ∈ W, c * l2Norm u ≤ l1Norm (u - w)) := by
  sorry

end NormAttainment.Nuclear.Sim
