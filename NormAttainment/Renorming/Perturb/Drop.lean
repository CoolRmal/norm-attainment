module

public import NormAttainment.Renorming.Perturb.Param

/-!
# The drop (renorm:drop)

Blueprint `blueprint/Perturb.md`, §4 (subsection "Two partitions and the choice of scales" of the
draft). `Drop N r κ`: along a convergent sequence of parameters with heads in the unit balls that
stays at `D`-distance `≥ r / 4` from its limit, `H` drops by `κ` in the limit. `exists_drop`
(leaf) produces `κ > 0` from the uniform Kadec–Klee properties of `N` and `N*`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- (renorm:drop) with drop `κ` at separation `r / 4` (blueprint §4). -/
def Drop (N : EquivNorm 𝕜 X) (r κ : ℝ) : Prop :=
  ∀ (p : ℕ → Param 𝕜 X) (q : Param 𝕜 X), (∀ i, N (p i).x ≤ 1) → (∀ i, N.dual (p i).f ≤ 1) →
    Param.Conv p q → (∀ i, r / 4 ≤ Param.D N (p i) q) →
    ∀ ε > 0, ∀ᶠ i in atTop, Param.H N (p i) ≤ Param.H N q - κ + ε

theorem Drop.mono {N : EquivNorm 𝕜 X} {r κ κ' : ℝ} (h : Drop N r κ) (hκ : κ' ≤ κ) :
    Drop N r κ' := fun p q hx hf hpq hD ε hε =>
  (h p q hx hf hpq hD ε hε).mono fun _ hi => by linarith

/-- **The drop** (blueprint §4, leaf): `κ(r) = min (1 / 100) (r / 480 · min (ρ_N (r / 24))
(ρ_{N*} (r / 24)))` works. -/
theorem exists_drop (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜))
    (hN₂ : IsUKK N.dual WeakStarTendsto) {r : ℝ} (hr : 0 < r) : ∃ κ > 0, Drop N r κ := by
  sorry

end NormAttainment
