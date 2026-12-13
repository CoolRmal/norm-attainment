module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# The tensor identity (blueprint §4.5, "Tensor identity")

`sum_bilin_single_eq` (leaf): for a bilinear form `β` on `ℝ^Ω` that vanishes on `Q × ·` and on
`· × P`, where `ℝ^Ω = span ξ ⊕ P ⊕ Q` orthogonally and `⟨ξᵢ, ξⱼ⟩ = c δᵢⱼ`,
`c ∑_ω β(δ_ω, δ_ω) = ∑ᵢ β(ξᵢ, ξᵢ)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Trace identity** behind `𝔼 p ⊗ q = α² ∑ Ueᵢ ⊗ Veᵢ` (blueprint §4.5).

*Proof.* `∑_ω β(δ_ω, δ_ω)` is the trace of `β` for the inner product `∑_ω f(ω) g(ω)`, which is
the same in every orthonormal basis (`β(f, f) = ∑_{k,l} ⟨f, h_k⟩⟨f, h_l⟩ β(h_k, h_l)` and
Parseval). Take the basis `ξᵢ/√c`, followed by orthonormal bases of `P` and of `Q`: the
`P`-terms vanish by `hβP`, the `Q`-terms by `hβQ`, leaving `∑ᵢ β(ξᵢ, ξᵢ)/c`. (When `n = 0`,
`c` is any nonzero number and both sides vanish.) -/
theorem sum_bilin_single_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (β : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ) (ξ : Fin n → Ω → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then c else 0) {P Q : Submodule ℝ (Ω → ℝ)}
    (hP : Orth (Submodule.span ℝ (Set.range ξ)) P) (hQ : Orth (Submodule.span ℝ (Set.range ξ)) Q)
    (hPQ : Orth P Q) (hspan : Submodule.span ℝ (Set.range ξ) ⊔ P ⊔ Q = ⊤)
    (hβQ : ∀ s ∈ Q, ∀ g, β s g = 0) (hβP : ∀ f, ∀ t ∈ P, β f t = 0) :
    c * ∑ ω, β (Pi.single ω 1) (Pi.single ω 1) = ∑ i, β (ξ i) (ξ i) := by
  sorry

end NormAttainment.Nuclear.Sim
