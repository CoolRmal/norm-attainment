module

public import NormAttainment.Nuclear.Sim.Pushout

/-!
# Lemma `stable` (blueprint §3.3)

`Pushout.hasG` (leaf): `g(E') ≤ max(g(E), 2 g(B) K)` for a pushout along `u` with
`‖u|_S‖ ≤ η`, `η (1 + K) ≤ 1/2`, when lists of `B/S` lift with constant `K`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **Lemma `stable`** (blueprint §3.3; the draft uses `g(B) ≤ √3` for `B = L₁`).

*Proof.* Let `zᵢ = inl xᵢ + inr bᵢ` and `A : E' → ℓ₂ⁿ`. Lift `(bᵢ)` by `hS` to `lᵢ ∈ bᵢ + S`;
since `inr (lᵢ - bᵢ) = inl (u (lᵢ - bᵢ))`, `zᵢ = inl e'ᵢ + inr lᵢ` with
`e'ᵢ = xᵢ - u(lᵢ - bᵢ)`. For each `ε` choose `s(ε) ∈ S` with
`‖∑ εᵢ e'ᵢ - u s(ε)‖ + ‖∑ εᵢ lᵢ + s(ε)‖ ≤ ‖∑ εᵢ zᵢ‖ + δ` (quotient norm, `δ > 0` arbitrary).
With `a = 𝔼‖∑ εᵢ lᵢ + s‖` and `b₀ = 𝔼‖∑ εᵢ e'ᵢ - u s‖`, `a + b₀ ≤ Rad_{E'}(z) + δ`.
Since `dist(∑ εᵢ bᵢ, S) = dist(∑ εᵢ lᵢ, S) ≤ ‖∑ εᵢ lᵢ + s(ε)‖`, `Rad_B(l) ≤ K a`, hence
`𝔼‖s‖ ≤ (1 + K) a` and `Rad_E(e') ≤ b₀ + η (1 + K) a ≤ b₀ + a/2`. With `‖A ∘ inl‖`,
`‖A ∘ inr‖ ≤ ‖A‖`: `|∑ ⟨A zᵢ, eᵢ⟩| ≤ G ‖A‖ (b₀ + a/2) + GB ‖A‖ K a ≤ G ‖A‖ (a + b₀)`. -/
theorem Pushout.hasG {S : Submodule ℝ B} {u : B →ₗ[ℝ] E} {G GB K η : ℝ} (hE : HasG E G)
    (hB : HasG B GB) (hS : LiftProperty S K) (hu : ∀ s ∈ S, ‖u s‖ ≤ η * ‖s‖) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hηK : η * (1 + K) ≤ 1 / 2) (hGB : 0 ≤ GB) (hKG : 2 * GB * K ≤ G)
    (hG : 0 ≤ G) : HasG (Pushout S u) G := by
  sorry

end NormAttainment.Nuclear.Sim
