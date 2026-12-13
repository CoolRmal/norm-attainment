module

public import NormAttainment.Nuclear.Sim.Khintchine
public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Sim.Stable
public import NormAttainment.Nuclear.Sim.Descent
public import NormAttainment.Nuclear.Sim.Trace

/-!
# Proposition `sim` from its data (blueprint §4.5, second part)

`simConclusion_of_simData` (leaf): the two pushouts, the extended pairing, the functions
`p, q` on the cube and the tensor bound, from `SimData` and the numerical conditions on
`α, η, K`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Proposition `sim` from its data** (blueprint §4.5, second part).

*Construction.* Let `Ω = {±1}ⁿ × Ω₁`, `N = |Ω|`, `ξᵢ(ε, ω) = εᵢ`, `B = L₁(Ω)` as
`PiLp 1 (fun _ : Ω => ℝ)` (norm `∑ |s(ω)| = N ‖s‖_{L₁}`),
`S_E = H + Q₁` and `S_F = H + P₁` (transported to `PiLp 1`), and
`u s = α U (∑ᵢ (∑_ω s(ω) ξᵢ(ω)) eᵢ)`, `v t = α V (∑ᵢ (∑_ω t(ω) ξᵢ(ω)) eᵢ)`; thus `u ξᵢ = N α Ueᵢ`
and `u = 0` on `Q₁`.
* `‖u s‖ ≤ α D ‖s‖ ≤ η ‖s‖` on `S_E`: for `s = ξ·c + q`, `‖u s‖ ≤ N α ‖c‖₂`,
  `‖c‖₂ = ‖ξ·c‖_{L₂} ≤ ‖s‖_{L₂} ≤ D ‖s‖_{L₁}` (orthogonality and `distE`).
* `E' = Pushout S_E u`, `ι = inl` (isometric since `η ≤ 1`). `IsEtaExt ι η` is
  `Pushout.isEtaExt`; `HasG E' G` is `Pushout.hasG` with `g(L₁) ≤ √3` (`hasG_piLp_one`) and
  `hlift S_E` (`2 √3 K ≤ G`, `η (1 + K) ≤ 1/2`). The same for `F' = Pushout S_F v`.
* `b'` from `Pushout.exists_bilin` with `κ(s, y) = α ∑_ω s(ω) aF y ω` and
  `μ(t, x) = α ∑_ω t(ω) dE x ω`: `|κ(s, y)| ≤ α La ‖s‖ ‖y‖ ≤ ‖s‖ ‖y‖`; on `S_E`,
  `κ(s, y) = b(u s, y)` by `moment_aF` on `H` and `orth_aF` on `Q₁` (where `u = 0`);
  `κ(s, v t) = 0` by `aF_V`; symmetrically for `μ`.
* `p(ε) = 𝔼_{ω₁} inr(δ_{(ε, ω₁)})` and `q` likewise (`δ_ω` the unit point mass, norm `1`):
  `𝔼 εᵢ p(ε) = inr(ξᵢ / N) = inl(u ξᵢ / N) = α ι(Ueᵢ)`.
* Tensor bound: `β̃(f, g) = β(inr f, inr g)` vanishes on `Q₁ × ·` (`inr = inl ∘ u = 0` there) and
  on `· × P₁`, so `sum_bilin_single_eq` (trace in a basis adapted to `H ⊕ P₁ ⊕ Q₁`) gives
  `N ∑_ω β̃(δ_ω, δ_ω) = ∑ᵢ β̃(ξᵢ, ξᵢ) = N² α² ∑ᵢ β(ιUeᵢ, ι'Veᵢ)`, and the left side is
  `N² 𝔼_ω β(inr δ_ω, inr δ_ω)`, of absolute value `≤ N² ‖β‖`. -/
theorem simConclusion_of_simData {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : E →L[ℝ] F →L[ℝ] ℝ} (hb : ‖b‖ ≤ 1) {G α η K D La : ℝ} (hE : HasG E G) (hF : HasG F G)
    {n : ℕ} {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E} {V : EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0)
    {Ω₁ : Type} [Fintype Ω₁] [Nonempty Ω₁]
    {aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)} {dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)}
    {P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ)}
    (hd : SimData b U V aF dE P₁ Q₁ D La)
    (hlift : ∀ S : Submodule ℝ (PiLp 1 (fun _ : (Fin n → Bool) × Ω₁ => ℝ)),
      (∀ s ∈ S, l2Norm (WithLp.ofLp s) ≤ D * l1Norm (WithLp.ofLp s)) → LiftProperty S K)
    (hα : 0 < α) (hαD : α * D ≤ η) (hαLa : α * La ≤ 1) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hηK : η * (1 + K) ≤ 1 / 2) (hKG : 2 * Real.sqrt 3 * K ≤ G) (hG : Real.sqrt 3 ≤ G) :
    SimConclusion G α η b U V := by
  sorry

end NormAttainment.Nuclear.Sim
