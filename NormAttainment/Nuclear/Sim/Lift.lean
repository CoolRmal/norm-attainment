module

public import NormAttainment.Nuclear.Sim.Kahane

/-!
# Lemma `lift` (blueprint §3.2, draft Lemma `lift`)

* `IsLiftConst Cl`: Lemma `lift` holds with `K(D) = Cl D^{1/4}` for every finite-dimensional
  `B` and subspace `S` carrying a Euclidean norm `|·|` with `‖s‖ ≤ |s| ≤ D ‖s‖`.
* `exists_isLiftConst` (leaf): such a constant exists (the draft has `Cl = 21`).
* `IsLiftConst.liftProperty_piLp` (leaf): the case `B = L₁(Ω)` (`PiLp 1`) with the distortion
  bound `‖s‖_{L₂} ≤ D ‖s‖_{L₁}` on `S`, used for the pushouts of Proposition `sim`.
* `LiftProperty.hasG_quotient` (leaf): lifting gives `g(B/S) ≤ K g(B)`, used for the quotients
  `P = F / V ℓ₂ⁿ` and `Q = E / U ℓ₂ⁿ` (distortion `4` from the lower bound `1/4`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- `Cl` is a constant for Lemma `lift`: whenever `S ⊆ B` carries a Euclidean norm
`|s| = ‖T s‖` with `‖s‖ ≤ |s| ≤ D ‖s‖` and `D ≥ 1`, lists in `B/S` lift with constant
`K(D) = Cl D^{1/4}` (`D^{1/4}` written `√√D`). -/
def IsLiftConst (Cl : ℝ) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (S : Submodule ℝ B) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : S →ₗ[ℝ] H) (D : ℝ), 1 ≤ D → (∀ s : S, ‖(s : B)‖ ≤ ‖T s‖ ∧ ‖T s‖ ≤ D * ‖(s : B)‖) →
    LiftProperty S (Cl * Real.sqrt (Real.sqrt D))

/-- **Lemma `lift`** (blueprint §3.2), with `Cl = 21` in the draft.

*Proof.* Fix representatives `zᵢ ∈ B`. For each sign vector `ε` choose `f(ε) ∈ ∑ εᵢ zᵢ + S`
of minimal norm (`S` is finite-dimensional, so `dist(·, S)` is attained), so that
`‖f(ε)‖ = dist(∑ εᵢ zᵢ, S)`. Let `P₁ f = ∑ εᵢ 𝔼[εᵢ f]` be the first Walsh level and
`h = f - P₁ f`; it is `S`-valued and has no first-level part. With the noise operators `T_t`
(averages of translations, so contractive on `L₂(B)` for `|t| ≤ 1`, acting on the Walsh level
`j` by `t^j`), put `O_s = (T_s - T_{-s})/(2s)`, `t = D^{-1/4}/2` and `Q = (4 O_t - O_{2t})/3`.
Then `‖Q‖_{L₂(B)} ≤ 3/(2t) = 3 D^{1/4}`; `Q` fixes level `1`, kills even levels and level `3`,
and has multipliers `≤ (2t)⁴/3 = 1/(3D)` on odd levels `≥ 5`. Using the Euclidean norm on `S`
(Parseval for `H`-valued functions) and the comparison `‖·‖ ≤ |·| ≤ D‖·‖`,
`‖Q h‖_{L₂(B)} ≤ ‖h‖_{L₂(B)}/3`. From `h = (I - Q) f + Q h`,
`‖h‖ ≤ (3/2)(1 + 3D^{1/4}) ‖f‖` and `‖P₁ f‖_{L₂(B)} ≤ 7 D^{1/4} ‖f‖_{L₂(B)}`. Kahane's
inequality in `B/S` (`Sim/Kahane.lean`, constant `3`) gives
`‖f‖_{L₂(B)} ≤ 3 𝔼 dist(∑ εᵢ zᵢ, S)`, and `Rad_B(l) ≤ ‖P₁ f‖_{L₂(B)}` for the lifts
`lᵢ = 𝔼[εᵢ f] ∈ zᵢ + S`. Hence `K(D) = 21 D^{1/4}`. -/
theorem exists_isLiftConst : ∃ Cl : ℝ, 1 ≤ Cl ∧ IsLiftConst Cl := by
  sorry

/-- Lemma `lift` for `B = L₁(Ω)` (`PiLp 1`, norm `∑_ω |s(ω)| = N ‖s‖_{L₁}`) and a subspace `S`
with `‖s‖_{L₂} ≤ D ‖s‖_{L₁}`.

*Proof.* Apply `IsLiftConst` with `H = EuclideanSpace ℝ Ω` and `T s = √N • s`: then
`‖T s‖ = N ‖s‖_{L₂}`, which lies between `N ‖s‖_{L₁} = ‖s‖` and `N D ‖s‖_{L₁} = D ‖s‖`
(`‖·‖_{L₁} ≤ ‖·‖_{L₂}` by Cauchy–Schwarz). -/
theorem IsLiftConst.liftProperty_piLp {Cl : ℝ} (hCl : IsLiftConst Cl) {Ω : Type} [Fintype Ω]
    (S : Submodule ℝ (PiLp 1 (fun _ : Ω => ℝ))) {D : ℝ} (hD : 1 ≤ D)
    (hS : ∀ s ∈ S, l2Norm (WithLp.ofLp s) ≤ D * l1Norm (WithLp.ofLp s)) :
    LiftProperty S (Cl * Real.sqrt (Real.sqrt D)) := by
  sorry

/-- Lifting gives `g(B/S) ≤ K g(B)` (blueprint §3.2, last clause).

*Proof.* Given classes `zᵢ = [z̃ᵢ]` and `A : B/S → ℓ₂ⁿ`, lift `z̃` to `l` with `lᵢ - z̃ᵢ ∈ S`.
Then `∑ ⟨A zᵢ, eᵢ⟩ = ∑ ⟨(A ∘ mkQ) lᵢ, eᵢ⟩`, `‖A ∘ mkQ‖ ≤ ‖A‖`, and
`Rad_B(l) ≤ K 𝔼 dist(∑ εᵢ z̃ᵢ, S) = K Rad_{B/S}(z)` since the quotient norm is the distance
to `S`. -/
theorem LiftProperty.hasG_quotient {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Submodule ℝ B} [IsClosed (S : Set B)] {K G : ℝ} (hS : LiftProperty S K)
    (hB : HasG B G) (hK : 0 ≤ K) (hG : 0 ≤ G) : HasG (B ⧸ S) (K * G) := by
  sorry

end NormAttainment.Nuclear.Sim
