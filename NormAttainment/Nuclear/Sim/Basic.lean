module

public import NormAttainment.Nuclear.Defs

/-!
# Proposition `sim`: common definitions

Blueprint `blueprint/Nuclear.md`, §2–§4 (draft, Sections 2–4). This file only contains
definitions; the statements live in the other files of `NormAttainment/Nuclear/Sim/`, and
`NormAttainment/Nuclear/Simultaneous.lean` assembles Proposition `sim` from them.

## Finite uniform probability spaces
All probability spaces are finite types `Ω` with the uniform law, and functions on them are
plain functions `Ω → ℝ`.
* `l1Norm v = 𝔼|v|` and `l2Norm v = (𝔼 v²)^{1/2}` (mass `1/N` at each point, as in the draft).
* `Orth A B`: the subspaces `A, B` of `Ω → ℝ` are orthogonal for `∑_ω f(ω) g(ω)`.
* `HasDistortion A D`: `‖f‖₂ ≤ D ‖f‖₁` on `A` (the draft's distortion bounds).
* `signSpan n Ω₁`: the span `H` of the coordinate signs `ξᵢ(ε, ω) = εᵢ` on `{±1}ⁿ × Ω₁`.

## Lifting
* `LiftProperty S K`: Lemma `lift` for a subspace `S ⊆ B` with constant `K` (lists in `B/S`
  lift to lists in `B` with `Rad_B(l) ≤ K Rad_{B/S}(z)`), stated without the quotient space.

## The data of Proposition `sim`
* `SimData b U V aF dE P₁ Q₁ D La`: the output of the probabilistic part of the draft's
  Section 4 (Lemmas `repdual`, `mixed`, `reg`, `split`): the moment functions `a([y])`,
  `d([x])` on `{±1}ⁿ × Ω₁` and the orthogonal decomposition `L₂ = H ⊕ P₁ ⊕ Q₁`.
* `SimConclusion G α η b U V`: the conclusion of `SimProperty G α η` for fixed data.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

section Uniform

variable {Ω : Type*} [Fintype Ω]

/-- The `L₁` norm `𝔼|v|` for the uniform law on a finite type. -/
def l1Norm (v : Ω → ℝ) : ℝ := avg (fun ω => |v ω|)

/-- The `L₂` norm `(𝔼 v²)^{1/2}` for the uniform law on a finite type. -/
def l2Norm (v : Ω → ℝ) : ℝ := Real.sqrt (avg (fun ω => v ω ^ 2))

/-- The subspaces `A, B` of `Ω → ℝ` are orthogonal: `∑_ω f(ω) g(ω) = 0` for `f ∈ A`, `g ∈ B`. -/
def Orth (A B : Submodule ℝ (Ω → ℝ)) : Prop :=
  ∀ f ∈ A, ∀ g ∈ B, ∑ ω, f ω * g ω = 0

/-- Distortion at most `D` on the subspace `A`: `‖f‖_{L₂} ≤ D ‖f‖_{L₁}` for `f ∈ A`. -/
def HasDistortion (A : Submodule ℝ (Ω → ℝ)) (D : ℝ) : Prop :=
  ∀ f ∈ A, l2Norm f ≤ D * l1Norm f

end Uniform

/-- The span `H` of the coordinate signs `ξᵢ(ε, ω) = εᵢ` on `{±1}ⁿ × Ω₁`. -/
def signSpan (n : ℕ) (Ω₁ : Type*) : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ) :=
  Submodule.span ℝ (Set.range fun (i : Fin n) (ω : (Fin n → Bool) × Ω₁) => rad i ω.1)

/-- Lemma `lift` for `S ⊆ B` with constant `K`: every list `zᵢ ∈ B` has lifts `lᵢ ∈ zᵢ + S`
with `Rad_B(l) ≤ K Rad_{B/S}(z)`, where `Rad_{B/S}` uses the quotient norm `dist(·, S)`. -/
def LiftProperty {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (S : Submodule ℝ B)
    (K : ℝ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → B), ∃ l : Fin n → B, (∀ i, l i - z i ∈ S) ∧
    radNorm l ≤ K * avg (fun ε : Fin n → Bool => Metric.infDist (∑ i, rad i ε • z i) (S : Set B))

section Data

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} {Ω₁ : Type*} [Fintype Ω₁]

/-- The data of Proposition `sim` (draft, proof of Proposition `sim`, first part; blueprint
§4.5) on the uniform space `Ω = {±1}ⁿ × Ω₁` with coordinate signs `ξᵢ(ε, ω) = εᵢ`:

* `aF y = a([y])` and `dE x = d([x])`, where `a, d` are the regularized moment functions on the
  quotients `P = F / V ℓ₂ⁿ` and `Q = E / U ℓ₂ⁿ`, bounded by `La`, with first moments
  `𝔼 ξᵢ a([y]) = b(Ueᵢ, y)` and `𝔼 ξᵢ d([x]) = b(x, Veᵢ)`;
* an orthogonal decomposition `L₂(Ω) = H ⊕ P₁ ⊕ Q₁` (`H = signSpan n Ω₁`) with
  `a([y]) ⊥ Q₁`, `d([x]) ⊥ P₁` and distortion `≤ D` on `H + Q₁` and on `H + P₁`.

The pushouts of Proposition `sim` are taken along `S_E = H + Q₁` (into `E`) and
`S_F = H + P₁` (into `F`). -/
structure SimData (b : E →L[ℝ] F →L[ℝ] ℝ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ))
    (dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) (P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ))
    (D La : ℝ) : Prop where
  aF_le : ∀ y ω, |aF y ω| ≤ La * ‖y‖
  dE_le : ∀ x ω, |dE x ω| ≤ La * ‖x‖
  aF_V : ∀ h, aF (V h) = 0
  dE_U : ∀ h, dE (U h) = 0
  moment_aF : ∀ i y, avg (fun ω => rad i ω.1 * aF y ω) = b (U (uvec i)) y
  moment_dE : ∀ i x, avg (fun ω => rad i ω.1 * dE x ω) = b x (V (uvec i))
  orth_aF : ∀ y, ∀ s ∈ Q₁, ∑ ω, aF y ω * s ω = 0
  orth_dE : ∀ x, ∀ t ∈ P₁, ∑ ω, dE x ω * t ω = 0
  orth_P : Orth (signSpan n Ω₁) P₁
  orth_Q : Orth (signSpan n Ω₁) Q₁
  orth_PQ : Orth P₁ Q₁
  span : signSpan n Ω₁ ⊔ P₁ ⊔ Q₁ = ⊤
  distE : HasDistortion (signSpan n Ω₁ ⊔ Q₁) D
  distF : HasDistortion (signSpan n Ω₁ ⊔ P₁) D

end Data

/-- The conclusion of `SimProperty G α η` for fixed `b, U, V` (the same formula, so that
`SimProperty G α η` unfolds to `∀ … , SimConclusion G α η b U V`). -/
def SimConclusion {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G α η : ℝ) (b : E →L[ℝ] F →L[ℝ] ℝ) {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F) : Prop :=
  ∃ (E' F' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
    (_ : FiniteDimensional ℝ E') (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F')
    (_ : FiniteDimensional ℝ F') (ι : E →ₗᵢ[ℝ] E') (ι' : F →ₗᵢ[ℝ] F')
    (b' : E' →L[ℝ] F' →L[ℝ] ℝ),
    ‖b'‖ ≤ 1 ∧ (∀ x y, b' (ι x) (ι' y) = b x y) ∧ HasG E' G ∧ HasG F' G ∧
    IsEtaExt ι η ∧ IsEtaExt ι' η ∧
    (∃ p : (Fin n → Bool) → E', (∀ ε, ‖p ε‖ ≤ 1) ∧
      ∀ i, avg (fun ε => rad i ε • p ε) = α • ι (U (uvec i))) ∧
    (∃ q : (Fin n → Bool) → F', (∀ ε, ‖q ε‖ ≤ 1) ∧
      ∀ i, avg (fun ε => rad i ε • q ε) = α • ι' (V (uvec i))) ∧
    ∀ β : E' →L[ℝ] F' →L[ℝ] ℝ,
      |∑ i, β (ι (U (uvec i))) (ι' (V (uvec i)))| ≤ α⁻¹ ^ 2 * ‖β‖

end NormAttainment.Nuclear.Sim
