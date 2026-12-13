module

public import NormAttainment.Nuclear.Sim.Kahane
public import NormAttainment.Nuclear.Sim.LiftAux.Lifting

/-!
# Lemma `lift` (blueprint §3.2, draft Lemma `lift`)

* `IsLiftConst Cl`: Lemma `lift` holds with `K(D) = Cl D^{1/4}` for every finite-dimensional
  `B` and subspace `S` carrying a Euclidean norm `|·|` with `‖s‖ ≤ |s| ≤ D ‖s‖`.
* `exists_isLiftConst` (leaf): such a constant exists (`Cl = 15`; the draft has `Cl = 21`).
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

/-- **Lemma `lift`** (blueprint §3.2), with `Cl = 15` (the draft has `Cl = 21`).

*Proof* (`LiftAux.liftProperty_of_euclidean`). Let `r = D^{1/4}` and `t = 1/(2r)`. For each sign
vector `ε` choose `s(ε) ∈ S` nearest to `σ(ε) = ∑ εᵢ zᵢ` (`S` is finite-dimensional, so
`dist(·, S)` is attained), let `cᵢ = 𝔼[εᵢ s] ∈ S` and take the lifts `lᵢ = zᵢ - cᵢ`. Then
`f = σ - s` has `‖f(ε)‖ = dist(σ(ε), S)`, and `f = g + k` with the first-level function
`g = ∑ εᵢ lᵢ` and the `S`-valued function `k = ∑ εᵢ cᵢ - s`, which has no first-level part.
With the noise operators `T_t` (contractions of `L₂(B)` for `|t| ≤ 1`, acting on the Walsh level
`j` by `t^j`), put `O_s = (T_s - T_{-s})/(2s)` and `Q = (4 O_t - O_{2t})/3`. Then
`‖Q‖_{L₂(B)} ≤ 3/(2t) = 3r`; `Q` fixes level `1`, kills even levels and level `3`, and has
multipliers of modulus `≤ (2t)⁴/3 = 1/(3D)` on odd levels `≥ 5`. Using the Euclidean norm on
`S` (Parseval for `H`-valued functions) and `‖·‖ ≤ |·| ≤ D‖·‖`, `‖Q k‖_{L₂(B)} ≤ ‖k‖_{L₂(B)}/3`.
Since `g = Q f - Q k` and `‖k‖ ≤ ‖f‖ + ‖g‖`, `‖g‖_{L₂(B)} ≤ ((9r + 1)/2) ‖f‖_{L₂(B)} ≤ 5r ‖f‖`.
Finally `Rad_B(l) = ‖g‖_{L₁(B)} ≤ ‖g‖_{L₂(B)}`, and Kahane's inequality in `B/S`
(`Sim/Kahane.lean`, constant `3`) gives `‖f‖_{L₂(B)} ≤ 3 𝔼 dist(∑ εᵢ zᵢ, S)`. -/
theorem exists_isLiftConst : ∃ Cl : ℝ, 1 ≤ Cl ∧ IsLiftConst Cl :=
  ⟨15, by norm_num, fun _ _ _ _ S _ _ _ T _ hD hT => LiftAux.liftProperty_of_euclidean S T hD hT⟩

/-- Lemma `lift` for `B = L₁(Ω)` (`PiLp 1`, norm `∑_ω |s(ω)| = N ‖s‖_{L₁}`) and a subspace `S`
with `‖s‖_{L₂} ≤ D ‖s‖_{L₁}`.

*Proof.* Apply `IsLiftConst` with `H = EuclideanSpace ℝ Ω` and `T s = √N • s`: then
`‖T s‖ = N ‖s‖_{L₂}`, which lies between `N ‖s‖_{L₁} = ‖s‖` and `N D ‖s‖_{L₁} = D ‖s‖`
(`‖·‖_{L₁} ≤ ‖·‖_{L₂}` by Cauchy–Schwarz). -/
theorem IsLiftConst.liftProperty_piLp {Cl : ℝ} (hCl : IsLiftConst Cl) {Ω : Type} [Fintype Ω]
    (S : Submodule ℝ (PiLp 1 (fun _ : Ω => ℝ))) {D : ℝ} (hD : 1 ≤ D)
    (hS : ∀ s ∈ S, l2Norm (WithLp.ofLp s) ≤ D * l1Norm (WithLp.ofLp s)) :
    LiftProperty S (Cl * Real.sqrt (Real.sqrt D)) := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- `∑_ω a(ω) = N 𝔼 a`
  have hsum : ∀ a : Ω → ℝ, ∑ ω, a ω = N * avg a := by
    intro a
    rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h
      simp [avg, hN]
    · have hN' : N ≠ 0 := by positivity
      rw [avg, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
  let T : S →ₗ[ℝ] EuclideanSpace ℝ Ω :=
    Real.sqrt N • ((WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm.toLinearMap ∘ₗ
      (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).toLinearMap ∘ₗ S.subtype)
  -- the coordinates of `s ∈ S`
  let v : S → Ω → ℝ := fun s => WithLp.ofLp (s : PiLp 1 (fun _ : Ω => ℝ))
  have hT1 : ∀ s : S, ‖(s : PiLp 1 (fun _ : Ω => ℝ))‖ = N * l1Norm (v s) := by
    intro s
    rw [PiLp.norm_eq_of_L1, l1Norm, ← hsum]
    simp [v]
  have hT2 : ∀ s : S, ‖T s‖ = N * l2Norm (v s) := by
    intro s
    have h1 : T s = Real.sqrt N • WithLp.toLp 2 (v s) := rfl
    rw [h1, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), EuclideanSpace.norm_eq, l2Norm]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_mul hN0, ← mul_assoc, Real.mul_self_sqrt hN0]
  have hl12 : ∀ w : Ω → ℝ, l1Norm w ≤ l2Norm w := by
    intro w
    have h := LiftAux.avg_norm_le_l2 w
    simpa only [LiftAux.l2, Real.norm_eq_abs, sq_abs, l1Norm, l2Norm] using h
  refine hCl (PiLp 1 (fun _ : Ω => ℝ)) S (EuclideanSpace ℝ Ω) T D hD fun s => ⟨?_, ?_⟩
  · rw [hT1, hT2]
    exact mul_le_mul_of_nonneg_left (hl12 _) hN0
  · rw [hT1, hT2]
    calc N * l2Norm (v s) ≤ N * (D * l1Norm (v s)) := mul_le_mul_of_nonneg_left (hS _ s.2) hN0
      _ = D * (N * l1Norm (v s)) := by ring

/-- Lifting gives `g(B/S) ≤ K g(B)` (blueprint §3.2, last clause).

*Proof.* Given classes `zᵢ = [z̃ᵢ]` and `A : B/S → ℓ₂ⁿ`, lift `z̃` to `l` with `lᵢ - z̃ᵢ ∈ S`.
Then `∑ ⟨A zᵢ, eᵢ⟩ = ∑ ⟨(A ∘ mkQ) lᵢ, eᵢ⟩`, `‖A ∘ mkQ‖ ≤ ‖A‖`, and
`Rad_B(l) ≤ K 𝔼 dist(∑ εᵢ z̃ᵢ, S) = K Rad_{B/S}(z)` since the quotient norm is the distance
to `S`. -/
theorem LiftProperty.hasG_quotient {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Submodule ℝ B} [IsClosed (S : Set B)] {K G : ℝ} (hS : LiftProperty S K)
    (hB : HasG B G) (hK : 0 ≤ K) (hG : 0 ≤ G) : HasG (B ⧸ S) (K * G) := by
  intro n A x
  choose z hz using fun i => Submodule.Quotient.mk_surjective S (x i)
  obtain ⟨l, hl, hrad⟩ := hS n z
  set A' : B →L[ℝ] EuclideanSpace ℝ (Fin n) := A.comp S.mkQL
  have hA' : ‖A'‖ ≤ ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
    calc ‖A' b‖ = ‖A (Submodule.Quotient.mk b)‖ := rfl
      _ ≤ ‖A‖ * ‖(Submodule.Quotient.mk b : B ⧸ S)‖ := A.le_opNorm _
      _ ≤ ‖A‖ * ‖b‖ := mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le S b) (norm_nonneg _)
  have hAl : ∀ i, A' (l i) = A (x i) := by
    intro i
    rw [← hz i]
    change A (Submodule.Quotient.mk (l i)) = A (Submodule.Quotient.mk (z i))
    rw [(Submodule.Quotient.eq S).mpr (hl i)]
  have hradx : avg (fun ε : Fin n → Bool => Metric.infDist (∑ i, rad i ε • z i) (S : Set B)) =
      radNorm x := by
    rw [radNorm]
    congr 1
    funext ε
    rw [← LiftAux.norm_sum_mkQ]
    simp only [Submodule.mkQ_apply, hz]
  have hx0 : 0 ≤ radNorm x := LiftAux.avg_nonneg fun ε => norm_nonneg _
  calc |∑ i, A (x i) i| = |∑ i, A' (l i) i| := by simp only [hAl]
    _ ≤ G * ‖A'‖ * radNorm l := hB n A' l
    _ ≤ G * ‖A'‖ * (K * radNorm x) :=
        mul_le_mul_of_nonneg_left (hrad.trans_eq (by rw [hradx])) (mul_nonneg hG (norm_nonneg _))
    _ ≤ G * ‖A‖ * (K * radNorm x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA' hG) (mul_nonneg hK hx0)
    _ = K * G * ‖A‖ * radNorm x := by ring

end NormAttainment.Nuclear.Sim
