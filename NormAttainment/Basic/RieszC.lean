module

public import NormAttainment.Defs

/-!
# Functionals on `C(K, ℝ)` as integrals

Mathlib's Riesz–Markov–Kakutani theorem (`RealRMK`) represents *positive* linear functionals on
`C_c(Ω, ℝ)` by measures. We deduce a representation of functionals that are positive only
relative to a subspace, and from it a representation of every continuous linear functional on
`C(K, ℝ)` for compact Hausdorff `K`.

* `exists_measure_of_nonneg`: let `A : V →ₗ[ℝ] C(Ω, ℝ)` and `ℓ : V →ₗ[ℝ] ℝ` with `Ω` compact
  Hausdorff, and assume `0 ≤ ℓ v + c * M` whenever `0 ≤ A v + c` pointwise. Then
  `ℓ v = ∫ A v dν` for a finite measure `ν` of total mass `M`. (The functional
  `A v + c ↦ ℓ v + c M` on the subspace `range A + ℝ 1` is positive, so it extends to a positive
  functional on `C(Ω, ℝ)` by the M. Riesz extension theorem; apply `RealRMK`.)
* `exists_measure_signed`: every `Λ ∈ C(K, ℝ)*` is `Λ g = ∫ ± g dν` on `K × Bool`, where the sign
  is that of the `Bool` coordinate and `ν` is a finite measure of mass `‖Λ‖`.
* `exists_measures_sub`: the usual form `Λ g = ∫ g dμ₁ - ∫ g dμ₂` with finite measures.
* `weakTendsto_zero_of_tendsto_pointwise`: bounded, pointwise null sequences in `C(K, ℝ)` are
  weakly null (dominated convergence).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace NormAttainment

section Abstract

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- **Relative positivity gives a representing measure.** If `ℓ v + c M ≥ 0` whenever
`A v + c ≥ 0` pointwise, then `ℓ v = ∫ A v dν` for a finite measure `ν` with total mass `M`. -/
theorem exists_measure_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] C(Ω, ℝ)) (ℓ : V →ₗ[ℝ] ℝ) (M : ℝ)
    (h : ∀ v c, (∀ ω, 0 ≤ A v ω + c) → 0 ≤ ℓ v + c * M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ ν.real univ = M ∧ ∀ v, ∫ ω, A v ω ∂ν = ℓ v := by
  -- the map `(v, c) ↦ A v + c • 1` and the functional `(v, c) ↦ ℓ v + c * M`
  let B : V × ℝ →ₗ[ℝ] C(Ω, ℝ) := A.coprod (LinearMap.smulRight LinearMap.id 1)
  let L : V × ℝ →ₗ[ℝ] ℝ := ℓ.coprod (LinearMap.smulRight LinearMap.id M)
  have hB : ∀ p ω, B p ω = A p.1 ω + p.2 := fun p ω => by simp [B]
  have hL : ∀ p, L p = ℓ p.1 + p.2 * M := fun p => by simp [L]
  have hpos : ∀ p, 0 ≤ B p → 0 ≤ L p := by
    intro p hp
    rw [hL]
    exact h _ _ fun ω => (hB p ω) ▸ hp ω
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have h1 := hpos p (by rw [hp])
    have h2 := hpos (-p) (by rw [map_neg, hp, neg_zero])
    rw [map_neg] at h2
    linarith
  -- the functional on the subspace `range B`
  let f : C(Ω, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range B, (LinearMap.ker B).liftQ L hker ∘ₗ B.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ p, f ⟨B p, LinearMap.mem_range_self B p⟩ = L p := by
    intro p
    simp [f]
  have hnonneg : ∀ x : f.domain, (x : C(Ω, ℝ)) ∈ PointedCone.positive ℝ C(Ω, ℝ) → 0 ≤ f x := by
    rintro ⟨g, p, rfl⟩ hg
    exact (hf p).symm ▸ hpos p hg
  have hdense : ∀ g, ∃ x : f.domain, (x : C(Ω, ℝ)) + g ∈ PointedCone.positive ℝ C(Ω, ℝ) := by
    intro g
    refine ⟨⟨B (0, ‖g‖), LinearMap.mem_range_self B _⟩, ?_⟩
    refine ContinuousMap.le_def.mpr fun ω => ?_
    have := (abs_le.mp ((g.norm_coe_le_norm ω).trans_eq' (Real.norm_eq_abs _).symm)).1
    simp only [FunLike.coe_add, Pi.add_apply, hB, FunLike.coe_zero, Pi.zero_apply, map_zero,
      zero_add]
    linarith
  obtain ⟨G, hGf, hGpos⟩ := riesz_extension (PointedCone.positive ℝ C(Ω, ℝ)) f hnonneg hdense
  have hGB : ∀ p, G (B p) = L p := fun p => (hGf ⟨B p, _⟩).trans (hf p)
  -- the positive functional on `C_c(Ω, ℝ)` and its Riesz measure
  let Λ : CompactlySupportedContinuousMap Ω ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g => G g.toContinuousMap
        map_add' := fun g g' => by
          rw [← map_add]
          rfl
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← map_smul]
          rfl }
      (fun g hg => hGpos _ (fun ω => hg ω))
  have hΛ : ∀ g : C(Ω, ℝ), ∫ ω, g ω ∂(RealRMK.rieszMeasure Λ) = G g := fun g =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv g)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_, fun v => ?_⟩
  · have := hΛ 1
    simp only [one_apply, integral_const, smul_eq_mul, mul_one] at this
    rw [this, show (1 : C(Ω, ℝ)) = B (0, 1) by ext ω; simp [hB], hGB, hL]
    simp
  · rw [hΛ, show A v = B (v, 0) by ext ω; simp [hB], hGB, hL]
    simp

end Abstract

section CK

variable {K : Type*} [TopologicalSpace K]

/-- The sign `1` or `-1` attached to a Boolean. -/
def boolSign (s : Bool) : ℝ := if s then 1 else -1

@[simp] lemma boolSign_true : boolSign true = 1 := rfl

@[simp] lemma boolSign_false : boolSign false = -1 := rfl

lemma abs_boolSign (s : Bool) : |boolSign s| = 1 := by cases s <;> simp

/-- The function `(k, s) ↦ ± g k` on `K × Bool` (sign `+` for `s = true`), as a linear map. -/
def signedLift : C(K, ℝ) →ₗ[ℝ] C(K × Bool, ℝ) where
  toFun g := ⟨fun p => boolSign p.2 * g p.1,
    ((continuous_of_discreteTopology (f := boolSign)).comp continuous_snd).mul
      (g.continuous.comp continuous_fst)⟩
  map_add' g g' := by ext p; simp [mul_add]
  map_smul' c g := by ext p; simp [mul_left_comm]

@[simp] lemma signedLift_apply (g : C(K, ℝ)) (p : K × Bool) :
    signedLift g p = boolSign p.2 * g p.1 := rfl

variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- **Riesz representation, signed form.** Every continuous linear functional on `C(K, ℝ)` is
`Λ g = ∫ ± g dν` for a finite measure `ν` of mass `‖Λ‖` on `K × Bool`, the sign being that of the
`Bool` coordinate. -/
theorem exists_measure_signed (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ ν.real univ = ‖Λ‖ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ p, boolSign p.2 * g p.1 ∂ν := by
  have hpos : ∀ g c, (∀ p, 0 ≤ signedLift g p + c) → 0 ≤ Λ g + c * ‖Λ‖ := by
    intro g c hgc
    rcases isEmpty_or_nonempty K with hK | hK
    · have hg : ∀ g : C(K, ℝ), g = 0 := fun g => ContinuousMap.ext fun k => isEmptyElim k
      have hΛ : ‖Λ‖ = 0 := le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun g => by
        simp [hg g]) (norm_nonneg Λ)
      simp [hg g, hΛ]
    have habs : ∀ k, |g k| ≤ c := fun k => by
      have h1 := hgc (k, true)
      have h2 := hgc (k, false)
      simp only [signedLift_apply, boolSign_true, boolSign_false] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : 0 ≤ c := (abs_nonneg _).trans (habs hK.some)
    have hgn : ‖g‖ ≤ c := (ContinuousMap.norm_le g hc).mpr fun k =>
      (Real.norm_eq_abs _).le.trans (habs k)
    have h3 : -(Λ g) ≤ ‖Λ‖ * c := by
      calc -(Λ g) ≤ |Λ g| := neg_le_abs _
        _ = ‖Λ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
        _ ≤ ‖Λ‖ * c := by gcongr
    linarith
  obtain ⟨ν, hν, hνM, hνΛ⟩ :=
    exists_measure_of_nonneg (signedLift (K := K)) (Λ : C(K, ℝ) →ₗ[ℝ] ℝ) ‖Λ‖ hpos
  exact ⟨ν, hν, hνM, fun g => (hνΛ g).symm⟩

/-- **Riesz representation.** Every continuous linear functional on `C(K, ℝ)`, `K` compact
Hausdorff, is the difference of the integrals against two finite Borel measures. -/
theorem exists_measures_sub (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ k, g k ∂μ₁ - ∫ k, g k ∂μ₂ := by
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  set S : Set (K × Bool) := Prod.snd ⁻¹' {true}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton true)
  refine ⟨(ν.restrict S).map Prod.fst, (ν.restrict Sᶜ).map Prod.fst, inferInstance,
    inferInstance, fun g => ?_⟩
  have hg : Integrable (fun p : K × Bool => boolSign p.2 * g p.1) ν :=
    (signedLift g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hΛ, ← integral_add_compl hS hg,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    setIntegral_congr_fun hS (g := fun p => g p.1) fun p hp => by simp_all [S],
    setIntegral_congr_fun hS.compl (g := fun p => -g p.1) fun p hp => by
      simp only [S, mem_compl_iff, mem_preimage, mem_singleton_iff, Bool.not_eq_true] at hp
      simp [hp],
    integral_neg, sub_eq_add_neg]

end CK

/-- **Bounded pointwise null sequences in `C(K, ℝ)` are weakly null** (dominated convergence
against the representing measures). -/
theorem weakTendsto_zero_of_tendsto_pointwise {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {g : ℕ → C(K, ℝ)} {C : ℝ} (hb : ∀ n, ‖g n‖ ≤ C)
    (hp : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0)) : WeakTendsto ℝ g 0 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Λ
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  have key : Tendsto (fun n => ∫ p, boolSign p.2 * g n p.1 ∂ν) atTop (𝓝 (∫ _p, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (signedLift (g n)).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_boolSign, one_mul]
      exact (g n).norm_coe_le_norm p.1 |>.trans (hb n)
    · simpa using (hp p.1).const_mul (boolSign p.2)
  rw [integral_zero] at key
  rw [map_zero]
  simpa only [hΛ] using key

end NormAttainment
