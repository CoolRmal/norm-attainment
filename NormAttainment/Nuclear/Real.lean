module

public import NormAttainment.Nuclear.General
public import NormAttainment.Nuclear.Iteration
public import NormAttainment.Nuclear.Limit
public import NormAttainment.Nuclear.Schur
public import NormAttainment.Nuclear.Distance
public import NormAttainment.Nuclear.Scalar
public import NormAttainment.Nuclear.Pietsch
public import NormAttainment.Nuclear.Mixed
public import NormAttainment.Nuclear.Nuclearity
public import NormAttainment.Nuclear.Free

/-!
# The real space

Blueprint `blueprint/Nuclear.md`, §8. Assembly of Sections 5–7 of the draft: the limit space `X`
of `exists_construction` is complete, separable, Schur (`hasSchur_of_slack`), has bad
projections and an isometric copy of `ℓ₁` (free summands), and every `T` is `c I` plus a nuclear
operator with `|c| + ν ≤ C ‖T‖`: normalize, extract the scalar (`exists_scalar`, via
`hasDistBound` and (target)), factor through `ℓ²` (`exists_factor`) and expand on blocks
(`exists_nuclear_of_factor`, with (rep) for `X` and `X*`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-- **The real space of Theorem 2**, with an isometric copy of `ℓ₁`. -/
theorem exists_good_real : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    IsGood ℝ X ∧ Nonempty (lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) := by
  obtain ⟨X, Y, _, _, _, _, hcomp, hsep, b, E, F, J, G, M, L, η, hG, hM, hL, hη, hC⟩ :=
    exists_construction
  have hT := hC.hasTarget
  have hrep : HasRep X (2 * L) := hC.hasRep (by linarith)
  have hg : HasG X G := hC.hasG_of_stages
  have hschur : HasSchur ℝ X :=
    hasSchur_of_slack hC.mono hC.finiteDimensional hC.dense hη hC.slack
  have hd : HasDistBound X M := hasDistBound hC.bound hC.norms hM hT
  have hrepD : HasRep (StrongDual ℝ X) G := hasRep_dual hg
  have hbad : HasBadProjections ℝ X (Real.sqrt 3) := hasBadProjections_of_free hC.J_bound
  have hLG : 0 ≤ 2 * L * G := by nlinarith
  set L₀ : ℝ := 3 * Real.sqrt 3 * M with hL₀
  set K₀ : ℝ := 8 * (2 * L * G) * Real.sqrt (2 * L * G) with hK₀
  have hK0 : 0 ≤ K₀ := mul_nonneg (mul_nonneg (by norm_num) hLG) (Real.sqrt_nonneg _)
  have hL0 : 0 ≤ L₀ := by positivity
  refine ⟨X, inferInstance, inferInstance, ⟨hcomp, hsep,
    not_finiteDimensional_of_hasBadProjections hbad, hschur,
    ⟨Real.sqrt 3 * (1 + M) + K₀ * L₀, ?_⟩, ⟨_, hbad⟩⟩,
    nonempty_l1_of_free hC.mono hC.J_mem hC.J_sum hC.J_unit⟩
  intro T
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨0, fun _ => 0, fun _ => 0, by simp, fun x => ?_, by simp⟩
    simp
  have hTpos : 0 < ‖T‖ := norm_pos_iff.2 hT0
  set T' : X →L[ℝ] X := ‖T‖⁻¹ • T with hT'def
  have hT' : ‖T'‖ ≤ 1 := by
    rw [hT'def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hTpos.ne']
  obtain ⟨c, hc, hpi⟩ := exists_scalar hM hd hC.mono hC.dense hC.J_bound hC.J_sum T' hT'
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_factor _ hL0 hpi
  obtain ⟨f, y, ⟨hs, hsum⟩, hcost⟩ :=
    exists_nuclear_of_factor hschur (by linarith : (1 : ℝ) ≤ 2 * L) hG hrep hrepD A B
  refine ⟨‖T‖ * c, fun j => ‖T‖ • f j, y, ?_, fun x => ?_, ?_⟩
  · have := hs.mul_left ‖T‖
    refine this.congr fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]; ring
  · have h1 := (hsum x).const_smul ‖T‖
    have h2 : (B.comp A) x = T' x - c • x := by rw [← hAB]; simp
    rw [h2] at h1
    convert h1 using 1
    · ext j; simp [smul_smul]
    · rw [hT'def]
      simp only [smul_apply, smul_sub, smul_smul,
        mul_inv_cancel₀ hTpos.ne', one_smul]
  · have hsum_eq : ∑' j, ‖‖T‖ • f j‖ * ‖y j‖ = ‖T‖ * ∑' j, ‖f j‖ * ‖y j‖ := by
      rw [← tsum_mul_left]
      congr 1; ext j
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]; ring
    have hcost' : ∑' j, ‖f j‖ * ‖y j‖ ≤ K₀ * L₀ := by
      calc ∑' j, ‖f j‖ * ‖y j‖ ≤ K₀ * ‖A‖ * ‖B‖ := hcost
        _ ≤ K₀ * 1 * L₀ := by gcongr
        _ = K₀ * L₀ := by ring
    rw [hsum_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg T)]
    calc ‖T‖ * |c| + ‖T‖ * ∑' j, ‖f j‖ * ‖y j‖
        = ‖T‖ * (|c| + ∑' j, ‖f j‖ * ‖y j‖) := by ring
      _ ≤ ‖T‖ * (Real.sqrt 3 * (1 + M) + K₀ * L₀) := by gcongr
      _ = (Real.sqrt 3 * (1 + M) + K₀ * L₀) * ‖T‖ := by ring

end NormAttainment.Nuclear
