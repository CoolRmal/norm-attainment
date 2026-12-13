module

public import NormAttainment.Nuclear.Sim.Dom
public import NormAttainment.Nuclear.Sim.RegAux.Uniform

/-!
# The dominating chain and a norming family (proof of Lemma `reg`)

* `exists_norming`: a finite-dimensional `P` has functionals `f₀, …, f_k` of norm `≤ 1` with
  `𝔼ᵢ |fᵢ(x)| ≥ c ‖x‖` for some `c > 0`. Take the coordinate functionals of a basis, divided by
  `M = 1 + ∑ ‖coordₐ‖`, and an extra `0`; the coordinate map is a linear isomorphism onto
  `ℝ^d` with the sup norm, so `‖x‖ ≤ ‖e⁻¹‖ maxₐ |coordₐ x|`.
* `exists_chain`: iterating Lemma `dom` (`exists_dom`) `m` times from a random element `Y` of
  `B_{P*}` gives `Z₀, Z₁, …` on one finite uniform space (a product, each new factor carrying
  the new variable) with `Z₀ ∼ Y` and `‖Zᵢ(x)‖_{L₂} ≤ 32 G² 𝔼|Zᵢ₊₁(x)|` for `i < m`. Only the
  laws of the single variables matter, and they are unchanged by the product extensions
  (`l1Norm_fst`, `l2Norm_fst`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A finite family of functionals of norm `≤ 1` which norms `P` up to a constant. -/
theorem exists_norming (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] :
    ∃ (k : ℕ) (f : Fin (k + 1) → StrongDual ℝ P) (c : ℝ), 0 < c ∧ (∀ i, ‖f i‖ ≤ 1) ∧
      ∀ x, c * ‖x‖ ≤ avg (fun i => |f i x|) := by
  set d := Module.finrank ℝ P
  let b := Module.finBasis ℝ P
  let g : Fin d → StrongDual ℝ P := fun a => LinearMap.toContinuousLinearMap (b.coord a)
  have hg : ∀ a x, g a x = b.equivFun x a := by
    intro a x
    simp [g, Module.Basis.coord_apply, Module.Basis.equivFun_apply]
  set M : ℝ := 1 + ∑ a, ‖g a‖ with hM_def
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ a, ‖g a‖ := sum_nonneg fun a _ => norm_nonneg _
    linarith
  have hM0 : 0 < M := by linarith
  have hgM : ∀ a, ‖g a‖ ≤ M := by
    intro a
    have := single_le_sum (f := fun a => ‖g a‖) (fun a _ => norm_nonneg _) (mem_univ a)
    linarith
  -- the comparison `‖x‖ ≤ Cb ∑ |g a x|`
  let e : P ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  set Cb : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] P)‖
  have hCb : 0 ≤ Cb := norm_nonneg _
  have hcomp : ∀ x, ‖x‖ ≤ Cb * ∑ a, |g a x| := by
    intro x
    have h1 : ‖x‖ ≤ Cb * ‖e x‖ := by
      have := (e.symm : (Fin d → ℝ) →L[ℝ] P).le_opNorm (e x)
      simpa using this
    have h2 : ‖e x‖ ≤ ∑ a, |g a x| := by
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun a _ => abs_nonneg _)).2 fun a => ?_
      have : e x a = g a x := by
        rw [hg]
        rfl
      rw [Real.norm_eq_abs, this]
      exact single_le_sum (f := fun a => |g a x|) (fun a _ => abs_nonneg _) (mem_univ a)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCb)
  -- the family
  let f : Fin (d + 1) → StrongDual ℝ P := Fin.snoc (fun a => M⁻¹ • g a) 0
  have hfs : ∀ x, ∑ i, |f i x| = M⁻¹ * ∑ a, |g a x| := by
    intro x
    rw [Fin.sum_univ_castSucc]
    simp [f, Fin.snoc_castSucc, Fin.snoc_last, abs_mul, abs_of_pos (inv_pos.2 hM0), mul_sum]
  refine ⟨d, f, (M * (Cb + 1) * (d + 1))⁻¹, by positivity, fun i => ?_, fun x => ?_⟩
  · refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [f]
    · simp only [f, Fin.snoc_castSucc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM0)]
      rw [inv_mul_le_iff₀ hM0, mul_one]
      exact hgM a
  · have havg : avg (fun i => |f i x|) = (d + 1 : ℝ)⁻¹ * (M⁻¹ * ∑ a, |g a x|) := by
      rw [avg, hfs, Fintype.card_fin, smul_eq_mul]
      push_cast
      ring
    rw [havg]
    have hS : 0 ≤ ∑ a, |g a x| := sum_nonneg fun a _ => abs_nonneg _
    have hx := hcomp x
    have hCb1 : Cb * ∑ a, |g a x| ≤ (Cb + 1) * ∑ a, |g a x| := by nlinarith
    have hd : (0 : ℝ) < d + 1 := by positivity
    rw [mul_inv, mul_inv, mul_assoc, mul_assoc]
    rw [show (d + 1 : ℝ)⁻¹ * (M⁻¹ * ∑ a, |g a x|) = M⁻¹ * ((d + 1 : ℝ)⁻¹ * ∑ a, |g a x|) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hM0.le)
    rw [mul_comm ((Cb + 1)⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hd.le)
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith

/-- **Iterating Lemma `dom`.** -/
theorem exists_chain {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {Γ₀ : Type} [Fintype Γ₀]
    [Nonempty Γ₀] (Y : Γ₀ → StrongDual ℝ P) (hY : ∀ γ, ‖Y γ‖ ≤ 1) (m : ℕ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (_ : Nonempty Γ) (Z : ℕ → Γ → StrongDual ℝ P),
      (∀ i γ, ‖Z i γ‖ ≤ 1) ∧ (∀ x, l1Norm (fun γ => Z 0 γ x) = l1Norm (fun γ => Y γ x)) ∧
      ∀ i < m, ∀ x, l2Norm (fun γ => Z i γ x) ≤ 32 * G ^ 2 * l1Norm (fun γ => Z (i + 1) γ x) := by
  induction m with
  | zero => exact ⟨Γ₀, inferInstance, inferInstance, fun _ => Y, fun _ => hY, fun _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨Γ, _, _, Z, hZ, hZ0, hchain⟩ := ih
    obtain ⟨Γ', _, _, Y', hY', hdom⟩ := exists_dom hG hP (Z m) (hZ m)
    let Z' : ℕ → Γ × Γ' → StrongDual ℝ P := fun i p => if i ≤ m then Z i p.1 else Y' p.2
    have hZ'le : ∀ i, i ≤ m → ∀ x, (fun p : Γ × Γ' => Z' i p x) = fun p => Z i p.1 x := by
      intro i hi x
      funext p
      simp [Z', hi]
    refine ⟨Γ × Γ', inferInstance, inferInstance, Z', fun i p => ?_, fun x => ?_,
      fun i hi x => ?_⟩
    · by_cases hi : i ≤ m
      · simp only [Z', hi, ite_true]; exact hZ i p.1
      · simp only [Z', hi, ite_false]; exact hY' p.2
    · rw [hZ'le 0 (Nat.zero_le _)]
      exact (l1Norm_fst (fun γ => Z 0 γ x)).trans (hZ0 x)
    · rw [hZ'le i (by omega), l2Norm_fst (fun γ => Z i γ x)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hZ'le (i + 1) hi, l1Norm_fst (fun γ => Z (i + 1) γ x)]
        exact hchain i hi x
      · have h2 : (fun p : Γ × Γ' => Z' (i + 1) p x) = fun p => Y' p.2 x := by
          funext p
          simp [Z']
        rw [h2, l1Norm_snd (fun γ => Y' γ x)]
        exact hdom x

end NormAttainment.Nuclear.Sim.RegAux
