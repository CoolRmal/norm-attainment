module

public import NormAttainment.Nuclear.Sim.Dom
public import NormAttainment.Nuclear.Sim.RegAux.Chain
public import NormAttainment.Nuclear.Sim.RegAux.Estimate

/-!
# Lemma `reg` (blueprint §4.3, draft Lemma `reg`)

`exists_reg` (leaf): adding to `a₀` an independent, mean-zero perturbation `w` bounded by `L`
makes the subspace `{ξ · v + a(x)}` uniformly Euclidean: `‖·‖_{L₂} ≤ C₁ G² ‖·‖_{L₁}` on it
(the draft has `C₁ = 2¹⁰`). The original space is `{±1}ⁿ × Ω₀` with `ξᵢ(ε, ω) = εᵢ`; the new
one is `{±1}ⁿ × (Ω₀ × Ω₂)`, and `w` depends only on the `Ω₂` coordinate.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Lemma `reg`** (blueprint §4.3).

*Proof.* If `P = 0` take `w = 0`. Otherwise put `Z₀ = a₀/L` and choose recursively `Zⱼ`
(`j = 1, …, m`) on independent finite uniform factors by `exists_dom` applied to `Zⱼ₋₁`, the
first one mixed equally (a fair bit selects the factor) with the uniform law on a finite
`1/2`-norming set. Thus `‖Zⱼ₋₁(x)‖_{L₂} ≤ 64 G² 𝔼|Zⱼ(x)|` and `𝔼|Z₁(x)| ≥ d ‖x‖` for some
`d > 0` depending on `P`; stop at `m` with `2^{-m} ≤ d/2`, and put
`w = L ∑_{j ≤ m} 2^{-j} σⱼ Zⱼ` with fresh signs `σⱼ` (so `‖w‖ ≤ L` and `𝔼 w = 0`). For
`r = ξ·v + a(x)`, averaging over the fresh signs with the rest fixed and Khintchine give
`𝔼|r| ≥ 𝔼|w(x)| ≥ (L/√3)(∑ⱼ 4^{-j} (𝔼|Zⱼ(x)|)²)^{1/2}`; orthogonality and the domination
inequalities give `‖a(x)‖²_{L₂} = L² ∑_{j=0}^m 4^{-j} ‖Zⱼ(x)‖²_{L₂} ≤ 3 (4·64² G⁴ + 1)(𝔼|r|)²`
(for the last term use `2^{-m}‖x‖ ≤ 𝔼|Z₁(x)|/2`), and `‖ξ·v‖_{L₂} = ‖v‖₂ ≤ √3 𝔼|ξ·v|
≤ √3 (𝔼|r| + 𝔼|a(x)|)`. Altogether `‖r‖_{L₂} ≤ 2¹⁰ G² 𝔼|r|`. -/
theorem exists_reg : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (G L : ℝ), 1 ≤ G → 0 < L → HasG P G →
    ∀ (n : ℕ) (Ω₀ : Type) [Fintype Ω₀] [Nonempty Ω₀]
      (a₀ : (Fin n → Bool) × Ω₀ → StrongDual ℝ P), (∀ ω, ‖a₀ ω‖ ≤ L) →
      ∃ (Ω₂ : Type) (_ : Fintype Ω₂) (_ : Nonempty Ω₂) (w : Ω₂ → StrongDual ℝ P),
        (∀ ω₂, ‖w ω₂‖ ≤ L) ∧ avg w = 0 ∧
        ∀ (v : Fin n → ℝ) (x : P),
          l2Norm (fun ω : (Fin n → Bool) × (Ω₀ × Ω₂) =>
              ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) x) ≤
            C₁ * G ^ 2 * l1Norm (fun ω : (Fin n → Bool) × (Ω₀ × Ω₂) =>
              ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) x) := by
  refine ⟨2 ^ 10, by norm_num, ?_⟩
  intro P _ _ _ G L hG hL hP n Ω₀ _ _ a₀ ha₀
  -- a norming family `f`
  obtain ⟨k, f, c, hc, hf, hfc⟩ := RegAux.exists_norming P
  -- `Z₀ = a₀ / L` and Lemma `dom`
  set Z₀ : (Fin n → Bool) × Ω₀ → StrongDual ℝ P := fun ω => L⁻¹ • a₀ ω with hZ₀_def
  have hZ₀ : ∀ ω, ‖Z₀ ω‖ ≤ 1 := by
    intro ω
    rw [hZ₀_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), inv_mul_le_iff₀ hL,
      mul_one]
    exact ha₀ ω
  obtain ⟨Γ₁, _, _, Y₁, hY₁, hdom₁⟩ := exists_dom hG hP Z₀ hZ₀
  -- mix the dominating law equally with the norming family
  let Y : Bool × (Γ₁ × Fin (k + 1)) → StrongDual ℝ P := fun p =>
    if p.1 then Y₁ p.2.1 else f p.2.2
  have hY : ∀ p, ‖Y p‖ ≤ 1 := by
    intro p
    by_cases h : p.1 <;> simp [Y, h, hY₁, hf]
  have hYl1 : ∀ x, l1Norm (fun p => Y p x) =
      (l1Norm (fun γ => Y₁ γ x) + avg (fun i => |f i x|)) / 2 := by
    intro x
    unfold l1Norm
    rw [RegAux.avg_prod, RegAux.avg_bool]
    simp only [Y, ite_true, Bool.false_eq_true, ite_false]
    rw [RegAux.avg_fst (fun γ => |Y₁ γ x|), RegAux.avg_snd (fun i => |f i x|)]
  -- the length of the chain
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ c / 4 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < c / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)).trans hN.le⟩
  obtain ⟨Γ, _, _, Z, hZ, hZ0, hchain⟩ := RegAux.exists_chain hG hP Y hY m
  -- the noise `w = L ∑ⱼ 2^{-(j+1)} σⱼ Zⱼ`
  let w : (Fin (m + 1) → Bool) × Γ → StrongDual ℝ P := fun p =>
    L • ∑ j : Fin (m + 1), ((1 / 2 : ℝ) ^ (j.val + 1) * rad j p.1) • Z j p.2
  refine ⟨(Fin (m + 1) → Bool) × Γ, inferInstance, inferInstance, w, fun p => ?_, ?_,
    fun v x => ?_⟩
  · -- `‖w‖ ≤ L`
    have hgeo : ∑ j : Fin (m + 1), (1 / 2 : ℝ) ^ (j.val + 1) ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1)) (m + 1)]
      have h := sum_geometric_two_le (m + 1)
      simp_rw [pow_succ]
      rw [← Finset.sum_mul]
      linarith
    calc ‖w p‖ ≤ L * ∑ j : Fin (m + 1), (1 / 2 : ℝ) ^ (j.val + 1) := by
          simp only [w, norm_smul, Real.norm_of_nonneg hL.le]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) hL.le
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_rad, mul_one,
            abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hZ _ _)
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hgeo hL.le
      _ = L := mul_one L
  · -- `𝔼 w = 0`
    rw [RegAux.avg_prod_swap]
    have h0 : ∀ γ : Γ, avg (fun σ : Fin (m + 1) → Bool => w (σ, γ)) = 0 := by
      intro γ
      simp only [w]
      rw [RegAux.avg_smul']
      have : (fun σ : Fin (m + 1) → Bool =>
          ∑ j : Fin (m + 1), ((1 / 2 : ℝ) ^ (j.val + 1) * rad j σ) • Z j γ) =
          fun σ => ∑ j, rad j σ • (((1 / 2 : ℝ) ^ (j.val + 1)) • Z j γ) := by
        funext σ
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm]
      rw [this, RegAux.avg_sign_sum_smul, smul_zero]
    simp only [h0]
    exact RegAux.avg_zero'
  · -- the estimate
    set s : Fin (m + 1) → Γ → ℝ := fun j γ => L * (1 / 2 : ℝ) ^ (j.val + 1) * Z j γ x with hs_def
    set u : (Fin n → Bool) × Ω₀ → ℝ := fun ω => a₀ ω x with hu_def
    have hw : ∀ q : (Fin (m + 1) → Bool) × Γ, w q x = ∑ j, rad j q.1 * s j q.2 := by
      intro q
      simp only [w, s, _root_.smul_apply, smul_eq_mul]
      rw [_root_.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.smul_apply, smul_eq_mul]
      ring
    have hfun : (fun ω : (Fin n → Bool) × (Ω₀ × ((Fin (m + 1) → Bool) × Γ)) =>
        ∑ i, v i * rad i ω.1 + (a₀ (ω.1, ω.2.1) + w ω.2.2) x) =
        fun ω => ∑ i, v i * rad i ω.1 + (u (ω.1, ω.2.1) + ∑ j, rad j ω.2.2.1 * s j ω.2.2.2) := by
      funext ω
      rw [_root_.add_apply, hw]
    rw [hfun]
    -- norms of the coefficients
    have hs1 : ∀ j : Fin (m + 1), avg (fun γ => |s j γ|) =
        L * (1 / 2 : ℝ) ^ (j.val + 1) * l1Norm (fun γ => Z j γ x) := by
      intro j
      have h := RegAux.l1Norm_mul_left (L * (1 / 2 : ℝ) ^ (j.val + 1)) (fun γ => Z j γ x)
      rw [abs_of_pos (by positivity)] at h
      exact h
    have hs2 : ∀ j : Fin (m + 1), l2Norm (s j) =
        L * (1 / 2 : ℝ) ^ (j.val + 1) * l2Norm (fun γ => Z j γ x) := by
      intro j
      have h := RegAux.l2Norm_mul_left (L * (1 / 2 : ℝ) ^ (j.val + 1)) (fun γ => Z j γ x)
      rw [abs_of_pos (by positivity)] at h
      exact h
    have hY1 : l1Norm (fun γ => Y₁ γ x) ≤ 2 * l1Norm (fun γ => Z 0 γ x) := by
      rw [hZ0, hYl1]
      have : 0 ≤ avg (fun i => |f i x|) := RegAux.avg_nonneg' fun i => abs_nonneg _
      linarith
    have hYf : c * ‖x‖ ≤ 2 * l1Norm (fun γ => Z 0 γ x) := by
      rw [hZ0, hYl1]
      have := RegAux.l1Norm_nonneg (fun γ => Y₁ γ x)
      linarith [hfc x]
    refine RegAux.l2Norm_le_of_chain hG v u s ?_ (fun j => ?_) ?_
    · -- the original variable is dominated by `s₀`
      have hu : u = fun ω => L * Z₀ ω x := by
        funext ω
        simp only [u, Z₀, _root_.smul_apply, smul_eq_mul]
        field_simp
      rw [hu, RegAux.l2Norm_mul_left, abs_of_pos hL, hs1 0]
      have h1 := hdom₁ x
      have hG2 : 0 ≤ G ^ 2 := by positivity
      simp only [Fin.val_zero, zero_add, pow_one]
      calc L * l2Norm (fun ω => Z₀ ω x) ≤ L * (32 * G ^ 2 * l1Norm (fun γ => Y₁ γ x)) :=
            mul_le_mul_of_nonneg_left h1 hL.le
        _ ≤ L * (32 * G ^ 2 * (2 * l1Norm (fun γ => Z 0 γ x))) := by gcongr
        _ = 128 * G ^ 2 * (L * (1 / 2) * l1Norm (fun γ => Z 0 γ x)) := by ring
    · -- the chain
      rw [hs2, hs1]
      simp only [Fin.val_castSucc, Fin.val_succ]
      have h1 := hchain j.val j.isLt x
      calc L * (1 / 2 : ℝ) ^ (j.val + 1) * l2Norm (fun γ => Z j.val γ x)
          ≤ L * (1 / 2 : ℝ) ^ (j.val + 1) * (32 * G ^ 2 * l1Norm (fun γ => Z (j.val + 1) γ x)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 64 * G ^ 2 * (L * (1 / 2 : ℝ) ^ (j.val + 1 + 1) *
              l1Norm (fun γ => Z (j.val + 1) γ x)) := by ring
    · -- the last term, by the norming part of `Z₀`
      rw [hs2, hs1 0]
      simp only [Fin.val_last, Fin.val_zero, zero_add, pow_one]
      have h1 : l2Norm (fun γ => Z m γ x) ≤ ‖x‖ := by
        refine RegAux.l2Norm_le_of_abs_le (norm_nonneg _) fun γ => ?_
        rw [← Real.norm_eq_abs]
        exact ((Z m γ).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hZ m γ))
      calc L * (1 / 2 : ℝ) ^ (m + 1) * l2Norm (fun γ => Z m γ x)
          ≤ L * (c / 4) * ‖x‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm hL.le) h1 (RegAux.l2Norm_nonneg _)
              (by positivity)
        _ = L * (1 / 4) * (c * ‖x‖) := by ring
        _ ≤ L * (1 / 4) * (2 * l1Norm (fun γ => Z 0 γ x)) := by gcongr
        _ = L * (1 / 2) * l1Norm (fun γ => Z 0 γ x) := by ring

end NormAttainment.Nuclear.Sim
