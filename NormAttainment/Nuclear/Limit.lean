module

public import NormAttainment.Nuclear.Defs
public import NormAttainment.Nuclear.Lim.Approx

/-!
# The limit pair: (target), (rep) and `g` for `X`

Blueprint `blueprint/Nuclear.md`, §5.4 (Lemma `limit` of the draft), from the round-by-round
properties recorded in `IsConstruction`. Notation: `eᵢ = uvec i`, and `X₀ = ⋃ₘ E m`,
`Y₀ = ⋃ₘ F m`, both dense. Only `mono`, `dense`, `hasG` and `request` are used.

**(target), `IsConstruction.hasTarget`.** Let `b(Ueᵢ, Veⱼ) = 0` for all `i, j`.
1. *Stage pairs* (`Lim.target_of_mem`). Suppose moreover `‖U‖, ‖V‖ ≤ 1` and that the columns
   lie in `E m₀`, `F m₀`. For every round `m ≥ m₀ + n`, the field `request` gives a centre
   `(U₀, V₀)` with `‖U - U₀‖, ‖V - V₀‖ ≤ 2⁻ᵐ` and `|∑ᵢ β(U₀eᵢ, V₀eᵢ)| ≤ M ‖β‖`. Let `m → ∞`;
   since `(U, V) ↦ ∑ᵢ β(Ueᵢ, Veᵢ)` is continuous, `|∑ᵢ β(Ueᵢ, Veᵢ)| ≤ M ‖β‖`. Applied to
   `U/‖U‖, V/‖V‖` this gives `M ‖β‖ ‖U‖ ‖V‖` for any norms (`Lim.target_of_mem'`).
2. *General pairs.* By `Lim.exists_approx_pair`, annihilating pairs with columns in a common
   stage converge to `(U, V)`. Both sides of the bound of step 1 pass to the limit. The draft
   corrects the approximants of the columns of `V` by combinations of dual vectors
   `y₁, …, yₖ`. Here one first approximates `V` inside the annihilator of the exact `ran U`, then
   `U` inside the annihilator of the new columns (see `Lim/Approx.lean`), so no matrix is
   inverted.

**(rep) with constant `2L`, `IsConstruction.hasRep`.**
1. *One step* (`Lim.exists_rep_step`). For `U ≠ 0`, approximate `W = (7/8) U/‖U‖` within `1/8`
   by some `U₂` with columns in a stage; then `‖U₂‖ ≤ 1`. In a round `m ≥ n + 2`, a centre
   `U₀` for the pair `(U₂, 0)` satisfies `‖U₂ - U₀‖ ≤ 1/4` and `U₀eᵢ = 𝔼 εᵢ p(ε)` with
   `‖p‖ ≤ L`. Hence `‖U/‖U‖ - U₀‖ ≤ 1/8 + 1/8 + 1/4 = 1/2`, and `‖U‖ U₀`, `‖U‖ p` make the step:
   `‖U - ‖U‖ U₀‖ ≤ ‖U‖/2` with a coefficient function of norm `≤ L ‖U‖`.
2. *Iteration.* The residuals `R₀ = U`, `R_{j+1} = R_j - U₀(R_j)` satisfy `‖R_j‖ ≤ 2⁻ʲ ‖U‖`
   and `∑_{j<N} U₀(R_j) = U - R_N → U`. The coefficient functions satisfy
   `‖p_j‖ ≤ L 2⁻ʲ ‖U‖`. By completeness `p = ∑_j p_j` converges pointwise, with
   `‖p‖ ≤ 2L ‖U‖`, and `𝔼 εᵢ p(ε) = ∑_j U₀(R_j)eᵢ = Ueᵢ` (the average is a finite sum).

**`g(X) ≤ G`, `IsConstruction.hasG_of_stages`.** Let `A : X → ℓ₂ⁿ` and `x₁, …, xₙ ∈ X`.
* If `G ≥ 0`, approximate each `xᵢ` within `δ` by `x'ᵢ` in a common stage `E m`. Apply
  `HasG (E m) G` to the restriction of `A` to `E m`, of norm `≤ ‖A‖`. Moreover
  `|∑ᵢ (A xᵢ)ᵢ - ∑ᵢ (A x'ᵢ)ᵢ| ≤ n ‖A‖ δ` and `Rad(x') ≤ Rad(x) + n δ`. Let `δ → 0`.
* If `G < 0`, then `HasG (E m) G` forces `E m = 0`: for `v ≠ 0` in `E m`, test it with
  `n = 1` and `A = f(·) e₀`, where `f` norms `v`. So `X = 0` by density, and both sides vanish.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : X →L[ℝ] Y →L[ℝ] ℝ}
  {E : ℕ → Submodule ℝ X} {F : ℕ → Submodule ℝ Y} {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
  {G M L η : ℝ}

namespace Lim

/-- (target) for contractions with columns in a stage: pass to the limit along the centres of
the nets of all later rounds. -/
theorem target_of_mem (hC : IsConstruction b E F J G M L η) {n m₀ : ℕ}
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (hU1 : ‖U‖ ≤ 1) (hV1 : ‖V‖ ≤ 1) (hU : ∀ i, U (uvec i) ∈ E m₀)
    (hV : ∀ i, V (uvec i) ∈ F m₀) (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0)
    (β : X →L[ℝ] Y →L[ℝ] ℝ) : |∑ i, β (U (uvec i)) (V (uvec i))| ≤ M * ‖β‖ := by
  have hreq : ∀ k : ℕ, ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
      (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] Y),
      ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ (k + (m₀ + n)) ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ (k + (m₀ + n)) ∧
      |∑ i, β (U₀ (uvec i)) (V₀ (uvec i))| ≤ M * ‖β‖ := by
    intro k
    obtain ⟨U₀, V₀, -, -, -, -, -, h1, h2, h3, -⟩ := hC.request (k + (m₀ + n)) n (by omega) U V
      hU1 hV1 (fun i => hC.mono (by omega) (hU i)) (fun i => hC.mono_flip (by omega) (hV i)) hUV
    exact ⟨U₀, V₀, h1, h2, h3 β⟩
  choose U₀ V₀ hU₀ hV₀ hβ using hreq
  have hgeom : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + (m₀ + n))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat _)
  have hUt : Tendsto U₀ atTop (𝓝 U) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [norm_sub_rev]; exact hU₀ k)
      hgeom
  have hVt : Tendsto V₀ atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by rw [norm_sub_rev]; exact hV₀ k)
      hgeom
  exact le_of_tendsto' (tendsto_sum_apply β hUt hVt).abs hβ

/-- (target) for annihilating pairs with columns in a stage, by scaling. -/
theorem target_of_mem' (hC : IsConstruction b E F J G M L η) {n m : ℕ}
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (hU : ∀ i, U (uvec i) ∈ E m) (hV : ∀ i, V (uvec i) ∈ F m)
    (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0) (β : X →L[ℝ] Y →L[ℝ] ℝ) :
    |∑ i, β (U (uvec i)) (V (uvec i))| ≤ M * ‖β‖ * ‖U‖ * ‖V‖ := by
  rcases eq_or_ne U 0 with rfl | hU0
  · simp
  rcases eq_or_ne V 0 with rfl | hV0
  · simp
  have ha : 0 < ‖U‖ := norm_pos_iff.2 hU0
  have hc : 0 < ‖V‖ := norm_pos_iff.2 hV0
  have key := target_of_mem hC (‖U‖⁻¹ • U) (‖V‖⁻¹ • V)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne'])
    (fun i => by simpa using (E m).smul_mem ‖U‖⁻¹ (hU i))
    (fun i => by simpa using (F m).smul_mem ‖V‖⁻¹ (hV i))
    (fun i j => by simp [hUV i j]) β
  have hsum : ∑ i, β ((‖U‖⁻¹ • U) (uvec i)) ((‖V‖⁻¹ • V) (uvec i)) =
      (‖U‖⁻¹ * ‖V‖⁻¹) * ∑ i, β (U (uvec i)) (V (uvec i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, map_smul, smul_eq_mul]
    ring
  rw [hsum, abs_mul, abs_of_pos (by positivity)] at key
  calc |∑ i, β (U (uvec i)) (V (uvec i))|
      = (‖U‖ * ‖V‖) * ((‖U‖⁻¹ * ‖V‖⁻¹) * |∑ i, β (U (uvec i)) (V (uvec i))|) := by
        field_simp
    _ ≤ (‖U‖ * ‖V‖) * (M * ‖β‖) := by gcongr
    _ = M * ‖β‖ * ‖U‖ * ‖V‖ := by ring

end Lim

/-- Estimate (target) for the limit pair. -/
theorem IsConstruction.hasTarget (hC : IsConstruction b E F J G M L η) : HasTarget b M := by
  intro n U V hUV β
  have happrox : ∀ k : ℕ, ∃ (U' : EuclideanSpace ℝ (Fin n) →L[ℝ] X)
      (V' : EuclideanSpace ℝ (Fin n) →L[ℝ] Y),
      (∃ m, (∀ i, U' (uvec i) ∈ E m) ∧ ∀ i, V' (uvec i) ∈ F m) ∧
      (∀ i j, b (U' (uvec i)) (V' (uvec j)) = 0) ∧
      ‖U' - U‖ ≤ 1 / ((k : ℝ) + 1) ∧ ‖V' - V‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨U', V', hm, h0, h1, h2⟩ := Lim.exists_approx_pair hC.mono hC.mono_flip hC.dense
      hC.dense_flip U V hUV (Nat.one_div_pos_of_nat (n := k))
    exact ⟨U', V', hm.exists, h0, h1, h2⟩
  choose U' V' hm h0 h1 h2 using happrox
  have hUt : Tendsto U' atTop (𝓝 U) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) h1 tendsto_one_div_add_atTop_nhds_zero_nat)
  have hVt : Tendsto V' atTop (𝓝 V) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) h2 tendsto_one_div_add_atTop_nhds_zero_nat)
  have hR : Tendsto (fun k => M * ‖β‖ * ‖U' k‖ * ‖V' k‖) atTop
      (𝓝 (M * ‖β‖ * ‖U‖ * ‖V‖)) :=
    (tendsto_const_nhds.mul hUt.norm).mul hVt.norm
  refine le_of_tendsto_of_tendsto' (Lim.tendsto_sum_apply β hUt hVt).abs hR fun k => ?_
  obtain ⟨m, hmU, hmV⟩ := hm k
  exact Lim.target_of_mem' hC (U' k) (V' k) hmU hmV (h0 k) β

namespace Lim

theorem avg_smul {Ω : Type*} [Fintype Ω] {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (c : ℝ)
    (f : Ω → Z) : avg (fun ω => c • f ω) = c • avg f := by
  simp [avg, Finset.smul_sum, smul_comm c]

/-- One step of (rep): `U` is approximated within `‖U‖/2` by an operator whose columns are the
first Walsh coefficients of a function of norm `≤ L ‖U‖`. -/
theorem exists_rep_step (hC : IsConstruction b E F J G M L η) {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) :
    ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (p : (Fin n → Bool) → X),
      ‖U - U₀‖ ≤ ‖U‖ / 2 ∧ (∀ ε, ‖p ε‖ ≤ L * ‖U‖) ∧
      ∀ i, U₀ (uvec i) = avg (fun ε => rad i ε • p ε) := by
  rcases eq_or_ne U 0 with rfl | hU0
  · exact ⟨0, 0, by simp, fun ε => by simp, fun i => by simp [avg]⟩
  have ha : 0 < ‖U‖ := norm_pos_iff.2 hU0
  set W : EuclideanSpace ℝ (Fin n) →L[ℝ] X := (7 / 8 * ‖U‖⁻¹) • U with hW
  obtain ⟨U₂, V₂, hm, -, hU₂, -⟩ := exists_approx_pair (b := b) hC.mono hC.mono_flip hC.dense
    hC.dense_flip W 0 (fun i j => by simp) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨m, ⟨hmU, -⟩, hmn⟩ := (hm.and (eventually_ge_atTop (n + 2))).exists
  have hWn : ‖W‖ = 7 / 8 := by
    rw [hW, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hU₂1 : ‖U₂‖ ≤ 1 := by
    calc ‖U₂‖ = ‖(U₂ - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖U₂ - W‖ + ‖W‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 7 / 8 := by rw [hWn]; gcongr
      _ = 1 := by norm_num
  obtain ⟨U₀, -, -, -, -, -, -, hUU₀, -, -, p, hp, hpU₀⟩ := hC.request m n (by omega) U₂ 0
    hU₂1 (by simp) hmU (fun i => by simp) (fun i j => by simp)
  have hm2 : (2 : ℝ)⁻¹ ^ m ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  refine ⟨‖U‖ • U₀, ‖U‖ • p, ?_, fun ε => ?_, fun i => ?_⟩
  · have h1 : U - ‖U‖ • U₀ = ‖U‖ • ((‖U‖⁻¹ • U - W) + (W - U₂) + (U₂ - U₀)) := by
      rw [sub_add_sub_cancel, sub_add_sub_cancel, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne',
        one_smul]
    have h2 : ‖U‖⁻¹ • U - W = (1 / 8 * ‖U‖⁻¹) • U := by
      rw [hW, ← sub_smul]
      congr 1
      ring
    have h3 : ‖‖U‖⁻¹ • U - W‖ = 1 / 8 := by
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [h1, norm_smul, Real.norm_of_nonneg ha.le]
    have h4 : ‖(‖U‖⁻¹ • U - W) + (W - U₂) + (U₂ - U₀)‖ ≤ 1 / 2 := by
      calc _ ≤ ‖‖U‖⁻¹ • U - W‖ + ‖W - U₂‖ + ‖U₂ - U₀‖ := norm_add₃_le
        _ ≤ 1 / 8 + 1 / 8 + 1 / 4 := by
          rw [h3, norm_sub_rev W]
          gcongr
          exact hUU₀.trans hm2
        _ = 1 / 2 := by norm_num
    calc ‖U‖ * _ ≤ ‖U‖ * (1 / 2) := by gcongr
      _ = ‖U‖ / 2 := by ring
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hp ε) ha.le
  · rw [smul_apply, hpU₀, ← avg_smul]
    congr 1
    ext ε
    rw [Pi.smul_apply, smul_comm]

end Lim

/-- Property (rep) for `X` with constant `2L` (`4/α` in the draft). -/
theorem IsConstruction.hasRep [CompleteSpace X] (hC : IsConstruction b E F J G M L η)
    (hL : 0 ≤ L) : HasRep X (2 * L) := by
  intro n U
  choose next pf hnext hpf hrep using
    fun W : EuclideanSpace ℝ (Fin n) →L[ℝ] X => Lim.exists_rep_step hC W
  let R : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] X := fun j => Nat.rec U (fun _ W => W - next W) j
  have hR0 : R 0 = U := rfl
  have hRs : ∀ j, R (j + 1) = R j - next (R j) := fun j => rfl
  have hRn : ∀ j, ‖R j‖ ≤ (1 / 2) ^ j * ‖U‖ := by
    intro j
    induction j with
    | zero => simp [hR0]
    | succ j ih =>
      rw [hRs]
      calc ‖R j - next (R j)‖ ≤ ‖R j‖ / 2 := hnext _
        _ ≤ (1 / 2) ^ j * ‖U‖ / 2 := by gcongr
        _ = (1 / 2) ^ (j + 1) * ‖U‖ := by ring
  have hpart : ∀ N, ∑ j ∈ Finset.range N, next (R j) = U - R N := by
    intro N
    induction N with
    | zero => simp [hR0]
    | succ N ih => rw [Finset.sum_range_succ, ih, hRs]; abel
  have hRt : Tendsto R atTop (𝓝 0) := by
    refine squeeze_zero_norm hRn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖U‖
  have hbound : ∀ j ε, ‖pf (R j) ε‖ ≤ L * ‖U‖ * (1 / 2) ^ j := fun j ε => by
    calc ‖pf (R j) ε‖ ≤ L * ‖R j‖ := hpf _ ε
      _ ≤ L * ((1 / 2) ^ j * ‖U‖) := by gcongr; exact hRn j
      _ = L * ‖U‖ * (1 / 2) ^ j := by ring
  have hgeom : HasSum (fun j : ℕ => L * ‖U‖ * (1 / 2 : ℝ) ^ j) (L * ‖U‖ * 2) :=
    hasSum_geometric_two.mul_left _
  have hsumm : ∀ ε, Summable fun j => pf (R j) ε := fun ε =>
    Summable.of_norm_bounded hgeom.summable fun j => hbound j ε
  refine ⟨fun ε => ∑' j, pf (R j) ε, fun ε => ?_, fun i => ?_⟩
  · calc ‖∑' j, pf (R j) ε‖ ≤ L * ‖U‖ * 2 :=
          (hsumm ε).hasSum.norm_le_of_bounded hgeom fun j => hbound j ε
      _ = 2 * L * ‖U‖ := by ring
  · have h1 : HasSum (fun j => avg fun ε => rad i ε • pf (R j) ε)
        (avg fun ε => rad i ε • ∑' j, pf (R j) ε) := by
      unfold avg
      exact (hasSum_sum fun ε _ => (hsumm ε).hasSum.const_smul (rad i ε)).const_smul _
    have h2 : ∀ N, ∑ j ∈ Finset.range N, (avg fun ε => rad i ε • pf (R j) ε) =
        U (uvec i) - R N (uvec i) := by
      intro N
      rw [← sub_apply, ← hpart N, sum_apply]
      exact Finset.sum_congr rfl fun j _ => (hrep (R j) i).symm
    have h3 : Tendsto (fun N => R N (uvec i)) atTop (𝓝 0) := by
      have := ((ContinuousLinearMap.apply ℝ X (uvec i)).continuous.tendsto 0).comp hRt
      rw [map_zero] at this
      exact this
    have h4 : Tendsto (fun N => ∑ j ∈ Finset.range N, (avg fun ε => rad i ε • pf (R j) ε))
        atTop (𝓝 (U (uvec i))) := by
      simp_rw [h2]
      simpa using (tendsto_const_nhds (x := U (uvec i))).sub h3
    exact tendsto_nhds_unique h4 h1.tendsto_sum_nat

namespace Lim

theorem abs_rad {n : ℕ} (i : Fin n) (ε : Fin n → Bool) : |rad i ε| = 1 := by
  unfold rad sgn
  split_ifs <;> simp

theorem radNorm_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ radNorm x := by
  unfold radNorm avg
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => norm_nonneg _)

theorem radNorm_le_add {n : ℕ} (x y : Fin n → X) :
    radNorm y ≤ radNorm x + ∑ i, ‖y i - x i‖ := by
  have hle : ∀ ε : Fin n → Bool,
      ‖∑ i, rad i ε • y i‖ ≤ ‖∑ i, rad i ε • x i‖ + ∑ i, ‖y i - x i‖ := by
    intro ε
    have h : ∑ i, rad i ε • y i = ∑ i, rad i ε • x i + ∑ i, rad i ε • (y i - x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub]
      abel
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) _)
    rw [norm_smul, Real.norm_eq_abs, abs_rad, one_mul]
  have hcard : (0 : ℝ) < Fintype.card (Fin n → Bool) := by exact_mod_cast Fintype.card_pos
  unfold radNorm avg
  simp only [smul_eq_mul]
  calc (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ ε, ‖∑ i, rad i ε • y i‖
      ≤ (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
          ∑ ε : Fin n → Bool, (‖∑ i, rad i ε • x i‖ + ∑ i, ‖y i - x i‖) := by
        gcongr with ε
        exact hle ε
    _ = _ := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end Lim

/-- `g(X) ≤ G`. -/
theorem IsConstruction.hasG_of_stages (hC : IsConstruction b E F J G M L η) : HasG X G := by
  intro n A x
  by_cases hG : 0 ≤ G
  · have key : ∀ δ > 0, |∑ i, A (x i) i| ≤
        G * ‖A‖ * radNorm x + (G * ‖A‖ + ‖A‖) * (n * δ) := by
      intro δ hδ
      choose x' hx' hxx' using fun i => hC.dense.exists_dist_lt (x i) hδ
      obtain ⟨m, hm⟩ :=
        (Lim.eventually_forall_mem hC.mono fun i => Set.mem_iUnion.1 (hx' i)).exists
      have hstage := hC.hasG m n (A.comp (E m).subtypeL) (fun i => ⟨x' i, hm i⟩)
      have hA' : ‖A.comp (E m).subtypeL‖ ≤ ‖A‖ := by
        calc _ ≤ ‖A‖ * ‖(E m).subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖A‖ * 1 := by gcongr; exact Submodule.norm_subtypeL_le _
          _ = ‖A‖ := mul_one _
      have hrad : radNorm (fun i => (⟨x' i, hm i⟩ : E m)) = radNorm x' := by
        unfold radNorm
        congr 1
        ext ε
        rw [← Submodule.norm_coe]
        simp
      have hsumd : ∑ i, ‖x' i - x i‖ ≤ n * δ := by
        calc _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => by
              rw [← dist_eq_norm, dist_comm]; exact (hxx' i).le
          _ = n * δ := by simp
      have h1 : |∑ i, A (x' i) i| ≤ G * ‖A‖ * radNorm x' := by
        rw [← hrad]
        calc |∑ i, A (x' i) i| = |∑ i, (A.comp (E m).subtypeL) ⟨x' i, hm i⟩ i| := rfl
          _ ≤ G * ‖A.comp (E m).subtypeL‖ * radNorm (fun i => (⟨x' i, hm i⟩ : E m)) := hstage
          _ ≤ G * ‖A‖ * radNorm (fun i => (⟨x' i, hm i⟩ : E m)) := by
            gcongr
            exact Lim.radNorm_nonneg _
      have h2 : |∑ i, A (x i) i - ∑ i, A (x' i) i| ≤ ‖A‖ * (n * δ) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |A (x i) i - A (x' i) i| ≤ ∑ i, ‖A‖ * ‖x' i - x i‖ :=
              Finset.sum_le_sum fun i _ => by
                have : A (x i) i - A (x' i) i = (A (x i - x' i)) i := by simp [map_sub]
                rw [this, ← Real.norm_eq_abs, norm_sub_rev (x' i)]
                exact (PiLp.norm_apply_le _ i).trans (A.le_opNorm _)
          _ = ‖A‖ * ∑ i, ‖x' i - x i‖ := by rw [Finset.mul_sum]
          _ ≤ ‖A‖ * (n * δ) := by gcongr
      have h3 := Lim.radNorm_le_add x x'
      calc |∑ i, A (x i) i| ≤ |∑ i, A (x' i) i| + |∑ i, A (x i) i - ∑ i, A (x' i) i| := by
            have := abs_add_le (∑ i, A (x' i) i) (∑ i, A (x i) i - ∑ i, A (x' i) i)
            rwa [add_sub_cancel] at this
        _ ≤ G * ‖A‖ * radNorm x' + ‖A‖ * (n * δ) := add_le_add h1 h2
        _ ≤ G * ‖A‖ * (radNorm x + n * δ) + ‖A‖ * (n * δ) := by gcongr; linarith
        _ = G * ‖A‖ * radNorm x + (G * ‖A‖ + ‖A‖) * (n * δ) := by ring
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := (G * ‖A‖ + ‖A‖) * n with hCdef
    have hC0 : 0 ≤ C := by positivity
    have hk := key (ε / (C + 1)) (by positivity)
    have h5 : (G * ‖A‖ + ‖A‖) * (n * (ε / (C + 1))) = C * (ε / (C + 1)) := by ring
    have h6 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · push Not at hG
    have hzero : ∀ m, ∀ v ∈ E m, v = 0 := by
      intro m v hv
      by_contra hv0
      set w : E m := ⟨v, hv⟩
      obtain ⟨f, -, hfw⟩ := exists_dual_vector'' ℝ w
      have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h => hv0 (congrArg Subtype.val h)
      have hst := hC.hasG m 1 (f.smulRight (uvec (0 : Fin 1))) (fun _ => w)
      have hl : ∑ i : Fin 1, (f.smulRight (uvec (0 : Fin 1))) w i = ‖w‖ := by
        simp [hfw, uvec]
      rw [hl, abs_of_pos hw] at hst
      have h0 := Lim.radNorm_nonneg (fun _ : Fin 1 => w)
      have h1 := norm_nonneg (f.smulRight (uvec (0 : Fin 1)))
      nlinarith [mul_nonneg h1 h0]
    have hX : ∀ v : X, v = 0 := by
      intro v
      have hsub : (⋃ m, (E m : Set X)) ⊆ {0} := by
        intro y hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hy
        exact hzero m y hm
      have := closure_mono hsub (hC.dense v)
      rwa [closure_singleton] at this
    have hx : x = 0 := funext fun i => hX _
    subst hx
    simp [radNorm, avg]

end NormAttainment.Nuclear
