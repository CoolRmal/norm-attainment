module

public import NormAttainment.Nuclear.Sim.RegAux.Uniform

/-!
# Realizing a tensor as `𝔼 m ⊗ l` (helpers for `exists_represent`)

All identities between tensors are tested against products `f ⊗ h` of functionals.

* `exists_balanced`: `x ⊗ y = x' ⊗ y'` with `‖x'‖ = ‖y'‖ = (‖x‖ ‖y‖)^{1/2}` (rescale by
  `t = (‖y‖/‖x‖)^{1/2}` and `t⁻¹`; use `0 ⊗ 0` if `x = 0` or `y = 0`).
* `exists_avg_eq_sum`: a finite family `∑ᵢ xᵢ ⊗ yᵢ` of cost `c = ∑ ‖xᵢ‖ ‖yᵢ‖ ≤ C`, `C ≥ 1`,
  equals `𝔼 m ⊗ l` on a finite uniform space with `‖m‖, ‖l‖ ≤ (2C)^{1/2}`. Balance the terms,
  `‖xᵢ‖ = ‖yᵢ‖ = cᵢ^{1/2}`, put `q = |ι| + 1` and `kᵢ = ⌈q cᵢ⌉`, and let
  `Ω = Σ_{o : Option ι} Fin k_o` (`k_none = 1`, a dummy block with `m = l = 0`), of size
  `N = 1 + ∑ kᵢ ≤ q (c + 1)`. On the block of `i` put `m = (N/kᵢ)^{1/2} xᵢ`,
  `l = (N/kᵢ)^{1/2} yᵢ`. Then `𝔼 m ⊗ l = N⁻¹ ∑ᵢ kᵢ (N/kᵢ) xᵢ ⊗ yᵢ` (if `kᵢ = 0` then
  `cᵢ = 0` and the term vanishes), and `‖m‖² = N cᵢ / kᵢ ≤ N / q ≤ c + 1 ≤ 2C`.
* `exists_finite_family`: in finite dimensions a series `∑ⱼ zⱼ ⊗ wⱼ` of cost `c` equals a
  finite family of cost `≤ c + 1`. Choose `J` with tail cost `∑_{j ≥ J} ‖zⱼ‖ ‖wⱼ‖ ≤ δ` and
  expand the tail in bases `(eₐ)`, `(f_b)` with coordinate functionals `eₐ*`, `f_b*`:
  `∑_{j ≥ J} f(zⱼ) h(wⱼ) = ∑_{a,b} T_{ab} f(eₐ) h(f_b)` with
  `T_{ab} = ∑_{j ≥ J} eₐ*(zⱼ) f_b*(wⱼ)`, `|T_{ab}| ≤ ‖eₐ*‖ ‖f_b*‖ δ`. The family is the head
  `(zⱼ, wⱼ)_{j < J}` and `(T_{ab} eₐ, f_b)`, of cost `≤ c + δ M₀` with
  `M₀ = ∑_{a,b} ‖eₐ*‖ ‖eₐ‖ ‖f_b*‖ ‖f_b‖`; take `δ = 1/(M₀ + 1)`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace NormAttainment.Nuclear.Sim.RegAux

variable {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Balancing an elementary tensor. -/
theorem exists_balanced (x : Z) (y : W) :
    ∃ (x' : Z) (y' : W), ‖x'‖ = Real.sqrt (‖x‖ * ‖y‖) ∧ ‖y'‖ = Real.sqrt (‖x‖ * ‖y‖) ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W), f x' * h y' = f x * h y := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx], by simp [hx], fun f h => by simp [hx]⟩
  by_cases hy : y = 0
  · exact ⟨0, 0, by simp [hy], by simp [hy], fun f h => by simp [hy]⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set t := Real.sqrt (‖y‖ / ‖x‖) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hy0 hx0)
  have htt : t * t = ‖y‖ / ‖x‖ := Real.mul_self_sqrt (div_nonneg hy0.le hx0.le)
  refine ⟨t • x, t⁻¹ • y, ?_, ?_, fun f h => ?_⟩
  · have e : (t * ‖x‖) * (t * ‖x‖) = ‖x‖ * ‖y‖ := by
      calc (t * ‖x‖) * (t * ‖x‖) = (t * t) * (‖x‖ * ‖x‖) := by ring
        _ = ‖x‖ * ‖y‖ := by rw [htt]; field_simp
    rw [norm_smul, Real.norm_of_nonneg ht0.le, ← e, Real.sqrt_mul_self (by positivity)]
  · have e : (t⁻¹ * ‖y‖) * (t⁻¹ * ‖y‖) = ‖x‖ * ‖y‖ := by
      calc (t⁻¹ * ‖y‖) * (t⁻¹ * ‖y‖) = (‖y‖ * ‖y‖) / (t * t) := by field_simp
        _ = ‖x‖ * ‖y‖ := by rw [htt]; field_simp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← e,
      Real.sqrt_mul_self (by positivity)]
  · simp only [map_smul, smul_eq_mul]
    field_simp

/-- **A finite family of elementary tensors as `𝔼 m ⊗ l`.** -/
theorem exists_avg_eq_sum {ι : Type} [Fintype ι] (x : ι → Z) (y : ι → W) {C : ℝ}
    (hC1 : 1 ≤ C) (hC : ∑ i, ‖x i‖ * ‖y i‖ ≤ C) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (m : Ω → Z) (l : Ω → W),
      (∀ ω, ‖m ω‖ ≤ Real.sqrt (2 * C) ∧ ‖l ω‖ ≤ Real.sqrt (2 * C)) ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        avg (fun ω => f (m ω) * h (l ω)) = ∑ i, f (x i) * h (y i) := by
  classical
  choose x' y' hx' hy' hxy using fun i => exists_balanced (x i) (y i)
  set c : ι → ℝ := fun i => ‖x i‖ * ‖y i‖ with hc_def
  have hc0 : ∀ i, 0 ≤ c i := fun i => by positivity
  set q : ℝ := Fintype.card ι + 1 with hq_def
  have hq : 0 < q := by positivity
  -- block sizes
  let k : Option ι → ℕ := fun o => Option.elim o 1 (fun i => ⌈q * c i⌉₊)
  have hk_some : ∀ i, (k (some i) : ℝ) = ⌈q * c i⌉₊ := fun i => rfl
  let Ω := Σ o : Option ι, Fin (k o)
  have hcard : (Fintype.card Ω : ℝ) = 1 + ∑ i, (⌈q * c i⌉₊ : ℝ) := by
    simp only [Ω, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_option]
    push_cast
    simp [k]
  set N : ℝ := (Fintype.card Ω : ℝ) with hN_def
  have hN1 : 1 ≤ N := by
    rw [hcard]
    have : 0 ≤ ∑ i, (⌈q * c i⌉₊ : ℝ) := sum_nonneg fun i _ => Nat.cast_nonneg _
    linarith
  have hNq : N ≤ q * (C + 1) := by
    rw [hcard]
    have h1 : ∑ i, (⌈q * c i⌉₊ : ℝ) ≤ ∑ i, (q * c i + 1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (by positivity)).le
    rw [sum_add_distrib, ← mul_sum] at h1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
    have h2 : q * ∑ i, c i ≤ q * C := mul_le_mul_of_nonneg_left hC hq.le
    nlinarith
  -- the scalings
  let sc : ι → ℝ := fun i => Real.sqrt (N / ⌈q * c i⌉₊)
  let M : Option ι → Z := fun o => Option.elim o 0 (fun i => sc i • x' i)
  let Lw : Option ι → W := fun o => Option.elim o 0 (fun i => sc i • y' i)
  refine ⟨Ω, inferInstance, ⟨⟨none, ⟨0, Nat.one_pos⟩⟩⟩, fun p => M p.1, fun p => Lw p.1,
    fun p => ?_, fun f h => ?_⟩
  · -- the norm bound
    rcases p with ⟨_ | i, j⟩
    · simp only [M, Lw, Option.elim_none, norm_zero]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    · have hkey : sc i * Real.sqrt (c i) ≤ Real.sqrt (2 * C) := by
        show Real.sqrt (N / ⌈q * c i⌉₊) * Real.sqrt (c i) ≤ _
        rw [← Real.sqrt_mul (div_nonneg (by positivity) (Nat.cast_nonneg _))]
        refine Real.sqrt_le_sqrt ?_
        have hk0 : (0 : ℝ) ≤ ⌈q * c i⌉₊ := Nat.cast_nonneg _
        rcases hk0.eq_or_lt with hk | hk
        · rw [← hk, div_zero, zero_mul]; positivity
        · have hqk : q * c i ≤ ⌈q * c i⌉₊ := Nat.le_ceil _
          rw [div_mul_eq_mul_div, div_le_iff₀ hk]
          have h1 : N * c i * q ≤ N * ⌈q * c i⌉₊ := by
            rw [mul_assoc, mul_comm (c i)]
            exact mul_le_mul_of_nonneg_left hqk (by positivity)
          have h2 : N ≤ 2 * C * q := by nlinarith
          nlinarith
      have hsc : 0 ≤ sc i := Real.sqrt_nonneg _
      simp only [M, Lw, Option.elim_some, norm_smul, Real.norm_of_nonneg hsc, hx' i, hy' i]
      exact ⟨hkey, hkey⟩
  · -- the tensor identity
    rw [avg, Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_option]
    simp only [M, Lw, Option.elim_none, Option.elim_some, map_zero, mul_zero, zero_add,
      smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul]
    have hk0 : (0 : ℝ) ≤ ⌈q * c i⌉₊ := Nat.cast_nonneg _
    rcases hk0.eq_or_lt with hk | hk
    · -- an empty block: the term vanishes
      have hci : c i = 0 := by
        have h1 : q * c i ≤ 0 := by rw [hk]; exact Nat.le_ceil _
        have h2 : 0 ≤ q * c i := by positivity
        have h3 : q * c i = 0 := le_antisymm h1 h2
        exact (mul_eq_zero.1 h3).resolve_left hq.ne'
      have hx0 : x' i = 0 := by
        rw [← norm_eq_zero, hx' i]
        simp [hc_def] at hci
        rcases hci with h | h <;> simp [h]
      rw [← hxy i f h, hx0]
      simp
    · have hsq : sc i * sc i = N / ⌈q * c i⌉₊ :=
        Real.mul_self_sqrt (div_nonneg (by positivity) hk0)
      have hN0 : 0 < N := by linarith
      rw [← hxy i f h]
      calc N⁻¹ * ((⌈q * c i⌉₊ : ℝ) * (sc i * f (x' i) * (sc i * h (y' i))))
          = N⁻¹ * (⌈q * c i⌉₊ : ℝ) * (sc i * sc i) * (f (x' i) * h (y' i)) := by ring
        _ = f (x' i) * h (y' i) := by rw [hsq]; field_simp

/-- **A series of elementary tensors as a finite family** (finite dimensions), at extra cost
`≤ 1`. -/
theorem exists_finite_family [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W] (z : ℕ → Z)
    (w : ℕ → W) (hsum : Summable (fun j => ‖z j‖ * ‖w j‖)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Z) (y : ι → W),
      ∑ i, ‖x i‖ * ‖y i‖ ≤ ∑' j, ‖z j‖ * ‖w j‖ + 1 ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        ∑ i, f (x i) * h (y i) = ∑' j, f (z j) * h (w j) := by
  classical
  -- bases and coordinate functionals
  let bZ := Module.finBasis ℝ Z
  let bW := Module.finBasis ℝ W
  let eZ : Fin (Module.finrank ℝ Z) → StrongDual ℝ Z := fun a =>
    LinearMap.toContinuousLinearMap (bZ.coord a)
  let eW : Fin (Module.finrank ℝ W) → StrongDual ℝ W := fun b =>
    LinearMap.toContinuousLinearMap (bW.coord b)
  have hexpZ : ∀ (f : StrongDual ℝ Z) (u : Z), f u = ∑ a, eZ a u * f (bZ a) := by
    intro f u
    calc f u = f (∑ a, bZ.repr u a • bZ a) := by rw [bZ.sum_repr u]
      _ = ∑ a, eZ a u * f (bZ a) := by
        rw [map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul]
        simp [eZ, Module.Basis.coord_apply]
  have hexpW : ∀ (h : StrongDual ℝ W) (u : W), h u = ∑ b, eW b u * h (bW b) := by
    intro h u
    calc h u = h (∑ b, bW.repr u b • bW b) := by rw [bW.sum_repr u]
      _ = ∑ b, eW b u * h (bW b) := by
        rw [map_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [map_smul, smul_eq_mul]
        simp [eW, Module.Basis.coord_apply]
  set M₀ : ℝ := ∑ a, ∑ b, ‖eZ a‖ * ‖bZ a‖ * (‖eW b‖ * ‖bW b‖) with hM₀_def
  have hM₀ : 0 ≤ M₀ := sum_nonneg fun a _ => sum_nonneg fun b _ => by positivity
  set δ : ℝ := (M₀ + 1)⁻¹ with hδ_def
  have hδ : 0 < δ := by positivity
  have hδM : δ * M₀ ≤ 1 := by
    rw [hδ_def, inv_mul_le_iff₀ (by positivity)]
    linarith
  set F : ℕ → ℝ := fun j => ‖z j‖ * ‖w j‖ with hF_def
  obtain ⟨J, hJ⟩ : ∃ J, ∑' j, F (j + J) < δ :=
    ((tendsto_sum_nat_add F).eventually (gt_mem_nhds hδ)).exists
  have hFJ : Summable (fun j => F (j + J)) := (summable_nat_add_iff J).2 hsum
  -- the coefficients of the tail
  have hsumab : ∀ a b, Summable (fun j => eZ a (z (j + J)) * eW b (w (j + J))) := by
    intro a b
    refine Summable.of_norm_bounded (hFJ.mul_left (‖eZ a‖ * ‖eW b‖)) fun j => ?_
    rw [norm_mul]
    calc ‖eZ a (z (j + J))‖ * ‖eW b (w (j + J))‖
        ≤ (‖eZ a‖ * ‖z (j + J)‖) * (‖eW b‖ * ‖w (j + J)‖) :=
          mul_le_mul ((eZ a).le_opNorm _) ((eW b).le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖eZ a‖ * ‖eW b‖ * F (j + J) := by simp only [F]; ring
  set T : Fin (Module.finrank ℝ Z) → Fin (Module.finrank ℝ W) → ℝ := fun a b =>
    ∑' j, eZ a (z (j + J)) * eW b (w (j + J)) with hT_def
  have hT : ∀ a b, |T a b| ≤ ‖eZ a‖ * ‖eW b‖ * δ := by
    intro a b
    have hb : ∀ j, ‖eZ a (z (j + J)) * eW b (w (j + J))‖ ≤ ‖eZ a‖ * ‖eW b‖ * F (j + J) := by
      intro j
      rw [norm_mul]
      calc ‖eZ a (z (j + J))‖ * ‖eW b (w (j + J))‖
          ≤ (‖eZ a‖ * ‖z (j + J)‖) * (‖eW b‖ * ‖w (j + J)‖) :=
            mul_le_mul ((eZ a).le_opNorm _) ((eW b).le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖eZ a‖ * ‖eW b‖ * F (j + J) := by simp only [F]; ring
    calc |T a b| = ‖T a b‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖eZ a (z (j + J)) * eW b (w (j + J))‖ := norm_tsum_le_tsum_norm (hsumab a b).norm
      _ ≤ ∑' j, ‖eZ a‖ * ‖eW b‖ * F (j + J) :=
          (hsumab a b).norm.tsum_le_tsum hb (hFJ.mul_left _)
      _ = ‖eZ a‖ * ‖eW b‖ * ∑' j, F (j + J) := tsum_mul_left
      _ ≤ ‖eZ a‖ * ‖eW b‖ * δ := mul_le_mul_of_nonneg_left hJ.le (by positivity)
  -- the tail in the bases
  have htail : ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
      ∑' j, f (z (j + J)) * h (w (j + J)) = ∑ a, ∑ b, T a b * (f (bZ a) * h (bW b)) := by
    intro f h
    have e1 : ∀ j, f (z (j + J)) * h (w (j + J)) =
        ∑ a, ∑ b, eZ a (z (j + J)) * eW b (w (j + J)) * (f (bZ a) * h (bW b)) := by
      intro j
      rw [hexpZ f, hexpW h, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    simp_rw [e1]
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (hsumab a b).mul_right _]
    refine sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => (hsumab a b).mul_right _]
    exact sum_congr rfl fun b _ => tsum_mul_right
  -- the finite family: the head and the basis terms
  refine ⟨Fin J ⊕ (Fin (Module.finrank ℝ Z) × Fin (Module.finrank ℝ W)), inferInstance,
    Sum.elim (fun j => z j) (fun ab => T ab.1 ab.2 • bZ ab.1),
    Sum.elim (fun j => w j) (fun ab => bW ab.2), ?_, fun f h => ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ j : Fin J, ‖z j‖ * ‖w j‖ ≤ ∑' j, ‖z j‖ * ‖w j‖ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ‖z j‖ * ‖w j‖)]
      exact hsum.sum_le_tsum _ fun j _ => by positivity
    have h2 : ∑ ab : Fin (Module.finrank ℝ Z) × Fin (Module.finrank ℝ W),
        ‖T ab.1 ab.2 • bZ ab.1‖ * ‖bW ab.2‖ ≤ δ * M₀ := by
      rw [Fintype.sum_prod_type, hM₀_def, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |T a b| * ‖bZ a‖ * ‖bW b‖ ≤ ‖eZ a‖ * ‖eW b‖ * δ * ‖bZ a‖ * ‖bW b‖ := by
            gcongr
            exact hT a b
        _ = δ * (‖eZ a‖ * ‖bZ a‖ * (‖eW b‖ * ‖bW b‖)) := by ring
    linarith
  · have hfh : Summable (fun j => f (z j) * h (w j)) := by
      refine Summable.of_norm_bounded (hsum.mul_left (‖f‖ * ‖h‖)) fun j => ?_
      rw [norm_mul]
      calc ‖f (z j)‖ * ‖h (w j)‖ ≤ (‖f‖ * ‖z j‖) * (‖h‖ * ‖w j‖) :=
            mul_le_mul (f.le_opNorm _) (h.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖f‖ * ‖h‖ * (‖z j‖ * ‖w j‖) := by ring
    rw [Fintype.sum_sum_type, ← hfh.sum_add_tsum_nat_add J, htail, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (z j) * h (w j))]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end NormAttainment.Nuclear.Sim.RegAux
