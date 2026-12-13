module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian
public import NormAttainment.Nuclear.Sim.Kashin.Net

/-!
# Helpers for the Kashin splitting: norms, the operator-norm event, nets in subspaces

Elementary facts used by `Sim/Kashin/Range.lean`, `Sim/Kashin/Kernel.lean` and
`Sim/Kashin.lean`.

* Unnormalized norms: `‖v‖₁ = ∑ |v ω|` and `‖v‖₂ = (∑ v ω²)^{1/2}`, with
  `l1Norm v = N⁻¹ ‖v‖₁`, `l2Norm v = N^{-1/2} ‖v‖₂` (`N = |Ω|`), the triangle inequalities and
  `‖v‖₁ ≤ √N ‖v‖₂` (Cauchy–Schwarz). The Euclidean norm of `WithLp.toLp 2 v` is `‖v‖₂`.
* The operator-norm event: `OpNormLe R Γ` gives `‖Γ y‖₂ ≤ R √N ‖y‖₂` and
  `‖Γᵀ x‖₂ ≤ R √N ‖x‖₂` (take `x = Γ y`, resp. `y = Γᵀ x`, in the bilinear form, and cancel
  `‖Γ y‖₂`; the identity `⟨x, Γ y⟩ = ⟨Γᵀ x, y⟩` is a change of the order of summation).
* Linearity and measurability of `Γ ↦ Γ y` and `Γ ↦ Γᵀ u`.
* Nets inside a subspace `V` of a finite-dimensional normed space: apply `exists_finset_net` in
  the normed space `V` and push the net forward along the inclusion.
* Two exponent bookkeeping lemmas for the union bounds: if `4m ≤ N`, `a b⁴ ≤ 1/16` and
  `b ≤ 1/2`, then `aᵐ bᴺ = (a b⁴)ᵐ b^{N - 4m} ≤ 2^{-N}`; if `2ps ≤ N ≤ pm`, `q ≤ 4^{-p}` and
  `B q² ≤ 16^{-p}`, then `Bˢ qᵐ = (B q²)ˢ q^{m - 2s} ≤ 4^{-pm} ≤ 4^{-N}`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim.KashinAux

open NormAttainment.Nuclear.Sim NormAttainment.Nuclear.Sim.Kashin

section Norms

variable {Ω : Type*} [Fintype Ω]

theorem l1Norm_eq (v : Ω → ℝ) : l1Norm v = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, |v ω| := by
  simp only [l1Norm, avg, smul_eq_mul]

theorem l2Norm_eq (v : Ω → ℝ) :
    l2Norm v = Real.sqrt (∑ ω, v ω ^ 2) / Real.sqrt (Fintype.card Ω) := by
  simp only [l2Norm, avg, smul_eq_mul]
  rw [Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _)), Real.sqrt_inv, div_eq_inv_mul]

theorem l1Norm_nonneg (v : Ω → ℝ) : 0 ≤ l1Norm v := by
  rw [l1Norm_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem l2Norm_nonneg (v : Ω → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _

/-- The Euclidean norm of `v`, seen in `EuclideanSpace ℝ Ω`, is `(∑ v ω²)^{1/2}`. -/
theorem norm_toLp_two (v : Ω → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ Ω)‖ = Real.sqrt (∑ ω, v ω ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_eq_sqrt_sum (x : EuclideanSpace ℝ Ω) : ‖x‖ = Real.sqrt (∑ ω, x ω ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem l2Norm_eq_norm (v : Ω → ℝ) :
    l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ Ω)‖ / Real.sqrt (Fintype.card Ω) := by
  rw [l2Norm_eq, norm_toLp_two]

/-- Triangle inequality for `∑ |·|`. -/
theorem sum_abs_sub_le (a b c : Ω → ℝ) :
    ∑ ω, |a ω - c ω| ≤ ∑ ω, |a ω - b ω| + ∑ ω, |b ω - c ω| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => abs_sub_le _ _ _

/-- Cauchy–Schwarz: `∑ |v| ≤ √N (∑ v²)^{1/2}`. -/
theorem sum_abs_le_sqrt_card_mul (v : Ω → ℝ) :
    ∑ ω, |v ω| ≤ Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, v ω ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun ω => |v ω|)
  simpa [sq_abs] using h

/-- `l1Norm ≤ l2Norm` (normalized norms). -/
theorem l1Norm_le_l2Norm (v : Ω → ℝ) : l1Norm v ≤ l2Norm v := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [l1Norm_eq, h]; simp [l2Norm_nonneg]
  rw [l1Norm_eq, l2Norm_eq]
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast h
  have hs : 0 < Real.sqrt (Fintype.card Ω) := Real.sqrt_pos.2 hN
  have := sum_abs_le_sqrt_card_mul v
  rw [le_div_iff₀ hs]
  calc ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω, |v ω|) * Real.sqrt (Fintype.card Ω)
      ≤ (Fintype.card Ω : ℝ)⁻¹ *
          (Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, v ω ^ 2)) * Real.sqrt (Fintype.card Ω) := by
        gcongr
    _ = Real.sqrt (∑ ω, v ω ^ 2) := by
        have h2 : Real.sqrt (Fintype.card Ω) * Real.sqrt (Fintype.card Ω) = Fintype.card Ω :=
          Real.mul_self_sqrt hN.le
        field_simp
        linear_combination (Real.sqrt (∑ ω, v ω ^ 2)) * h2

theorem l1Norm_sub_le (a b c : Ω → ℝ) : l1Norm (a - c) ≤ l1Norm (a - b) + l1Norm (b - c) := by
  simp only [l1Norm_eq, Pi.sub_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sum_abs_sub_le a b c) (by positivity)

theorem l1Norm_add_le (a b : Ω → ℝ) : l1Norm (a + b) ≤ l1Norm a + l1Norm b := by
  simpa using l1Norm_sub_le a 0 (-b)

theorem l1Norm_neg (a : Ω → ℝ) : l1Norm (-a) = l1Norm a := by
  simp [l1Norm_eq]

theorem l1Norm_smul (c : ℝ) (a : Ω → ℝ) : l1Norm (c • a) = |c| * l1Norm a := by
  simp only [l1Norm_eq, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  ring

theorem l2Norm_add_le (a b : Ω → ℝ) : l2Norm (a + b) ≤ l2Norm a + l2Norm b := by
  simp only [l2Norm_eq_norm, ← add_div]
  gcongr
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2Norm_smul (c : ℝ) (a : Ω → ℝ) : l2Norm (c • a) = |c| * l2Norm a := by
  simp only [l2Norm_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc]

theorem l2Norm_neg (a : Ω → ℝ) : l2Norm (-a) = l2Norm a := by
  simpa using l2Norm_smul (-1) a

end Norms

section Gauss

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

omit [Fintype Ω] in
theorem gApply_sub (Γ : Ω × Fin m → ℝ) (y y' : Fin m → ℝ) :
    gApply Γ (y - y') = gApply Γ y - gApply Γ y' := by
  ext ω; simp [gApply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype Ω] in
theorem gApply_smul (Γ : Ω × Fin m → ℝ) (c : ℝ) (y : Fin m → ℝ) :
    gApply Γ (c • y) = c • gApply Γ y := by
  ext ω; simp [gApply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem gApplyT_sub (Γ : Ω × Fin m → ℝ) (u u' : Ω → ℝ) :
    gApplyT Γ (u - u') = gApplyT Γ u - gApplyT Γ u' := by
  ext j; simp [gApplyT, mul_sub, Finset.sum_sub_distrib]

theorem gApplyT_smul (Γ : Ω × Fin m → ℝ) (c : ℝ) (u : Ω → ℝ) :
    gApplyT Γ (c • u) = c • gApplyT Γ u := by
  ext j; simp [gApplyT, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨x, Γ y⟩ = ⟨Γᵀ x, y⟩`. -/
theorem sum_mul_gApply (Γ : Ω × Fin m → ℝ) (x : Ω → ℝ) (y : Fin m → ℝ) :
    ∑ ω, x ω * gApply Γ y ω = ∑ j, gApplyT Γ x j * y j := by
  simp only [gApply, gApplyT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Ω] in
theorem measurable_gApply (y : Fin m → ℝ) :
    Measurable fun Γ : Ω × Fin m → ℝ => gApply Γ y := by
  unfold gApply; fun_prop

theorem measurable_gApplyT (u : Ω → ℝ) :
    Measurable fun Γ : Ω × Fin m → ℝ => gApplyT Γ u := by
  unfold gApplyT; fun_prop

/-- If `0 ≤ s ≤ a √s` with `a ≥ 0`, then `√s ≤ a`. -/
theorem sqrt_le_of_le_mul_sqrt {s a : ℝ} (ha : 0 ≤ a) (h : s ≤ a * Real.sqrt s) :
    Real.sqrt s ≤ a := by
  rcases (Real.sqrt_nonneg s).eq_or_lt with h0 | h0
  · rw [← h0]; exact ha
  · have hs : 0 ≤ s := by
      by_contra hs
      rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 hs).le] at h0
      exact lt_irrefl _ h0
    have : Real.sqrt s * Real.sqrt s ≤ a * Real.sqrt s := by
      rw [Real.mul_self_sqrt hs]; exact h
    exact le_of_mul_le_mul_right this h0

/-- On the event `OpNormLe R Γ`: `‖Γ y‖₂ ≤ R √N ‖y‖₂`. -/
theorem sqrt_sum_gApply_sq_le {R : ℝ} (hR : 0 ≤ R) {Γ : Ω × Fin m → ℝ} (hΓ : OpNormLe R Γ)
    (y : Fin m → ℝ) :
    Real.sqrt (∑ ω, gApply Γ y ω ^ 2) ≤
      R * Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ j, y j ^ 2) := by
  have h := hΓ (gApply Γ y) y
  have hs : ∑ ω, gApply Γ y ω * gApply Γ y ω = ∑ ω, gApply Γ y ω ^ 2 := by
    simp only [sq]
  rw [hs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  apply sqrt_le_of_le_mul_sqrt (by positivity)
  calc ∑ ω, gApply Γ y ω ^ 2
      ≤ R * Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, gApply Γ y ω ^ 2) *
          Real.sqrt (∑ j, y j ^ 2) := h
    _ = _ := by ring

/-- On the event `OpNormLe R Γ`: `‖Γᵀ x‖₂ ≤ R √N ‖x‖₂`. -/
theorem sqrt_sum_gApplyT_sq_le {R : ℝ} (hR : 0 ≤ R) {Γ : Ω × Fin m → ℝ} (hΓ : OpNormLe R Γ)
    (x : Ω → ℝ) :
    Real.sqrt (∑ j, gApplyT Γ x j ^ 2) ≤
      R * Real.sqrt (Fintype.card Ω) * Real.sqrt (∑ ω, x ω ^ 2) := by
  have h := hΓ x (gApplyT Γ x)
  rw [sum_mul_gApply] at h
  have hs : ∑ j, gApplyT Γ x j * gApplyT Γ x j = ∑ j, gApplyT Γ x j ^ 2 := by
    simp only [sq]
  rw [hs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact sqrt_le_of_le_mul_sqrt (by positivity) h

end Gauss

section Net

/-- **Nets inside a subspace.** A subset `A` of a subspace `V` of a finite-dimensional normed
space, inside the ball of radius `ρ`, has a `δ`-net `T ⊆ A` of at most `(1 + 2ρ/δ)^{dim V}`
points (`exists_finset_net` in the normed space `V`, pushed forward along the inclusion). -/
theorem exists_finset_net_submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (V : Submodule ℝ X) {A : Set X} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hAV : A ⊆ V) (hA : A ⊆ Metric.closedBall 0 ρ) :
    ∃ T : Finset X, (↑T : Set X) ⊆ A ∧ (T.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ Module.finrank ℝ V ∧
      ∀ a ∈ A, ∃ t ∈ T, dist a t ≤ δ := by
  obtain ⟨T, hTA, hTcard, hTnet⟩ := exists_finset_net (X := V) (A := Subtype.val ⁻¹' A) hρ hδ
    (fun x hx => by
      have := hA hx
      simpa [Metric.mem_closedBall, dist_zero_right] using this)
  refine ⟨T.map (Function.Embedding.subtype _), ?_, by simpa using hTcard, ?_⟩
  · intro x hx
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hTA ht
  · intro a ha
    obtain ⟨t, ht, hd⟩ := hTnet ⟨a, hAV ha⟩ ha
    exact ⟨t, Finset.mem_map_of_mem _ ht, by simpa [Subtype.dist_eq] using hd⟩

end Net

section Numeric

/-- `aᵐ bᴺ ≤ 2^{-N}` if `4m ≤ N`, `a b⁴ ≤ 1/16` and `0 ≤ b ≤ 1/2`. -/
theorem pow_mul_pow_le_half_pow {a b : ℝ} {m N : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb2 : b ≤ 1 / 2) (hab : a * b ^ 4 ≤ 1 / 16) (hmN : 4 * m ≤ N) :
    a ^ m * b ^ N ≤ (1 / 2) ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmN
  calc a ^ m * b ^ (4 * m + j) = (a * b ^ 4) ^ m * b ^ j := by ring
    _ ≤ (1 / 16) ^ m * (1 / 2) ^ j := by gcongr
    _ = (1 / 2) ^ (4 * m + j) := by rw [pow_add, pow_mul]; norm_num

/-- `Bˢ qᵐ ≤ 4^{-N}` if `2ps ≤ N ≤ pm`, `0 ≤ q ≤ 4^{-p}` and `B q² ≤ 16^{-p}`. -/
theorem pow_mul_pow_le_quarter_pow {B q : ℝ} {p s m N : ℕ} (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hq4 : q ≤ (1 / 4) ^ p) (hBq : B * q ^ 2 ≤ (1 / 16) ^ p) (hp : 0 < p)
    (hs : 2 * p * s ≤ N) (hN : N ≤ p * m) :
    B ^ s * q ^ m ≤ (1 / 4) ^ N := by
  have h2s : 2 * s ≤ m := by
    have : p * (2 * s) ≤ p * m := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2s
  calc B ^ s * q ^ (2 * s + j) = (B * q ^ 2) ^ s * q ^ j := by ring
    _ ≤ ((1 / 16) ^ p) ^ s * ((1 / 4) ^ p) ^ j := by gcongr
    _ = (1 / 4) ^ (p * (2 * s + j)) := by
        rw [← pow_mul, ← pow_mul, mul_add, pow_add, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
          ← pow_mul]
        ring_nf
    _ ≤ (1 / 4) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN

end Numeric

end NormAttainment.Nuclear.Sim.KashinAux
