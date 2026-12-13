module

public import NormAttainment.Nuclear.Mixed
public import NormAttainment.Nuclear.Sim.Khintchine
public import NormAttainment.Nuclear.Sim.DomAux.Basic

/-!
# Lemma `dom`: the bootstrap step `∑ ‖A xᵢ‖ ≤ G L + (√3 / L) G M`

Helper for `sum_norm_le_of_hasG` in `NormAttainment/Nuclear/Sim/Dom.lean` (blueprint
`blueprint/Nuclear.md`, §4.2; draft, proof of Lemma `dom`).

`sum_norm_le_step`: suppose `g(P) ≤ G` (`G ≥ 1`) and `∑ ‖B yᵢ‖ ≤ M` for every contraction
`B : P → ℓ₂ᵐ'` and every list `y` with `sup_{‖p‖ ≤ 1} ∑ |p(yᵢ)| ≤ 1`. Then the same sum for a
contraction `A : P → ℓ₂ᵐ` and such a list `x` is at most `4 G² + (√3 / 4) M`.

*Proof.* The transpose `U : ℓ₂ᵐ → P*`, `U eⱼ = (A ·)ⱼ` (the operator with these columns) has
`U h = ⟨h, A ·⟩`, so `‖U‖ ≤ 1` by Cauchy–Schwarz. `hasRep_dual` gives `a` on the `m`-cube with
`‖a(ε)‖ ≤ G` and `(A y)ⱼ = 𝔼 εⱼ a(ε)(y)`. With the unit vectors `rᵢ = A xᵢ / ‖A xᵢ‖` (or `0`)
and `sᵢ(ε) = ∑ⱼ rᵢⱼ εⱼ`,
`‖A xᵢ‖ = ∑ⱼ rᵢⱼ (A xᵢ)ⱼ = 𝔼 a(ε)(xᵢ) sᵢ(ε)`.
Pointwise `a s ≤ |a| |s| ≤ L |a| + |a| s² / L` for `L > 0` (as `L |s| ≤ L² + s²`), with
`L = 4G`. Then
* `𝔼 ∑ᵢ |a(ε)(xᵢ)| ≤ 𝔼 ‖a(ε)‖ ≤ G` (weak `ℓ₁` bound, scaled to `a(ε)`);
* `𝔼 |a(·)(xᵢ)| sᵢ² ≤ ‖a(·)(xᵢ)‖_{L₂} (𝔼 sᵢ⁴)^{1/2} ≤ √3 ‖a(·)(xᵢ)‖_{L₂}` by Cauchy–Schwarz and
  the fourth moment bound `𝔼 sᵢ⁴ ≤ 3 (∑ⱼ rᵢⱼ²)² ≤ 3` (`avg_sum_mul_rad_pow_four_le`);
* `∑ᵢ ‖a(·)(xᵢ)‖_{L₂} = G ∑ᵢ ‖B xᵢ‖ ≤ G M` for the contraction `B = G⁻¹ l2Map a` into
  `ℓ₂^{2ᵐ}` (`norm_l2Map_apply`).
Altogether `∑ ‖A xᵢ‖ ≤ L G + L⁻¹ √3 G M = 4 G² + (√3 / 4) M`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.DomAux

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `|s| ≤ L + s² / L` for `L > 0`. -/
theorem abs_le_add_sq_div {L : ℝ} (hL : 0 < L) (s : ℝ) : |s| ≤ L + s ^ 2 / L := by
  have h : |s| * L ≤ L * L + s ^ 2 := by
    nlinarith [sq_nonneg (|s| - L), sq_abs s, abs_nonneg s]
  rw [← sub_nonneg]
  have e : L + s ^ 2 / L - |s| = (L * L + s ^ 2 - |s| * L) / L := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) hL.le

/-- Cauchy–Schwarz in `ℓ₂ᵐ`, in coordinates. -/
theorem abs_sum_mul_le_norm_mul_norm {m : ℕ} (h v : EuclideanSpace ℝ (Fin m)) :
    |∑ j, h j * v j| ≤ ‖h‖ * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (∑ j, h j * v j) ^ 2 ≤ (∑ j, h j ^ 2) * ∑ j, v j ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (‖h‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]

/-- **The bootstrap step** in the proof of `M ≤ 8 G²` (Lemma `dom`). -/
theorem sum_norm_le_step [FiniteDimensional ℝ P] {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {M : ℝ}
    (hM : ∀ (m : ℕ) (B : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (k : ℕ) (y : Fin k → P),
      ‖B‖ ≤ 1 → (∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (y i)| ≤ 1) →
        ∑ i, ‖B (y i)‖ ≤ M)
    {m k : ℕ} (A : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (hA : ‖A‖ ≤ 1) (x : Fin k → P)
    (hx : ∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) :
    ∑ i, ‖A (x i)‖ ≤ 4 * G ^ 2 + Real.sqrt 3 / 4 * M := by
  have hG0 : 0 < G := by linarith
  -- the transpose `U : ℓ₂ᵐ → P*`
  set U : EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ P :=
    ofCols (fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).comp A)
    with hUdef
  have hUapp : ∀ h y, U h y = ∑ j, h j * A y j := by
    intro h y
    rw [hUdef, ofCols_apply, _root_.sum_apply]
    simp
  have hU : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [hUapp, Real.norm_eq_abs, one_mul]
    calc |∑ j, h j * A y j| ≤ ‖h‖ * ‖A y‖ := abs_sum_mul_le_norm_mul_norm h (A y)
      _ ≤ ‖h‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg h)
      _ ≤ ‖h‖ * (1 * ‖y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg y))
            (norm_nonneg h)
      _ = ‖h‖ * ‖y‖ := by ring
  -- (rep) for `P*`
  obtain ⟨p, hp, hrep⟩ := hasRep_dual hP m U
  have hpG : ∀ ε, ‖p ε‖ ≤ G := fun ε =>
    (hp ε).trans (by nlinarith [norm_nonneg U])
  have hcoord : ∀ y j, A y j = avg (fun ε => rad j ε * p ε y) := by
    intro y j
    have h1 : U (uvec j) y = avg (fun ε => rad j ε • p ε) y := by rw [hrep j]
    rw [avg_apply] at h1
    rw [hUdef, ofCols_uvec] at h1
    simpa using h1
  -- the norming unit vectors
  set r : Fin k → Fin m → ℝ := fun i j => A (x i) j / ‖A (x i)‖ with hr
  have hr_norm : ∀ i, ‖A (x i)‖ = ∑ j, r i j * A (x i) j := by
    intro i
    have h2 := EuclideanSpace.real_norm_sq_eq (A (x i))
    simp only [hr, div_mul_eq_mul_div, ← sum_div, ← sq]
    rw [← h2]
    rcases eq_or_ne ‖A (x i)‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hr_sq : ∀ i, ∑ j, r i j ^ 2 ≤ 1 := by
    intro i
    simp only [hr, div_pow, ← sum_div]
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact div_self_le_one _
  set s : Fin k → (Fin m → Bool) → ℝ := fun i ε => ∑ j, r i j * rad j ε with hs
  have hA_eq : ∀ i, ‖A (x i)‖ = avg (fun ε => p ε (x i) * s i ε) := by
    intro i
    rw [hr_norm i]
    simp only [hcoord, hs, avg_real, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ε _ => sum_congr rfl fun j _ => ?_
    ring
  -- the pointwise splitting at the level `L = 4G`
  set L : ℝ := 4 * G with hL
  have hL0 : 0 < L := by positivity
  have hpt : ∀ i ε, p ε (x i) * s i ε ≤
      L * |p ε (x i)| + L⁻¹ * (|p ε (x i)| * s i ε ^ 2) := by
    intro i ε
    calc p ε (x i) * s i ε ≤ |p ε (x i)| * |s i ε| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ |p ε (x i)| * (L + s i ε ^ 2 / L) :=
          mul_le_mul_of_nonneg_left (abs_le_add_sq_div hL0 _) (abs_nonneg _)
      _ = L * |p ε (x i)| + L⁻¹ * (|p ε (x i)| * s i ε ^ 2) := by
          rw [div_eq_inv_mul]
          ring
  -- the bounded part
  have hfirst : avg (fun ε => ∑ i, |p ε (x i)|) ≤ G :=
    avg_le_of_le fun ε => (sum_abs_le_mul_norm hx (p ε)).trans (by rw [one_mul]; exact hpG ε)
  -- the tails, by Cauchy–Schwarz and the fourth moment
  have hsecond : ∀ i, avg (fun ε => |p ε (x i)| * s i ε ^ 2) ≤
      Real.sqrt 3 * l2Norm (fun ε => p ε (x i)) := by
    intro i
    have h4 : l2Norm (fun ε => s i ε ^ 2) ≤ Real.sqrt 3 := by
      rw [l2Norm]
      have e : (fun ε => (s i ε ^ 2) ^ 2) = fun ε => (∑ j, r i j * rad j ε) ^ 4 := by
        funext ε
        rw [hs]
        ring
      rw [e]
      calc Real.sqrt (avg fun ε => (∑ j, r i j * rad j ε) ^ 4)
          ≤ Real.sqrt (3 * (∑ j, r i j ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (avg_sum_mul_rad_pow_four_le (r i))
        _ ≤ Real.sqrt 3 := by
            refine Real.sqrt_le_sqrt ?_
            have h0 : 0 ≤ ∑ j, r i j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
            nlinarith [hr_sq i]
    calc avg (fun ε => |p ε (x i)| * s i ε ^ 2)
        ≤ l2Norm (fun ε => |p ε (x i)|) * l2Norm (fun ε => s i ε ^ 2) := avg_mul_le _ _
      _ ≤ l2Norm (fun ε => p ε (x i)) * Real.sqrt 3 := by
          rw [l2Norm_abs]
          exact mul_le_mul_of_nonneg_left h4 (l2Norm_nonneg _)
      _ = Real.sqrt 3 * l2Norm (fun ε => p ε (x i)) := mul_comm _ _
  -- the `L₂` norms, through the contraction `G⁻¹ l2Map p`
  have hthird : ∑ i, l2Norm (fun ε => p ε (x i)) ≤ G * M := by
    set B : P →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (Fin m → Bool))) := G⁻¹ • l2Map p
      with hB
    have hG' : 0 ≤ G⁻¹ := inv_nonneg.2 hG0.le
    have hBn : ‖B‖ ≤ 1 := by
      calc ‖B‖ ≤ ‖G⁻¹‖ * ‖l2Map p‖ := by
            rw [hB]
            exact ContinuousLinearMap.opNorm_smul_le G⁻¹ (l2Map p)
        _ ≤ G⁻¹ * G := by
            rw [Real.norm_of_nonneg hG']
            exact mul_le_mul_of_nonneg_left (norm_l2Map_le hG0.le hpG) hG'
        _ = 1 := inv_mul_cancel₀ hG0.ne'
    have h1 := hM _ B k x hBn hx
    have h2 : ∀ i, ‖B (x i)‖ = G⁻¹ * l2Norm (fun ε => p ε (x i)) := by
      intro i
      rw [hB, smul_apply, norm_smul, norm_l2Map_apply, Real.norm_of_nonneg hG']
    simp only [h2, ← mul_sum] at h1
    rwa [inv_mul_le_iff₀ hG0] at h1
  -- assembling the three estimates
  have hsum2 : ∑ i, avg (fun ε => |p ε (x i)| * s i ε ^ 2) ≤ Real.sqrt 3 * (G * M) :=
    (sum_le_sum fun i _ => hsecond i).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hthird (Real.sqrt_nonneg 3))
  calc ∑ i, ‖A (x i)‖ = ∑ i, avg (fun ε => p ε (x i) * s i ε) := sum_congr rfl fun i _ => hA_eq i
    _ ≤ ∑ i, avg (fun ε => L * |p ε (x i)| + L⁻¹ * (|p ε (x i)| * s i ε ^ 2)) :=
        sum_le_sum fun i _ => avg_mono (hpt i)
    _ = ∑ i, (L * avg (fun ε => |p ε (x i)|) +
          L⁻¹ * avg (fun ε => |p ε (x i)| * s i ε ^ 2)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [avg_add, avg_const_mul, avg_const_mul]
    _ = L * avg (fun ε => ∑ i, |p ε (x i)|) +
          L⁻¹ * ∑ i, avg (fun ε => |p ε (x i)| * s i ε ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, avg_sum]
    _ ≤ L * G + L⁻¹ * (Real.sqrt 3 * (G * M)) := by
        have h1 := mul_le_mul_of_nonneg_left hfirst hL0.le
        have h2 := mul_le_mul_of_nonneg_left hsum2 (inv_nonneg.2 hL0.le)
        linarith
    _ = 4 * G ^ 2 + Real.sqrt 3 / 4 * M := by
        rw [hL]
        field_simp

end NormAttainment.Nuclear.Sim.DomAux
