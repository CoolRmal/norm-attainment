module

public import NormAttainment.Nuclear.Sim.Kashin.Gaussian

/-!
# The net argument for the norm of a matrix (helper for `Sim/Kashin/OpNorm.lean`)

`abs_sum_mul_gApply_le_of_net`: let `T₁ ⊆ S(ℓ₂^Ω)` be a `1/4`-net of the unit sphere of `ℓ₂^Ω`
and `T₂` a `1/4`-net of the unit sphere of `ℓ₂^m`. If `|⟨x₀, Γ y₀⟩| ≤ a` for all `x₀ ∈ T₁`,
`y₀ ∈ T₂`, then `|⟨x, Γ y⟩| ≤ 2a ‖x‖₂ ‖y‖₂` for all `x`, `y`.

*Proof.* Regard `B(x, y) = ⟨x, Γ y⟩` as a continuous bilinear form on
`EuclideanSpace ℝ Ω × EuclideanSpace ℝ (Fin m)` (finite dimension), with norm `M`, so that
`|B(x, y)| ≤ M ‖x‖ ‖y‖`. For unit `x`, `y` pick `x₀ ∈ T₁`, `y₀ ∈ T₂` within `1/4`; then
`B(x, y) = B(x₀, y₀) + B(x - x₀, y) + B(x₀, y - y₀)`, so (as `‖x₀‖ = 1`)
`|B(x, y)| ≤ a + M/4 + M/4`. Taking the supremum over unit `x`, `y`
(`opNorm_le_of_unit_norm`, twice) gives `M ≤ a + M/2`, i.e. `M ≤ 2a`.
-/

@[expose] public section

noncomputable section

open NormAttainment.Nuclear.Sim.Kashin

namespace NormAttainment.Nuclear.Sim.GaussAux

/-- The Euclidean norm of `toLp 2 x` is `(∑ xᵢ²)^{1/2}`. -/
theorem norm_toLp_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- **Net argument for `‖Γ‖`.** Control of `⟨x₀, Γ y₀⟩` on `1/4`-nets of the unit spheres by
`a` gives `|⟨x, Γ y⟩| ≤ 2a ‖x‖₂ ‖y‖₂`. -/
theorem abs_sum_mul_gApply_le_of_net {Ω : Type*} [Fintype Ω] {m : ℕ} (Γ : Ω × Fin m → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (T₁ : Finset (EuclideanSpace ℝ Ω))
    (T₂ : Finset (EuclideanSpace ℝ (Fin m))) (hT₁ : ∀ x ∈ T₁, ‖x‖ = 1)
    (hnet₁ : ∀ x : EuclideanSpace ℝ Ω, ‖x‖ = 1 → ∃ x₀ ∈ T₁, dist x x₀ ≤ 1 / 4)
    (hnet₂ : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 → ∃ y₀ ∈ T₂, dist y y₀ ≤ 1 / 4)
    (hgood : ∀ x ∈ T₁, ∀ y ∈ T₂, |∑ ω, x ω * gApply Γ (WithLp.ofLp y) ω| ≤ a)
    (x : Ω → ℝ) (y : Fin m → ℝ) :
    |∑ ω, x ω * gApply Γ y ω| ≤
      2 * a * Real.sqrt (∑ ω, x ω ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  -- The bilinear form `B(x, y) = ⟨x, Γ y⟩`, as a continuous bilinear map.
  let Bl : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => ∑ ω, x ω * gApply Γ (WithLp.ofLp y) ω)
      (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
      (fun c x y => by simp [mul_assoc, Finset.mul_sum])
      (fun x y y' => by simp [gApply, mul_add, Finset.sum_add_distrib])
      (fun c x y => by
        simp only [gApply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring)
  let Bc : EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Bl)
  have hBc : ∀ x y, Bc x y = ∑ ω, x ω * gApply Γ (WithLp.ofLp y) ω := fun x y => rfl
  set M := ‖Bc‖ with hM_def
  have hM0 : 0 ≤ M := by rw [hM_def]; exact norm_nonneg Bc
  have hunit : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖Bc x y‖ ≤ a + M / 2 := by
    intro x y hx hy
    obtain ⟨x₀, hx₀, hxx₀⟩ := hnet₁ x hx
    obtain ⟨y₀, hy₀, hyy₀⟩ := hnet₂ y hy
    have hsplit : Bc x y = Bc x₀ y₀ + Bc (x - x₀) y + Bc x₀ (y - y₀) := by
      simp only [map_sub, sub_apply]; ring
    have h1 : ‖Bc (x - x₀) y‖ ≤ M / 4 := by
      calc ‖Bc (x - x₀) y‖ ≤ M * ‖x - x₀‖ * ‖y‖ := Bc.le_opNorm₂ _ _
        _ ≤ M * (1 / 4) * 1 := by rw [hy, ← dist_eq_norm]; gcongr
        _ = M / 4 := by ring
    have h2 : ‖Bc x₀ (y - y₀)‖ ≤ M / 4 := by
      calc ‖Bc x₀ (y - y₀)‖ ≤ M * ‖x₀‖ * ‖y - y₀‖ := Bc.le_opNorm₂ _ _
        _ ≤ M * 1 * (1 / 4) := by rw [hT₁ x₀ hx₀, ← dist_eq_norm]; gcongr
        _ = M / 4 := by ring
    have h0 : ‖Bc x₀ y₀‖ ≤ a := by rw [Real.norm_eq_abs, hBc]; exact hgood x₀ hx₀ y₀ hy₀
    calc ‖Bc x y‖ = ‖Bc x₀ y₀ + Bc (x - x₀) y + Bc x₀ (y - y₀)‖ := by rw [hsplit]
      _ ≤ ‖Bc x₀ y₀‖ + ‖Bc (x - x₀) y‖ + ‖Bc x₀ (y - y₀)‖ := norm_add₃_le
      _ ≤ a + M / 4 + M / 4 := by gcongr
      _ = a + M / 2 := by ring
  have hMle : M ≤ a + M / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    exact hunit x y hx hy
  have hM : M ≤ 2 * a := by linarith
  have key := Bc.le_opNorm₂ (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [hBc, Real.norm_eq_abs, norm_toLp_eq, norm_toLp_eq] at key
  calc |∑ ω, x ω * gApply Γ y ω| ≤ M * √(∑ ω, x ω ^ 2) * √(∑ j, y j ^ 2) := key
    _ ≤ 2 * a * √(∑ ω, x ω ^ 2) * √(∑ j, y j ^ 2) := by gcongr

end NormAttainment.Nuclear.Sim.GaussAux
