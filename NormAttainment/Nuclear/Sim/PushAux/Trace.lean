module

public import NormAttainment.Nuclear.Sim.Basic

/-!
# Bilinear forms on `ℝ^Ω` and orthogonal decompositions (helpers for `Sim/Trace.lean`)

Write `⟪f, g⟫ = ∑_ω f(ω) g(ω)` and `δ_a = Pi.single a 1`.

* `bilin_eq_sum`, `sum_bilin_eq`: a bilinear form is determined by its values on the point
  masses, `β(f, g) = ∑_{a,b} f(a) g(b) β(δ_a, δ_b)`, hence
  `∑_k β(X_k, Y_k) = ∑_{a,b} (∑_k X_k(a) Y_k(b)) β(δ_a, δ_b)`.
* `kernel_symm`: if `δ_ω = X_ω + Y_ω + Z_ω` with `X_ω ∈ V`, `Y_ω ∈ W`, `Z_ω ∈ U` and `V ⊥ W`,
  `V ⊥ U`, then `X_ω(a) = ⟪δ_a, X_ω⟫ = ⟪X_a, X_ω⟫`, which is symmetric in `a, ω`
  (`X` is the kernel of the orthogonal projection onto `V`).
* `sum_bilin_eq_zero`: for two such symmetric kernels with values in orthogonal subspaces,
  `∑_ω β(X_ω, Y_ω) = ∑_{a,b} ⟪X_a, Y_b⟫ β(δ_a, δ_b) = 0`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Sim.PushAux

variable {Ω : Type*} [Fintype Ω]

theorem orth_symm {A B : Submodule ℝ (Ω → ℝ)} (h : Orth A B) : Orth B A := fun f hf g hg => by
  rw [← h g hg f hf]
  exact Finset.sum_congr rfl fun ω _ => mul_comm _ _

variable [DecidableEq Ω]

theorem sum_single_mul (f : Ω → ℝ) (a : Ω) : ∑ x, (Pi.single a 1 : Ω → ℝ) x * f x = f a := by
  simp [Pi.single_apply]

/-- Expansion of a bilinear form in the point masses. -/
theorem bilin_eq_sum (β : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : Ω → ℝ) :
    β f g = ∑ a, ∑ b, f a * g b * β (Pi.single a 1) (Pi.single b 1) := by
  conv_lhs => rw [pi_eq_sum_univ' f, pi_eq_sum_univ' g]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Sum of a bilinear form along two families, in the point masses. -/
theorem sum_bilin_eq {ι : Type*} [Fintype ι] (β : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X Y : ι → Ω → ℝ) : ∑ k, β (X k) (Y k) =
      ∑ a, ∑ b, (∑ k, X k a * Y k b) * β (Pi.single a 1) (Pi.single b 1) := by
  calc ∑ k, β (X k) (Y k)
      = ∑ k, ∑ a, ∑ b, X k a * Y k b * β (Pi.single a 1) (Pi.single b 1) :=
        Finset.sum_congr rfl fun k _ => bilin_eq_sum β (X k) (Y k)
    _ = ∑ a, ∑ k, ∑ b, X k a * Y k b * β (Pi.single a 1) (Pi.single b 1) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ k, X k a * Y k b * β (Pi.single a 1) (Pi.single b 1) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

/-- The components of the point masses along an orthogonal decomposition form symmetric
kernels. -/
theorem kernel_symm {V W U : Submodule ℝ (Ω → ℝ)} (hVW : Orth V W) (hVU : Orth V U)
    {X Y Z : Ω → Ω → ℝ} (hX : ∀ ω, X ω ∈ V) (hY : ∀ ω, Y ω ∈ W) (hZ : ∀ ω, Z ω ∈ U)
    (hdec : ∀ ω, X ω + Y ω + Z ω = Pi.single ω 1) (ω a : Ω) : X ω a = X a ω := by
  have key : ∀ ω a, X ω a = ∑ x, X a x * X ω x := by
    intro ω a
    rw [← sum_single_mul (X ω) a, ← hdec a]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [orth_symm hVW (Y a) (hY a) (X ω) (hX ω), orth_symm hVU (Z a) (hZ a) (X ω) (hX ω)]
    ring
  rw [key, key a ω]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- A bilinear form summed along two symmetric kernels with values in orthogonal subspaces
vanishes. -/
theorem sum_bilin_eq_zero {V W : Submodule ℝ (Ω → ℝ)} (hVW : Orth V W)
    (β : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ) {X Y : Ω → Ω → ℝ} (hX : ∀ ω, X ω ∈ V)
    (hY : ∀ ω, Y ω ∈ W) (hXs : ∀ ω a, X ω a = X a ω) (hYs : ∀ ω a, Y ω a = Y a ω) :
    ∑ ω, β (X ω) (Y ω) = 0 := by
  rw [sum_bilin_eq]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have : ∑ ω, X ω a * Y ω b = 0 := by
    rw [← hVW _ (hX a) _ (hY b)]
    exact Finset.sum_congr rfl fun ω _ => by rw [hXs ω a, hYs ω b]
  rw [this, zero_mul]

end NormAttainment.Nuclear.Sim.PushAux
