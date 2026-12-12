module

public import NormAttainment.Nuclear.Defs

/-!
# Consequences of the free summands

Blueprint `blueprint/Nuclear.md`, §8 and §10. The maps `J m : ℓ₂ᵐ → X` onto the coordinate signs
of the free summands `L₁({±1}ᵐ)` give biorthogonal systems whose projections have norm
`≤ √3 √m` (extend the coordinate functionals of `ran J m`, of norm `≤ √3`, by Hahn–Banach), and,
taking `J (m+1) e₀` from successive rounds, an isometric copy of `ℓ₁`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bad projections from the free summands. -/
theorem hasBadProjections_of_free {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ m h, ‖h‖ / Real.sqrt 3 ≤ ‖J m h‖ ∧ ‖J m h‖ ≤ ‖h‖) :
    HasBadProjections ℝ X (Real.sqrt 3) := by
  intro m
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hlow : ∀ h, ‖h‖ ≤ Real.sqrt 3 * ‖J m h‖ := fun h => by
    have := (hJ m h).1
    rw [div_le_iff₀ hs3] at this
    linarith
  have hinj : Function.Injective (J m) := by
    intro a b hab
    have h1 := hlow (a - b)
    rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  set R := LinearMap.range (J m : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X)
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] R :=
    LinearEquiv.ofInjective (J m : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] X) hinj
  have he : ∀ h, ((e h : R) : X) = J m h := fun h => rfl
  have : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range _
  let φ : Fin m → StrongDual ℝ R := fun i =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap ∘ₗ
        e.symm.toLinearMap)
  have hφ : ∀ i h, φ i (e h) = h i := by
    intro i h; simp [φ]
  have hφn : ∀ i, ‖φ i‖ ≤ Real.sqrt 3 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ hs3.le fun r => ?_
    obtain ⟨h, rfl⟩ := e.surjective r
    rw [hφ]
    have h1 : ‖h i‖ ≤ ‖h‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun j => ‖h j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
    have h2 : ‖(e h : X)‖ = ‖e h‖ := rfl
    rw [← h2, he]
    exact h1.trans (hlow h)
  choose g hg hgn using fun i => exists_extension_norm_eq R (φ i)
  refine ⟨g, fun i => J m (uvec i), fun i j => ?_, fun x => ?_⟩
  · have h1 : g i (J m (uvec j)) = φ i (e (uvec j)) := hg i (e (uvec j))
    rw [h1, hφ]
    simp [uvec]
  · have hgx : ∀ i, ‖g i x‖ ≤ Real.sqrt 3 * ‖x‖ := fun i =>
      ((g i).le_opNorm x).trans (by rw [hgn i]; gcongr; exact hφn i)
    set w : EuclideanSpace ℝ (Fin m) := ∑ i, g i x • uvec i
    have hw : ∀ j, w j = g j x := by
      intro j; simp [w, uvec, Pi.single_apply]
    have hsum : ∑ i, g i x • J m (uvec i) = J m w := by simp [w, map_sum, map_smul]
    rw [hsum]
    refine ((hJ m w).2).trans ?_
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ j, ‖w j‖ ^ 2) ≤ Real.sqrt (∑ _j : Fin m, (Real.sqrt 3 * ‖x‖) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
          rw [hw]
          exact pow_le_pow_left₀ (norm_nonneg _) (hgx j) 2
      _ = Real.sqrt 3 * Real.sqrt m * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
          ring

/-- An isometric copy of `ℓ₁` from one unit vector of each free summand. -/
theorem nonempty_l1_of_free [CompleteSpace X] {E : ℕ → Submodule ℝ X} (hmono : Monotone E)
    {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X} (hmem : ∀ m h, J m h ∈ E (m + 1))
    (hsum : ∀ m, ∀ x ∈ E m, ∀ h, ‖x + J m h‖ = ‖x‖ + ‖J m h‖)
    (hunit : ∀ m (hm : 0 < m), ‖J m (uvec ⟨0, hm⟩)‖ = 1) :
    Nonempty (lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) := by
  set u : ℕ → X := fun k => J (k + 1) (uvec ⟨0, Nat.succ_pos k⟩) with hu
  have hu1 : ∀ k, ‖u k‖ = 1 := fun k => hunit (k + 1) (Nat.succ_pos k)
  have humem : ∀ k, u k ∈ E (k + 2) := fun k => hmem (k + 1) _
  have hfin : ∀ (t : ℕ → ℝ) (n : ℕ), (∑ k ∈ Finset.range n, t k • u k) ∈ E (n + 1) ∧
      ‖∑ k ∈ Finset.range n, t k • u k‖ = ∑ k ∈ Finset.range n, |t k| := by
    intro t n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hmem_n, hnorm_n⟩ := ih
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : t n • u n = J (n + 1) (t n • uvec ⟨0, Nat.succ_pos n⟩) := by
        simp [hu, map_smul]
      refine ⟨(E (n + 1 + 1)).add_mem (hmono (by omega) hmem_n)
        ((E (n + 1 + 1)).smul_mem _ (humem n)), ?_⟩
      rw [h1, hsum (n + 1) _ hmem_n, hnorm_n, ← h1, norm_smul, hu1, Real.norm_eq_abs, mul_one]
  have hsumm : ∀ a : lp (fun _ : ℕ => ℝ) 1, Summable (fun k => ‖a k‖) := by
    intro a
    have := (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
    simpa using this
  have hnorm_lp : ∀ a : lp (fun _ : ℕ => ℝ) 1, ‖a‖ = ∑' k, ‖a k‖ := by
    intro a
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp
  have hsx : ∀ a : lp (fun _ : ℕ => ℝ) 1, Summable (fun k => a k • u k) := fun a =>
    Summable.of_norm_bounded (hsumm a) (fun k => by rw [norm_smul, hu1, mul_one])
  let T : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] X :=
    { toFun := fun a => ∑' k, a k • u k
      map_add' := fun a b => by
        rw [← (hsx a).tsum_add (hsx b)]
        exact tsum_congr fun k => by simp [add_smul]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← (hsx a).tsum_const_smul c]
        exact tsum_congr fun k => by simp [smul_smul] }
  have hT : ∀ a, ‖T a‖ = ‖a‖ := by
    intro a
    have hs : HasSum (fun k => a k • u k) (T a) := (hsx a).hasSum
    have h1 : Tendsto (fun n => ‖∑ k ∈ Finset.range n, a k • u k‖) atTop (𝓝 ‖T a‖) :=
      hs.tendsto_sum_nat.norm
    have h2 : Tendsto (fun n => ∑ k ∈ Finset.range n, ‖a k‖) atTop (𝓝 (∑' k, ‖a k‖)) :=
      (hsumm a).hasSum.tendsto_sum_nat
    rw [hnorm_lp]
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    rw [(hfin (fun k => a k) n).2]
    simp [Real.norm_eq_abs]
  exact ⟨{ T with norm_map' := hT }⟩

end NormAttainment.Nuclear
