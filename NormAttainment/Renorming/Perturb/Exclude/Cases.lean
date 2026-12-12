module

public import NormAttainment.Renorming.Perturb.Exclude.Arith
public import NormAttainment.Renorming.Perturb.Exclude.Lift

/-!
# Estimates of `G_{ℓ'} (T Y_ℓ)` in the cases of the exclusion

Blueprint `blueprint/Perturb.md`, §11.4–§11.7. For valid lifts `ℓ = (n, m, k, j, σ)` and
`ℓ' = (n', m', k', j', σ')` and `T = c • 1 + K` with `‖c‖ ≤ 1` and `‖T‖_N ≤ τ`:

* `norm_Y_sub_le` (case (a), §11.4): `Y_ℓ` lies within `(1 + δ) (r + 3 √γ) + δ` of
  `x_n + u_{n,k}`, a vector depending only on the region and the residual;
* `norm_G_T_Y_le_of_lt` (case (b), §11.5, primal side later, `n' < n`): replace `Y_ℓ` by its
  head; the residual `u_{n,k}` is almost annihilated by `G_{ℓ'}` (R2), (R3);
* `norm_G_T_Y_le_of_gt` (case (b'), dual side later, `n < n'`): `v_{n',k'}` almost annihilates
  `Y_ℓ` (R2), (R3);
* `norm_G_T_Y_le_of_ne`, `norm_G_T_Y_le_of_pos`, `norm_G_T_Y_le_of_eq` (case (c), §11.7, same
  region): the comparison `Families.compare`, with `‖1 - t‖ ≤ γ` for `k ≠ k'`, with `t ∈ [γ, 2γ]`
  and the gain at the representative with the larger scale factor for `k = k'`, `ℓ ≠ ℓ'`, and
  with `t = 0` for `ℓ = ℓ'`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

namespace Exclusion

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η) {θ s δ γ κ ξ : ℝ}

/-! ### Case (a): a fixed region and residual -/

/-- `N (Y_ℓ - (x_n + u_{n,k})) ≤ (1 + δ) (r + 3 √γ) + δ`. -/
theorem norm_Y_sub_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ := by
  have hδ := hC.δ_pos.le
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  set A := Param.A N δ (P.rep ℓ.n ℓ.m) with hAdef
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have heq : F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) =
      (A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
        ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j +
          ((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) := by
    simp only [Families.Y, ← hAdef]
    push_cast
    simp only [smul_add, smul_sub, sub_smul, one_smul, mul_smul]
    abel
  rw [heq]
  have h1 : N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) ≤ (1 + δ) * r := by
    rw [N.apply_ofReal_smul hA0]
    exact mul_le_mul hA.2 (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by linarith)
  have h2 : N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) ≤
      (1 + δ) * (3 * Real.sqrt γ) := by
    rw [map_smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA0, norm_sgn]
    have := F.norm_e _ _ _ hℓ.2.2
    have hs := Real.sqrt_nonneg γ
    calc A * Real.sqrt γ * N (F.e ℓ.n ℓ.m ℓ.j) ≤ (1 + δ) * Real.sqrt γ * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA.2 hs) this (N.nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ δ := by
    rw [N.apply_ofReal_smul (by linarith)]
    have := F.norm_base_add_u _ _ hk
    calc (A - 1) * N ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) ≤ δ * 1 :=
          mul_le_mul (by linarith) this (N.nonneg _) hδ
      _ = δ := mul_one δ
  calc _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
          ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := map_add_le_add N _ _
    _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) +
          N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := by
          gcongr
          exact map_add_le_add N _ _
    _ ≤ _ := by linarith

/-! ### Case (b): distinct regions -/

/-- Case (b), primal side later: `G_{ℓ'} (T Y_ℓ)` for `n' < n`. -/
theorem norm_G_T_Y_le_of_lt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hlt : ℓ'.n < ℓ.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
        (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
          3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * τ)) +
      (1 + δ) * ((1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set g := F.G δ γ ℓ' with hgdef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hg : N.dual g ≤ 1 + 11 / 10 * δ := F.dual_G_le hC hℓ'
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood := P.rep_good _ _ hℓ.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  -- the expansion of `Y_ℓ`
  have h0 := norm_apply_Y_le F hδ γ ℓ (g.comp T)
  simp only [ContinuousLinearMap.comp_apply] at h0
  -- the head
  have h1 : ‖g (T (P.rep ℓ.n ℓ.m).x)‖ ≤ (1 + 11 / 10 * δ) * τ * (1 - ρ) := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (P.rep ℓ.n ℓ.m).x ≤ τ * (1 - ρ) :=
      mul_le_mul hT hgood.2.1 (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * (1 - ρ)) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  -- the code
  have h3 : ‖g (T (F.e ℓ.n ℓ.m ℓ.j))‖ ≤ (1 + 11 / 10 * δ) * τ * 3 := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (F.e ℓ.n ℓ.m ℓ.j) ≤ τ * 3 :=
      mul_le_mul hT (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * 3) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  -- the residual
  have h2 : ‖g (T (F.u ℓ.n ℓ.k))‖ ≤
      ‖g (F.u ℓ.n ℓ.k)‖ + (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k)) := by
    refine (norm_apply_T_le hc K g _).trans (add_le_add le_rfl ?_)
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right hg (N.nonneg _))
  have h4 : ‖g (F.u ℓ.n ℓ.k)‖ ≤ (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) := by
    refine (norm_G_apply_le F hδ γ ℓ' _).trans ?_
    have hf : ‖(P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k)‖ ≤ η + 2 * r := by
      have e1 : (P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k) = (P.base ℓ'.n).f (F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) (F.u ℓ.n ℓ.k) := by simp
      rw [e1]
      have i1 := F.base_f_u ℓ.n ℓ.k hk ℓ'.n hlt.le
      have i2 := N.norm_apply_le_dual_mul ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f)
        (F.u ℓ.n ℓ.k)
      have i5 : N.dual ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) * N (F.u ℓ.n ℓ.k) ≤ r * 2 :=
        mul_le_mul (dual_rep_f_sub_lt hℓ'.1).le (norm_u_le F hk) (N.nonneg _) hC.r_pos.le
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hv : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he' : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) (norm_u_le F hk) (N.nonneg _) (by norm_num)
      linarith
    have i6 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ 2 / ρ * η :=
      mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) hv (norm_nonneg _) (by positivity)
    have i7 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤
        Real.sqrt γ * 2 * 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) he'
        (norm_nonneg _) (by positivity)
    exact mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
  have i8 := mul_le_mul_of_nonneg_left h3 hsq
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
          ((1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) +
          Real.sqrt γ * ((1 + 11 / 10 * δ) * τ * 3)) :=
        mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

/-- Case (b'), dual side later: `G_{ℓ'} (T Y_ℓ)` for `n < n'`. -/
theorem norm_G_T_Y_le_of_gt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hgt : ℓ.n < ℓ'.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
        2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
          6 * Real.sqrt γ * (τ * (1 + 11 / 10 * δ))) +
      (1 + δ) * (2 / ρ * ((1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set y := F.Y δ γ ℓ with hydef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood' := P.rep_good _ _ hℓ'.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  have hy : N y ≤ 1 + 11 / 10 * δ := F.norm_Y_le hC hℓ
  have hTy : N (T y) ≤ τ * (1 + 11 / 10 * δ) :=
    (N.le_opNorm T y).trans (mul_le_mul hT hy (N.nonneg _) hτ)
  have h0 := norm_G_apply_le F hδ γ ℓ' (T y)
  -- the head
  have h1 : ‖(P.rep ℓ'.n ℓ'.m).f (T y)‖ ≤ (1 - ρ) * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul hgood'.2.2.1 hTy (N.nonneg _) (by linarith [ρ_le_eighth hC]))
  -- the residual functional
  have h2 : ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      ‖F.v ℓ'.n ℓ'.k y‖ + (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K) := by
    refine (norm_apply_T_le hc K _ y).trans (add_le_add le_rfl ?_)
    have := N.norm_apply_le_dual_mul ((F.v ℓ'.n ℓ'.k).comp K) y
    simp only [ContinuousLinearMap.comp_apply] at this
    calc _ ≤ _ := this
      _ ≤ N.dual ((F.v ℓ'.n ℓ'.k).comp K) * (1 + 11 / 10 * δ) :=
          mul_le_mul_of_nonneg_left hy (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖F.v ℓ'.n ℓ'.k y‖ ≤ (1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) := by
    refine (norm_apply_Y_le F hδ γ ℓ _).trans ?_
    have hx : ‖F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x‖ ≤ η + 2 * r := by
      have e1 : F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x = F.v ℓ'.n ℓ'.k (P.base ℓ.n).x +
          F.v ℓ'.n ℓ'.k ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) := by
        rw [map_sub]
        ring
      rw [e1]
      have i1 := F.v_base_x ℓ'.n ℓ'.k hk' ℓ.n hgt.le
      have i2 := N.norm_apply_le_dual_mul (F.v ℓ'.n ℓ'.k) ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)
      have i5 : N.dual (F.v ℓ'.n ℓ'.k) * N ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) ≤ 2 * r :=
        mul_le_mul (dual_v_le F hk') (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by norm_num)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hu : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he : ‖F.v ℓ'.n ℓ'.k (F.e ℓ.n ℓ.m ℓ.j)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (dual_v_le F hk') (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) (by norm_num)
      linarith
    have i6 := mul_le_mul_of_nonneg_left he hsq
    exact mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
  have h4 : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤ 3 * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) hTy (N.nonneg _) (by norm_num))
  have i7 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
        (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) :=
    mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) (by linarith) (norm_nonneg _) (by positivity)
  have i8 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤
      Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) h4
      (norm_nonneg _) (by positivity)
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
          2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) +
          Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ)))) :=
        mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

/-! ### Case (c): the same region -/

/-- The compact error terms of the comparison `Families.compare`. -/
def Kterms (K : X →L[𝕜] X) (ℓ ℓ' : Lift) : ℝ :=
  N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) + N.dual ((F.v ℓ'.n ℓ'.k).comp K) +
    N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)

theorem Kterms_nonneg (K : X →L[𝕜] X) (ℓ ℓ' : Lift) : 0 ≤ Kterms F K ℓ ℓ' := by
  have := N.nonneg (K (F.u ℓ.n ℓ.k))
  have := N.nonneg (K (F.e ℓ.n ℓ.m ℓ.j))
  have := N.dual.nonneg ((F.v ℓ'.n ℓ'.k).comp K)
  have := N.dual.nonneg ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)
  rw [Kterms]
  linarith

theorem tendsto_Kterms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ ℓ' : ℕ → Lift}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hℓ' : ∀ i, F.Valid (ℓ' i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) (hn' : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    Tendsto (fun i => Kterms F K (ℓ i) (ℓ' i)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -, -⟩ := F.tendsto_K_terms hK hℓ hn
  obtain ⟨-, -, h3, h4⟩ := F.tendsto_K_terms hK hℓ' hn'
  have := ((h1.add h2).add h3).add h4
  simp only [add_zero] at this
  exact this

theorem coef_self (γ : ℝ) (ℓ : Lift) : ℓ.coef γ ℓ = 1 := by
  simp [Lift.coef]

theorem abs_coef_le_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : Lift} (hk : ℓ.k ≠ ℓ'.k) :
    |ℓ.coef γ ℓ'| ≤ γ := by
  rw [Lift.coef, ite_eq_right hk, zero_add]
  split_ifs <;> simp [abs_of_nonneg hγ, hγ]

theorem coef_mem_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : Lift} (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k)
    (hne : ℓ ≠ ℓ') : 1 - 2 * γ ≤ ℓ.coef γ ℓ' ∧ ℓ.coef γ ℓ' ≤ 1 - γ := by
  rw [Lift.coef, ite_eq_left hk]
  by_cases hmj : ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j
  · rw [ite_eq_left hmj]
    have hσ : ℓ.σ ≠ ℓ'.σ := by
      intro hσ
      apply hne
      obtain ⟨n, m, k, j, σ⟩ := ℓ
      obtain ⟨n', m', k', j', σ'⟩ := ℓ'
      simp only at hn hk hmj hσ
      obtain ⟨rfl, rfl⟩ := hmj
      subst hn hk hσ
      rfl
    rw [ite_eq_right hσ]
    constructor <;> linarith
  · rw [ite_eq_right hmj]
    constructor <;> linarith

/-- The comparison `Families.compare` as an upper bound. -/
theorem norm_G_T_Y_le_of_compare (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : Param 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (|ℓ.coef γ ℓ'| * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
          |1 - ℓ.coef γ ℓ'| * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) +
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) + 10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hAA : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have h := F.compare hC hz1 hzK hℓ hℓ' hn hK hc hT hp
  refine (norm_le_insert' _ _).trans (add_le_add ?_ h)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hAA]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hAA
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]

omit F in
theorem ite_le (hC : Choice θ s ρ δ γ r κ d η ξ) (P : Prop) [Decidable P] :
    0 ≤ (if P then (0 : ℝ) else 21 * r / ρ) ∧ (if P then (0 : ℝ) else 21 * r / ρ) ≤ 21 * r / ρ := by
  have := hC.r_pos
  have := hC.ρ_pos
  have h : 0 ≤ 21 * r / ρ := by positivity
  split_ifs
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

omit F in
/-- `‖f_p (T x_p)‖ ≤ (1 - ρ)² τ` for `p ∈ 𝒫_ρ`. -/
theorem norm_f_T_x_le (hC : Choice θ s ρ δ γ r κ d η ξ) {T : X →L[𝕜] X} {τ : ℝ}
    (hT : N.opNorm T ≤ τ) {p : Param 𝕜 X} (hp : p.IsGood N ρ) :
    ‖p.f (T p.x)‖ ≤ (1 - ρ) ^ 2 * τ := by
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  refine (norm_apply_apply_le N _ T _).trans ?_
  have h1 : N.opNorm T * N p.x ≤ τ * (1 - ρ) := mul_le_mul hT hp.2.1 (N.nonneg _) hτ0
  have h2 := mul_le_mul hp.2.2.1 h1 (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _))
    (by linarith [ρ_le_eighth hC])
  calc _ ≤ (1 - ρ) * (τ * (1 - ρ)) := h2
    _ = _ := by ring

/-- Case (c), distinct residuals: `|1 - t| ≤ γ`. -/
theorem norm_G_T_Y_le_of_ne (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k ≠ ℓ'.k) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1) {τ : ℝ}
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ) (hτ : τ ≤ 2) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) ^ 2 * (3 * γ * τ + (1 + γ) * (1 - ρ) ^ 2 * τ + 14 * η / ρ + 21 * r / ρ) +
      (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ)
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hAA : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) ≤ (1 + δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hA.2 hA'.2 (by linarith) (by linarith)
  have hcoef := abs_coef_le_of_ne hγ0 hk (ℓ := ℓ) (ℓ' := ℓ')
  have h1coef : |1 - ℓ.coef γ ℓ'| ≤ 1 + γ := by
    rw [abs_le] at hcoef ⊢
    constructor <;> linarith
  have hW := (norm_W_le hzN (P.rep_isParam ℓ.n ℓ.m) (c • ContinuousLinearMap.id 𝕜 X + K)).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 3))
  have hf := norm_f_T_x_le hC hT (P.rep_good _ _ hℓ.1)
  have i1 := mul_le_mul hcoef hW (norm_nonneg _) hγ0
  have i2 := mul_le_mul h1coef hf (norm_nonneg _) (by linarith)
  have i3 := mul_le_mul hAA (add_le_add i1 i2) (by positivity) (by positivity)
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have i4 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  calc _ ≤ _ := h
    _ ≤ _ := add_le_add i3 i4
    _ = _ := by ring

/-- Case (c), equal residuals and `ℓ ≠ ℓ'`: `t ∈ [γ, 2γ]`, and the gain at the representative
with the larger scale factor. -/
theorem norm_G_T_Y_le_of_pos (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k) (hne : ℓ ≠ ℓ') {c : 𝕜}
    {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))
    (hT' : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 := γ_le hC
  have hδ1 := δ_le hC
  have hE0 := (Real.exp_pos (2 * ξ)).le
  have hτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by positivity
  have hτ2 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
    have := τ_le hC
    linarith
  obtain ⟨ht1, ht2⟩ := coef_mem_of_ne hγ0 hn hk hne
  -- the representative with the larger scale factor
  obtain ⟨p, hp, hpA⟩ : ∃ p, (p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) ∧
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) ≤ Param.A N δ p ^ 2 := by
    have h0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
    have h0' := A_rep_nonneg (P := P) hδ ℓ'.n ℓ'.m
    rcases le_total (Param.A N δ (P.rep ℓ'.n ℓ'.m)) (Param.A N δ (P.rep ℓ.n ℓ.m)) with h | h
    · exact ⟨_, Or.inl rfl, by rw [sq]; exact mul_le_mul_of_nonneg_left h h0⟩
    · exact ⟨_, Or.inr rfl, by rw [sq]; exact mul_le_mul_of_nonneg_right h h0'⟩
  have hpgood : p.IsGood N ρ := by
    rcases hp with rfl | rfl
    · exact P.rep_good _ _ hℓ.1
    · exact P.rep_good _ _ hℓ'.1
  have hpA' : 1 + 9 / 10 * δ ≤ Param.A N δ p ∧ Param.A N δ p ≤ 1 + δ := by
    rcases hp with rfl | rfl <;> exact A_rep_mem hδ _ _
  have hA2 : Param.A N δ p ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hpA'.2 2
  have hA20 : 0 < Param.A N δ p ^ 2 := by
    have : 0 < Param.A N δ p := by linarith
    positivity
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ2) hp
  rw [abs_of_nonneg (by linarith : 0 ≤ ℓ.coef γ ℓ'),
    abs_of_nonneg (by linarith : 0 ≤ 1 - ℓ.coef γ ℓ')] at h
  -- the gain at `p`
  have hW := F.gain hC hzN (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hpgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW' : Param.A N δ p ^ 2 * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have i1 : (Param.A N δ p ^ 2)⁻¹ * (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
        (Param.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ) :=
      mul_le_mul_of_nonneg_left hT' (inv_nonneg.2 hA20.le)
    have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
        (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hT hT') herr0
    have i3 := mul_le_mul_of_nonneg_left (hW.trans (add_le_add i1 i2)) hA20.le
    have i4 : Param.A N δ p ^ 2 * ((Param.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ)) =
        Real.exp (2 * ξ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hA20.ne', one_mul]
    have i5 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg herr0 (by positivity :
      (0 : ℝ) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    rw [mul_add, i4] at i3
    linarith
  have hf := norm_f_T_x_le hC hT hpgood
  set t := ℓ.coef γ ℓ' with htdef
  have hAA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have hAA := hpA.trans hA2
  have j1 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) ≤
      t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) := by
    have := mul_le_mul_of_nonneg_right hpA
      (norm_nonneg (p.W z (c • ContinuousLinearMap.id 𝕜 X + K)))
    have := mul_le_mul_of_nonneg_left (this.trans hW') (by linarith : 0 ≤ t)
    calc _ = t * (Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) := by ring
      _ ≤ _ := this
  have j2 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) ≤
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) := by
    have := mul_le_mul hAA hf (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - t)
    calc _ = (1 - t) * (Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
      _ ≤ _ := this
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have j3 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  have hpos := pos_le hC ht1 ht2
  have j4 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        (1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) =
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) +
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
  have j5 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ') =
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
    ring
  linarith

/-- Case (c), equal lifts: `t = 0`. -/
theorem norm_G_T_Y_le_of_eq (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ : Lift} (hℓ : F.Valid ℓ)
    {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) :
    ‖F.G δ γ ℓ ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) ^ 2 *
          ‖(P.rep ℓ.n ℓ.m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Param.A N δ (P.rep ℓ.n ℓ.m) ^ 2 * (14 * η / ρ + 10 / ρ * Kterms F K ℓ ℓ) := by
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ rfl hK hc hT
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  rw [coef_self, abs_one, sub_self, abs_zero, ite_eq_left rfl] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ### Parameters along subsequences -/

theorem conv_comp {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (h : Param.Conv p q) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Param.Conv (p ∘ φ) q :=
  ⟨h.1.comp_strictMono hφ, h.2.1.comp_strictMono hφ, h.2.2.comp hφ.tendsto_atTop⟩

theorem conv_shift {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (h : Param.Conv p q) (k : ℕ) :
    Param.Conv (fun i => p (i + k)) q :=
  ⟨h.1.shift k, h.2.1.shift k, (tendsto_add_atTop_iff_nat k).2 h.2.2⟩

end Exclusion

end NormAttainment
