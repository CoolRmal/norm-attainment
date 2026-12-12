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

end Exclusion

end NormAttainment
