module

public import NormAttainment.Renorming.Perturb.Gain

/-!
# Elementary estimates for the lifts

Blueprint `blueprint/Perturb.md`, §6–§8 and §11. Elementary bounds used in the exclusion of large
evaluations (`NormAttainment.Renorming.Perturb.Exclude`):

* `norm_c_le` (`‖c_p‖ ≤ 2` on `𝒲`), `norm_W_le` (`‖W(p)(T)‖ ≤ 3 ‖T‖_N` on `𝒲`);
* the sizes of residuals (`norm_u_le`, `dual_v_le`), of the coefficients `β_c` (`norm_β_le`), of
  the signs (`norm_sgn`) and of the scale factors of the representatives (`A_rep_mem`), and the
  distance of a representative to its base point (`norm_rep_x_sub_lt`, `dual_rep_f_sub_lt`);
* the expansions `apply_Y`, `G_apply` of `g (Y_ℓ)` and `G_ℓ (y)` with the resulting norm bounds
  `norm_apply_Y_le`, `norm_G_apply_le`;
* weak nullity of the residuals and codes of lifts in escaping regions (`weakTendsto_u`,
  `weakTendsto_e`).

All statements are in the namespace `NormAttainment.Exclusion`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

namespace Exclusion

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Parameters and operators -/

theorem norm_c_le {N : EquivNorm 𝕜 X} {p : Param 𝕜 X} (hp : p.IsParam N) : ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 := N.norm_apply_le_dual_mul p.f p.x
  have h2 : N.dual p.f * N p.x ≤ 1 := by nlinarith [N.nonneg p.x, N.dual.nonneg p.f]
  calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
    _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

/-- `‖f (T x)‖ ≤ N* f · ‖T‖_N · N x`. -/
theorem norm_apply_apply_le (N : EquivNorm 𝕜 X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ N.dual f * (N.opNorm T * N x) :=
  (N.norm_apply_le_dual_mul f (T x)).trans
    (mul_le_mul_of_nonneg_left (N.le_opNorm T x) (N.dual.nonneg f))

/-- `‖W(p)(T)‖ ≤ 3 ‖T‖_N` on `𝒲`. -/
theorem norm_W_le {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : Param 𝕜 X} (hp : p.IsParam N)
    (T : X →L[𝕜] X) : ‖p.W z T‖ ≤ 3 * N.opNorm T := by
  obtain ⟨hx, hf, -⟩ := hp.bounds
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T p.x)‖ ≤ N.opNorm T :=
    (norm_apply_apply_le N p.f T p.x).trans (by
      have : N.opNorm T * N p.x ≤ N.opNorm T := mul_le_of_le_one_right hT hx
      nlinarith [N.dual.nonneg p.f, N.nonneg p.x, mul_nonneg hT (N.nonneg p.x)])
  have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_le hp) (hzN T) (norm_nonneg _) zero_le_two
  rw [Param.W_apply]
  calc ‖p.f (T p.x) + p.c * z T‖ ≤ ‖p.f (T p.x)‖ + ‖p.c * z T‖ := norm_add_le _ _
    _ ≤ 3 * N.opNorm T := by linarith

theorem apply_smul_id_add (c : 𝕜) (K : X →L[𝕜] X) (x : X) :
    (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x + K x := by
  simp

/-- `‖g (T x)‖ ≤ ‖g x‖ + ‖g (K x)‖` for `T = c • 1 + K` with `‖c‖ ≤ 1`. -/
theorem norm_apply_T_le {c : 𝕜} (hc : ‖c‖ ≤ 1) (K : X →L[𝕜] X) (g : StrongDual 𝕜 X) (x : X) :
    ‖g ((c • ContinuousLinearMap.id 𝕜 X + K) x)‖ ≤ ‖g x‖ + ‖g (K x)‖ := by
  rw [apply_smul_id_add, map_add, map_smul, smul_eq_mul]
  calc ‖c * g x + g (K x)‖ ≤ ‖c * g x‖ + ‖g (K x)‖ := norm_add_le _ _
    _ ≤ ‖g x‖ + ‖g (K x)‖ := by
      rw [norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hc

/-! ### Residuals, coefficients and scale factors -/

variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η)

theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]

theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]

omit F in
theorem norm_rep_x_sub_lt {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r := by
  have := P.D_rep_base n m h
  rw [Param.D] at this
  linarith [N.dual.nonneg ((P.rep n m).f - (P.base n).f),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]

omit F in
theorem dual_rep_f_sub_lt {n m : ℕ} (h : P.active n m) :
    N.dual ((P.rep n m).f - (P.base n).f) < r := by
  have := P.D_rep_base n m h
  rw [Param.D] at this
  linarith [N.nonneg ((P.rep n m).x - (P.base n).x),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]

omit F in
/-- `‖β_c‖ ≤ 2 / ρ` for active cells: `‖c_c‖ ≤ 2` and `‖c_n‖ ≥ ρ`. -/
theorem norm_β_le (hρ : 0 < ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 / ρ := by
  have hc := norm_c_le (P.rep_isParam n m)
  have hcb := (P.base_good n m h).2.2.2.2
  rw [Partition.β, norm_div, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith),
    div_le_div_iff₀ (by linarith) hρ]
  have h1 : (1 - γ) * ‖(P.rep n m).c‖ ≤ 2 := by nlinarith [norm_nonneg (P.rep n m).c]
  nlinarith [norm_nonneg (P.rep n m).c]

theorem norm_sgn (γ : ℝ) (ℓ : Lift) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, Lift.sgn]
  split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg γ)]

omit F in
theorem A_rep_mem {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) :
    1 + 9 / 10 * δ ≤ Param.A N δ (P.rep n m) ∧ Param.A N δ (P.rep n m) ≤ 1 + δ :=
  Param.A_mem hδ (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1

omit F in
theorem A_rep_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) : 0 ≤ Param.A N δ (P.rep n m) := by
  linarith [(A_rep_mem (P := P) hδ n m).1]

/-! ### Expansions of the lifts -/

theorem apply_Y (δ γ : ℝ) (ℓ : Lift) (g : StrongDual 𝕜 X) :
    g (F.Y δ γ ℓ) = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      (g (P.rep ℓ.n ℓ.m).x + g (F.u ℓ.n ℓ.k) + ((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)) := by
  simp only [Families.Y, map_smul, map_add, smul_eq_mul]

theorem G_apply (δ γ : ℝ) (ℓ : Lift) (y : X) :
    F.G δ γ ℓ y = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      ((P.rep ℓ.n ℓ.m).f y + P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y) := by
  simp only [Families.G, smul_apply, add_apply,
    smul_eq_mul]

/-- `‖g (Y_ℓ)‖ ≤ A_c (‖g x_c‖ + ‖g u‖ + √γ ‖g e‖)`. -/
theorem norm_apply_Y_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : Lift) (g : StrongDual 𝕜 X) :
    ‖g (F.Y δ γ ℓ)‖ ≤ Param.A N δ (P.rep ℓ.n ℓ.m) *
      (‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ + Real.sqrt γ * ‖g (F.e ℓ.n ℓ.m ℓ.j)‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [apply_Y, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_sgn]

/-- `‖G_ℓ (y)‖ ≤ A_c (‖f_c y‖ + ‖β_c‖ ‖v y‖ + √γ ‖c_c‖ ‖e* y‖)`. -/
theorem norm_G_apply_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : Lift) (y : X) :
    ‖F.G δ γ ℓ y‖ ≤ Param.A N δ (P.rep ℓ.n ℓ.m) *
      (‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m‖ * ‖F.v ℓ.n ℓ.k y‖ +
        Real.sqrt γ * ‖(P.rep ℓ.n ℓ.m).c‖ * ‖F.e' ℓ.n ℓ.m ℓ.j y‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [G_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_mul, norm_mul, norm_sgn]

/-! ### Weak nullity along escaping lifts -/

theorem weakTendsto_u {ℓ : ℕ → Lift} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ (F.Ra_subset _ _ (hℓ i).2.1)

theorem weakTendsto_e {ℓ : ℕ → Lift} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2

end Exclusion

end NormAttainment
