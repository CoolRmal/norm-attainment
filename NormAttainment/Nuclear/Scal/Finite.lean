module

public import NormAttainment.Nuclear.Scal.Average

/-!
# The finite estimate of Proposition `scalar`

Blueprint `blueprint/Nuclear.md`, §6.2. Throughout, `J : ℓ₂ᵐ → X` satisfies
`‖h‖/√3 ≤ ‖J h‖ ≤ ‖h‖` and `‖x + J h‖ = ‖x‖ + ‖J h‖` for `x` in a subspace `E`, and
`T` is a contraction.

## Proof, as formalized

1. *Closest points* (`exists_closest`, `exists_decomp`). Since `ran J` is finite-dimensional and
   `‖J h‖ ≥ ‖h‖/√3`, the distance from `x` to `ran J` is attained on the compact set
   `J(B(0, 2√3 ‖x‖))`; points `J h` with `‖h‖ > 2√3 ‖x‖` are farther from `x` than `0`.
   Choosing closest points column by column gives `T J eⱼ = J aⱼ + Dⱼ` with
   `‖Dⱼ‖ = dist(T J eⱼ, ran J)`, so `ℓ(D) ≤ M ‖J‖ ≤ M` by (dist).
2. *Lower bound* (`div_sqrt_three_le_norm_sub`). Let `U` be a contraction with columns in `E`,
   `R` a linear isometry and `W h = U h + J (R h)`. For `x ∈ E`, `x - U h ∈ E`, so by the
   `ℓ₁`-identity `‖x - W h‖ = ‖x - U h‖ + ‖J (R h)‖ ≥ max(‖x‖ - ‖h‖, 0) + ‖h‖/√3 ≥ ‖x‖/√3`.
3. *One signed permutation*. Let `R eⱼ = sgn(εⱼ) e_{σ j}` (`signedIso`), `W = U + J R` (so
   `‖W‖ ≤ 2`) and `C = conj A σ ε`, where `A` has columns `aⱼ`. With
   `xⱼ = Bⱼ - (U C)ⱼ ∈ E` and `cⱼ = ∑ᵢ Cᵢⱼ eᵢ` one computes
   `W cⱼ = (U C)ⱼ + sgn(εⱼ) J a_{σ j}` (the signs cancel since `sgn² = 1`, then reindex by `σ`)
   and `yⱼ := T W eⱼ - (T U eⱼ - Bⱼ) - sgn(εⱼ) D_{σ j} = Bⱼ + sgn(εⱼ) J a_{σ j} = xⱼ + W cⱼ`.
   By step 2, `‖xⱼ‖/√3 ≤ ‖yⱼ - W h‖` for all `h`, so
   `‖xⱼ‖/√3 ≤ dist(yⱼ, ran W) ≤ dist(T W eⱼ, ran W) + ‖T U eⱼ - Bⱼ‖ + ‖D_{σ j}‖`.
   Taking `ℓ` and using (dist) for `W`: `ℓ(B - U C) ≤ √3 (2M + ℓ(T U - B) + M)`.
4. *Average* (`finite_estimate`). By `avg_conj` and convexity of `ℓ`,
   `ℓ(B - λₘ U) ≤ √3 (3M + ℓ(T U - B))` with `λₘ = tr A / m`, and
   `ℓ(T U - λₘ U) ≤ ℓ(T U - B) + √3 (3M + ℓ(T U - B))`.
5. *Padding* (`padded_estimate`). For `U : ℓ₂ⁿ → X` and `m = n + k`, apply step 4 to
   `U ∘ P` (`P` the projection onto the first `n` coordinates) and `B = (b, 0)`; the padded
   columns are zero, so all `ℓ` are those of the first `n` columns.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Scal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Operators on `ℓ₂ᵐ` -/

theorem sum_smul_uvec {n : ℕ} (h : EuclideanSpace ℝ (Fin n)) : ∑ i, h i • uvec i = h := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h

theorem apply_eq_sum {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (h : EuclideanSpace ℝ (Fin n)) :
    U h = ∑ i, h i • U (uvec i) := by
  conv_lhs => rw [← sum_smul_uvec h]
  simp [map_sum, map_smul]

theorem apply_mem {E : Submodule ℝ X} {n : ℕ} {U : EuclideanSpace ℝ (Fin n) →L[ℝ] X}
    (hU : ∀ i, U (uvec i) ∈ E) (h : EuclideanSpace ℝ (Fin n)) : U h ∈ E := by
  rw [apply_eq_sum]
  exact E.sum_mem fun i _ => E.smul_mem _ (hU i)

theorem norm_uvec {n : ℕ} (i : Fin n) : ‖(uvec i : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [uvec]

/-- The operator `ℓ₂ⁿ → X` with columns `vᵢ`, `h ↦ ∑ hᵢ vᵢ`. -/
def ofCols {n : ℕ} (v : Fin n → X) : EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (v i)

theorem ofCols_apply {n : ℕ} (v : Fin n → X) (h : EuclideanSpace ℝ (Fin n)) :
    ofCols v h = ∑ i, h i • v i := by
  simp [ofCols]

theorem ofCols_uvec {n : ℕ} (v : Fin n → X) (j : Fin n) : ofCols v (uvec j) = v j := by
  rw [ofCols_apply]
  simp [uvec, PiLp.single_apply, ite_smul]

theorem norm_ofCols_le {n : ℕ} (v : Fin n → X) : ‖ofCols v‖ ≤ ∑ i, ‖v i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun i _ => norm_nonneg _) fun h => ?_
  rw [ofCols_apply, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le h i) (norm_nonneg _)

/-- The signed permutation `R eⱼ = sgn(εⱼ) e_{σ j}` of `ℓ₂ᵐ`. -/
def signedIso {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if ε i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)

theorem signedIso_uvec {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) (i : Fin m) :
    signedIso σ ε (uvec i) = sgn (ε i) • uvec (σ i) := by
  simp only [signedIso, LinearIsometryEquiv.trans_apply, uvec, EuclideanSpace.single,
    LinearIsometryEquiv.piLpCongrRight_single, LinearIsometryEquiv.piLpCongrLeft_single]
  ext k
  by_cases hk : k = σ i
  · subst hk
    cases ε i <;> simp [sgn]
  · simp [hk]

/-- The projection `ℓ₂^{n+k} → ℓ₂ⁿ` onto the first `n` coordinates. -/
def truncL (n k : ℕ) : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun h => WithLp.toLp 2 fun i => h (Fin.castAdd k i)
      map_add' := fun h h' => by ext i; simp
      map_smul' := fun c h => by ext i; simp }
    1 fun h => by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_add]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)

theorem truncL_apply (n k : ℕ) (h : EuclideanSpace ℝ (Fin (n + k))) (i : Fin n) :
    truncL n k h i = h (Fin.castAdd k i) := rfl

theorem norm_truncL_le (n k : ℕ) : ‖truncL n k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem truncL_uvec_castAdd (n k : ℕ) (i : Fin n) :
    truncL n k (uvec (Fin.castAdd k i)) = uvec i := by
  ext j
  simp [truncL_apply, uvec, PiLp.single_apply]

theorem truncL_uvec_natAdd (n k : ℕ) (l : Fin k) :
    truncL n k (uvec (Fin.natAdd n l)) = 0 := by
  ext j
  have hne : Fin.castAdd k j ≠ Fin.natAdd n l := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  simp [truncL_apply, uvec, hne]

theorem ell_append_zero {V : Type*} [SeminormedAddCommGroup V] {n k : ℕ} (v : Fin n → V) :
    ell (Fin.append v (0 : Fin k → V)) = ell v := by
  rw [ell_eq, ell_eq, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-! ### Closest points in `ran J` -/

/-- The distance from `x` to the range of a map bounded below is attained. -/
theorem exists_closest {m : ℕ} {J : EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ h, ‖h‖ / √3 ≤ ‖J h‖) (x : X) :
    ∃ a, ‖x - J a‖ ≤ Metric.infDist x (Set.range J) := by
  have h3 : 0 < √3 := by positivity
  set ρ : ℝ := 2 * √3 * ‖x‖ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set K : Set X := J '' Metric.closedBall 0 ρ with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 ρ).image J.continuous
  have h0K : J 0 ∈ K := ⟨0, Metric.mem_closedBall_self hρ0, rfl⟩
  obtain ⟨y, ⟨a, -, rfl⟩, hya⟩ := hKc.exists_infDist_eq_dist ⟨_, h0K⟩ x
  refine ⟨a, ?_⟩
  rw [← dist_eq_norm, ← hya]
  refine (Metric.le_infDist (Set.range_nonempty J)).2 ?_
  rintro _ ⟨h, rfl⟩
  by_cases hh : ‖h‖ ≤ ρ
  · exact Metric.infDist_le_dist_of_mem ⟨h, mem_closedBall_zero_iff.2 hh, rfl⟩
  · push Not at hh
    have h1 := hJ h
    have h2 : 2 * ‖x‖ ≤ ‖h‖ / √3 := by
      rw [le_div_iff₀ h3]
      nlinarith
    calc Metric.infDist x K ≤ dist x (J 0) := Metric.infDist_le_dist_of_mem h0K
      _ = ‖x‖ := by simp [dist_eq_norm]
      _ ≤ ‖J h‖ - ‖x‖ := by linarith
      _ ≤ dist x (J h) := by
          rw [dist_eq_norm, norm_sub_rev]
          exact norm_sub_norm_le _ _

/-- **Closest points**: `T J eⱼ = J aⱼ + Dⱼ` with `ℓ(D) ≤ M`. -/
theorem exists_decomp {M : ℝ} (hd : HasDistBound X M) {T : X →L[ℝ] X} (hT : ‖T‖ ≤ 1) {m : ℕ}
    {J : EuclideanSpace ℝ (Fin m) →L[ℝ] X} (hJ : ∀ h, ‖h‖ / √3 ≤ ‖J h‖ ∧ ‖J h‖ ≤ ‖h‖) :
    ∃ (a : Fin m → EuclideanSpace ℝ (Fin m)) (D : Fin m → X),
      (∀ j, T (J (uvec j)) = J (a j) + D j) ∧ ∑ j, ‖D j‖ ^ 2 ≤ M ^ 2 := by
  choose a ha using fun j => exists_closest (fun h => (hJ h).1) (T (J (uvec j)))
  refine ⟨a, fun j => T (J (uvec j)) - J (a j), fun j => by rw [add_sub_cancel], ?_⟩
  have hJn : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun h => by simpa using (hJ h).2
  calc ∑ j, ‖T (J (uvec j)) - J (a j)‖ ^ 2
      ≤ ∑ j, Metric.infDist (T (J (uvec j))) (Set.range J) ^ 2 :=
        sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha j) 2
    _ ≤ M ^ 2 * ‖J‖ ^ 2 := hd T hT m J
    _ ≤ M ^ 2 * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hJn
    _ = M ^ 2 := mul_one _

/-! ### The lower bound on the old stage -/

/-- If `U` is a contraction into `E`, `R` an isometry and `x ∈ E`, then
`‖x‖/√3 ≤ ‖x - (U h + J (R h))‖`, by the `ℓ₁`-identity. -/
theorem div_sqrt_three_le_norm_sub {E : Submodule ℝ X} {m : ℕ}
    {J : EuclideanSpace ℝ (Fin m) →L[ℝ] X} (hJ : ∀ h, ‖h‖ / √3 ≤ ‖J h‖)
    (hsum : ∀ x ∈ E, ∀ h, ‖x + J h‖ = ‖x‖ + ‖J h‖) {U : EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hU : ‖U‖ ≤ 1) (hUE : ∀ h, U h ∈ E)
    (R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) {x : X} (hx : x ∈ E)
    (h : EuclideanSpace ℝ (Fin m)) : ‖x‖ / √3 ≤ ‖x - (U h + J (R h))‖ := by
  have h3 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h3p : 0 < √3 := by positivity
  have heq : x - (U h + J (R h)) = (x - U h) + J (-(R h)) := by
    rw [map_neg]
    abel
  rw [heq, hsum _ (E.sub_mem hx (hUE h))]
  have hJR : ‖h‖ / √3 ≤ ‖J (-(R h))‖ := by
    simpa [norm_neg, LinearIsometryEquiv.norm_map] using hJ (-(R h))
  have hUh : ‖U h‖ ≤ ‖h‖ :=
    (U.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
  have hxU : ‖x‖ - ‖h‖ ≤ ‖x - U h‖ := by linarith [norm_sub_norm_le x (U h)]
  rcases le_or_gt ‖x‖ ‖h‖ with hle | hlt
  · have : ‖x‖ / √3 ≤ ‖h‖ / √3 := div_le_div_of_nonneg_right hle h3p.le
    linarith [norm_nonneg (x - U h)]
  · have h1 : (‖x‖ - ‖h‖) / √3 ≤ ‖x‖ - ‖h‖ := div_le_self (by linarith) h3
    have h2 : ‖x‖ / √3 = (‖x‖ - ‖h‖) / √3 + ‖h‖ / √3 := by ring
    linarith

/-! ### The finite estimate -/

/-- **The finite estimate.** For a contraction `U : ℓ₂ᵐ → X` with columns in `E` and columns
`Bⱼ ∈ E`, `ℓ(T U - λₘ U) ≤ ℓ(T U - B) + √3 (3M + ℓ(T U - B))`, where `λₘ = tr A / m` and `A`
has the columns `aⱼ` of the decomposition `T J eⱼ = J aⱼ + Dⱼ`. -/
theorem finite_estimate {M : ℝ} (hM : 0 ≤ M) (hd : HasDistBound X M) {E : Submodule ℝ X}
    {m : ℕ} {J : EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ h, ‖h‖ / √3 ≤ ‖J h‖ ∧ ‖J h‖ ≤ ‖h‖)
    (hsum : ∀ x ∈ E, ∀ h, ‖x + J h‖ = ‖x‖ + ‖J h‖) {T : X →L[ℝ] X} (hT : ‖T‖ ≤ 1)
    {a : Fin m → EuclideanSpace ℝ (Fin m)} {D : Fin m → X}
    (hTJ : ∀ j, T (J (uvec j)) = J (a j) + D j) (hD : ∑ j, ‖D j‖ ^ 2 ≤ M ^ 2)
    {U : EuclideanSpace ℝ (Fin m) →L[ℝ] X} (hU : ‖U‖ ≤ 1) (hUE : ∀ j, U (uvec j) ∈ E)
    {B : Fin m → X} (hB : ∀ j, B j ∈ E) :
    ell (fun j => T (U (uvec j)) - ((∑ j, a j j) / m) • U (uvec j)) ≤
      ell (fun j => T (U (uvec j)) - B j) +
        √3 * (3 * M + ell (fun j => T (U (uvec j)) - B j)) := by
  classical
  set u : Fin m → X := fun j => U (uvec j) with hu
  set A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l => a l k with hA
  set e : ℝ := ell (fun j => T (u j) - B j) with he
  have h3 : 0 < √3 := by positivity
  have hUE' : ∀ h, U h ∈ E := apply_mem hUE
  have hDl : ell D ≤ M := by
    rw [ell_eq]
    calc √(∑ j, ‖D j‖ ^ 2) ≤ √(M ^ 2) := Real.sqrt_le_sqrt hD
      _ = M := Real.sqrt_sq hM
  have hconj : ∀ p : Equiv.Perm (Fin m) × (Fin m → Bool),
      ell (B - rightMul u (conj A p.1 p.2)) ≤ √3 * (3 * M + e) := by
    rintro ⟨σ, ε⟩
    set R := signedIso σ ε with hR
    set W : EuclideanSpace ℝ (Fin m) →L[ℝ] X :=
      U + J.comp R.toLinearIsometry.toContinuousLinearMap with hW
    have hWh : ∀ h, W h = U h + J (R h) := fun h => by simp [hW]
    have hWe : ∀ j, W (uvec j) = u j + sgn (ε j) • J (uvec (σ j)) := by
      intro j
      rw [hWh, hR, signedIso_uvec, map_smul]
    have hWn : ‖W‖ ≤ 2 := by
      refine W.opNorm_le_bound zero_le_two fun h => ?_
      rw [hWh]
      calc ‖U h + J (R h)‖ ≤ ‖U h‖ + ‖J (R h)‖ := norm_add_le _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add
            ((U.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg _) hU))
            ((hJ _).2.trans (R.norm_map h).le)
        _ = 2 * ‖h‖ := by ring
    set dW : Fin m → ℝ := fun j => Metric.infDist (T (W (uvec j))) (Set.range W) with hdW
    have hdWl : ell dW ≤ 2 * M := by
      rw [ell_eq]
      calc √(∑ j, ‖dW j‖ ^ 2)
          = √(∑ j, Metric.infDist (T (W (uvec j))) (Set.range W) ^ 2) := by
            simp [hdW, Real.norm_eq_abs, sq_abs]
        _ ≤ √(M ^ 2 * ‖W‖ ^ 2) := Real.sqrt_le_sqrt (hd T hT m W)
        _ ≤ √(M ^ 2 * 2 ^ 2) := Real.sqrt_le_sqrt (by gcongr)
        _ = 2 * M := by rw [← mul_pow, mul_comm, Real.sqrt_sq (by positivity)]
    have hdW0 : ∀ j, 0 ≤ dW j := fun j => Metric.infDist_nonneg
    have hcol : ∀ j, ‖B j - rightMul u (conj A σ ε) j‖ ≤
        √3 * (dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖) := by
      intro j
      set C := conj A σ ε with hC
      set x := B j - rightMul u C j with hx
      have hxE : x ∈ E := E.sub_mem (hB j) (by
        rw [rightMul_apply]
        exact E.sum_mem fun i _ => E.smul_mem _ (hUE i))
      set c : EuclideanSpace ℝ (Fin m) := ∑ i, C i j • uvec i with hc
      have hWc : W c = rightMul u C j + sgn (ε j) • J (a (σ j)) := by
        have h1 : W c = ∑ i, C i j • W (uvec i) := by simp [hc, map_sum, map_smul]
        have h2 : ∀ i, C i j • W (uvec i) =
            C i j • u i + sgn (ε j) • (a (σ j) (σ i) • J (uvec (σ i))) := by
          intro i
          rw [hWe, smul_add, smul_smul, smul_smul]
          congr 2
          rw [hC, conj_apply]
          simp only [hA, Matrix.of_apply]
          linear_combination (a (σ j) (σ i) * sgn (ε j)) * sgn_mul_self (ε i)
        have h3 : ∑ i, a (σ j) (σ i) • J (uvec (σ i)) = J (a (σ j)) :=
          (Equiv.sum_comp σ (fun l => a (σ j) l • J (uvec l))).trans
            (apply_eq_sum J (a (σ j))).symm
        rw [h1, sum_congr rfl fun i _ => h2 i, sum_add_distrib, ← smul_sum, h3, rightMul_apply]
      have hy : T (W (uvec j)) - (T (u j) - B j) - sgn (ε j) • D (σ j) = x + W c := by
        rw [hWc, hWe, map_add, map_smul, hTJ, hx, smul_add]
        abel
      have hlow : ‖x‖ / √3 ≤
          Metric.infDist (T (W (uvec j)) - (T (u j) - B j) - sgn (ε j) • D (σ j))
            (Set.range W) := by
        rw [hy]
        refine (Metric.le_infDist (Set.range_nonempty W)).2 ?_
        rintro _ ⟨h, rfl⟩
        rw [dist_eq_norm, show x + W c - W h = x - W (h - c) by rw [map_sub]; abel, hWh]
        exact div_sqrt_three_le_norm_sub (fun h => (hJ h).1) hsum hU hUE' R hxE (h - c)
      have hup : Metric.infDist (T (W (uvec j)) - (T (u j) - B j) - sgn (ε j) • D (σ j))
          (Set.range W) ≤ dW j + (‖T (u j) - B j‖ + ‖D (σ j)‖) := by
        refine (Metric.infDist_le_infDist_add_dist (y := T (W (uvec j)))).trans
          (add_le_add le_rfl ?_)
        rw [dist_eq_norm, show T (W (uvec j)) - (T (u j) - B j) - sgn (ε j) • D (σ j) -
          T (W (uvec j)) = -(T (u j) - B j) - sgn (ε j) • D (σ j) by abel]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
      rw [div_le_iff₀ h3] at hlow
      nlinarith [mul_le_mul_of_nonneg_right hup h3.le]
    have hsplit : (fun j => dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖) =
        dW + (fun j => ‖T (u j) - B j‖) + (fun j => ‖D (σ j)‖) := by
      funext j
      simp only [Pi.add_apply]
    have hsmul : (fun j => √3 * (dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖)) =
        √3 • (fun j => dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
    calc ell (B - rightMul u (conj A σ ε))
        ≤ ell (fun j => √3 * (dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖)) := by
          refine ell_le_ell fun j => ?_
          have := hdW0 j
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.sub_apply]
          exact hcol j
      _ = √3 * ell (fun j => dW j + ‖T (u j) - B j‖ + ‖D (σ j)‖) := by
          rw [hsmul, ell_smul, abs_of_pos h3]
      _ ≤ √3 * (ell dW + ell (fun j => ‖T (u j) - B j‖) + ell (fun j => ‖D (σ j)‖)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left
            ((ell_add_le _ _).trans (add_le_add (ell_add_le _ _) le_rfl)) h3.le
      _ ≤ √3 * (2 * M + e + M) := by
          rw [ell_norm, ell_norm, ell_comp_equiv D σ]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdWl le_rfl) hDl) h3.le
      _ = √3 * (3 * M + e) := by ring
  have havg := ell_sub_avg_le B
    (fun p : Equiv.Perm (Fin m) × (Fin m → Bool) => rightMul u (conj A p.1 p.2)) hconj
  have hmap : avg (fun p : Equiv.Perm (Fin m) × (Fin m → Bool) => rightMul u (conj A p.1 p.2)) =
      rightMul u (avg fun p : Equiv.Perm (Fin m) × (Fin m → Bool) => conj A p.1 p.2) :=
    (map_avg (rightMul u) _).symm
  have htr : A.trace = ∑ j, a j j := rfl
  rw [hmap, avg_conj, rightMul_smul_one, htr, Fintype.card_fin] at havg
  calc ell (fun j => T (U (uvec j)) - ((∑ j, a j j) / m) • U (uvec j))
      = ell ((fun j => T (u j)) - ((∑ j, a j j) / m) • u) := rfl
    _ ≤ ell ((fun j => T (u j)) - B) + ell (B - ((∑ j, a j j) / m) • u) :=
        ell_sub_le_add _ _ _
    _ ≤ e + √3 * (3 * M + e) := add_le_add le_rfl havg

/-- **The padded estimate.** The finite estimate for `U : ℓ₂ⁿ → X` in round `m = n + k`,
applied to `U` followed by the projection onto the first `n` coordinates. -/
theorem padded_estimate {M : ℝ} (hM : 0 ≤ M) (hd : HasDistBound X M) {E : Submodule ℝ X}
    {n k : ℕ} {J : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] X}
    (hJ : ∀ h, ‖h‖ / √3 ≤ ‖J h‖ ∧ ‖J h‖ ≤ ‖h‖)
    (hsum : ∀ x ∈ E, ∀ h, ‖x + J h‖ = ‖x‖ + ‖J h‖) {T : X →L[ℝ] X} (hT : ‖T‖ ≤ 1)
    {a : Fin (n + k) → EuclideanSpace ℝ (Fin (n + k))} {D : Fin (n + k) → X}
    (hTJ : ∀ j, T (J (uvec j)) = J (a j) + D j) (hD : ∑ j, ‖D j‖ ^ 2 ≤ M ^ 2)
    {U : EuclideanSpace ℝ (Fin n) →L[ℝ] X} (hU : ‖U‖ ≤ 1) (hUE : ∀ i, U (uvec i) ∈ E)
    {b : Fin n → X} (hb : ∀ i, b i ∈ E) :
    ell (fun i => T (U (uvec i)) - ((∑ j, a j j) / (n + k : ℕ)) • U (uvec i)) ≤
      ell (fun i => T (U (uvec i)) - b i) +
        √3 * (3 * M + ell (fun i => T (U (uvec i)) - b i)) := by
  set U' : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] X := U.comp (truncL n k) with hU'
  have hU'n : ‖U'‖ ≤ 1 := (U.opNorm_comp_le _).trans (by
    nlinarith [norm_truncL_le n k, norm_nonneg U, norm_nonneg (truncL n k)])
  have hU'c : ∀ i, U' (uvec (Fin.castAdd k i)) = U (uvec i) := fun i => by
    simp [hU', truncL_uvec_castAdd]
  have hU'z : ∀ l, U' (uvec (Fin.natAdd n l)) = 0 := fun l => by
    simp [hU', truncL_uvec_natAdd]
  set B : Fin (n + k) → X := Fin.append b 0 with hB
  have hU'E : ∀ j, U' (uvec j) ∈ E := by
    intro j
    induction j using Fin.addCases with
    | left i => rw [hU'c]; exact hUE i
    | right l => rw [hU'z]; exact E.zero_mem
  have hBE : ∀ j, B j ∈ E := by
    intro j
    induction j using Fin.addCases with
    | left i => rw [hB, Fin.append_left]; exact hb i
    | right l => rw [hB, Fin.append_right]; exact E.zero_mem
  have key := finite_estimate hM hd hJ hsum hT hTJ hD hU'n hU'E hBE
  have e1 : (fun j => T (U' (uvec j)) - B j) = Fin.append (fun i => T (U (uvec i)) - b i) 0 := by
    funext j
    induction j using Fin.addCases with
    | left i => rw [hU'c, hB, Fin.append_left, Fin.append_left]
    | right l => rw [hU'z, hB, Fin.append_right, Fin.append_right]; simp
  have e2 : (fun j => T (U' (uvec j)) - ((∑ j, a j j) / (n + k : ℕ)) • U' (uvec j)) =
      Fin.append (fun i => T (U (uvec i)) - ((∑ j, a j j) / (n + k : ℕ)) • U (uvec i)) 0 := by
    funext j
    induction j using Fin.addCases with
    | left i => rw [hU'c, Fin.append_left]
    | right l => rw [hU'z, Fin.append_right]; simp
  rw [e1, e2, ell_append_zero, ell_append_zero] at key
  exact key

end NormAttainment.Nuclear.Scal
