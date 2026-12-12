module

public import NormAttainment.Nuclear.Nuc.MixedStep

/-!
# Lemma `mixed` and Lemma `repdual`

Blueprint `blueprint/Nuclear.md`, §2.4 and §4.1.

* `hasRep_dual`: `g(X) ≤ G` gives (rep) for `X*` with constant `G` (Hahn–Banach on the first
  Walsh chaos of `L₁({±1}ⁿ; X)`, whose dual is `L∞({±1}ⁿ; X*)`).
* `exists_mixed`: if `Z, W` satisfy (rep) with constants `L₁, L₂ ≥ 1` and `K = L₁ L₂`, then
  `∑ᵢ Ueᵢ ⊗ Veᵢ` is represented by a series `∑ⱼ zⱼ ⊗ wⱼ` of cost `≤ 4 K^{3/2} ‖U‖ ‖V‖` (coupled
  cubes with correlation `t = 1/(2√K)`, iteration on the higher odd Walsh levels). The iteration
  need not terminate and the residuals only tend to zero against products `f ⊗ h`
  (Cauchy–Schwarz), so the identity is stated for `f ∈ Z*`, `h ∈ W*` only, exactly as in the
  draft's (weakidentity); this is all that the nuclearity argument uses.

## Proof of `hasRep_dual`

Let `U : ℓ₂ⁿ → X*` and `G₀ = max G 0`. On the space of all functions `φ : {±1}ⁿ → X` (a plain
real vector space) put the sublinear functional `N φ = G₀ ‖U‖ 2⁻ⁿ ∑_ε ‖φ ε‖` (the `L₁` norm) and
the linear functional `Λ φ = ∑ᵢ (U eᵢ)(𝔼 εᵢ φ(ε))`. On the first chaos `Φ x = (ε ↦ ∑ᵢ εᵢ xᵢ)`
orthogonality of the Rademacher functions gives `Λ (Φ x) = ∑ᵢ (U eᵢ)(xᵢ)`, and (g) applied to
`A = coordMap U : x ↦ ((U eᵢ)(x))ᵢ`, which has `‖A‖ ≤ ‖U‖`, gives `|Λ (Φ x)| ≤ N (Φ x)`.
Hahn–Banach (`exists_extension_of_le_sublinear`) extends `Λ` from the range of `Φ` to a linear
`g ≤ N`, hence `|g| ≤ N`. Put `p(ε)(x) = 2ⁿ g(δ_ε x)` (`δ_ε x` is `x` at `ε` and `0` elsewhere);
then `‖p ε‖ ≤ G₀ ‖U‖` and `𝔼 εᵢ p(ε)(x) = g(Φ(xeᵢ)) = (U eᵢ)(x)`. If `G < 0` this forces `p = 0`,
hence `U = 0`, and the bound `‖p ε‖ ≤ G ‖U‖` holds as well.

## Proof of `exists_mixed`

Put `K = L₁ L₂ ≥ 1` and `t = 1/(2√K) ∈ (0, 1]`, so that `t² K = 1/4`. One step
(`mixed_step`, `Nuc/MixedStep.lean`) takes a state `(m, U, V)`, represents `U, V` by (rep) with
`‖p‖∞ ≤ L₁ ‖U‖`, `‖q‖∞ ≤ L₂ ‖V‖`, couples the cubes with correlation `t`, and returns elementary
terms of cost `≤ K ‖U‖ ‖V‖ / t` together with a residual state `(m', U', V')` with
`‖U'‖ ≤ t L₁ ‖U‖`, `‖V'‖ ≤ t L₂ ‖V‖` and, for all `f, h`,
`∑ᵢ f(U eᵢ) h(V eᵢ) = ∑ f(z) h(w) + ∑ⱼ f(U' eⱼ) h(V' eⱼ)`. Iterating from `(n, U, V)` gives
states with `‖Uₖ‖ ‖Vₖ‖ ≤ 4⁻ᵏ ‖U‖ ‖V‖`, so the costs sum to at most
`(4/3) K ‖U‖ ‖V‖ / t = (8/3) K^{3/2} ‖U‖ ‖V‖`. The terms of all steps form a summable family on
`ℕ × ℕ`, flattened by `Nat.pairEquiv`. Tested with `f, h`, the family is absolutely summable;
its row sums telescope (`∑_{k<N} = T₀ - T_N` with `Tₖ` the tested tensor of the `k`-th state),
and `|T_N| ≤ ‖f‖ ‖h‖ 4⁻ᴺ ‖U‖ ‖V‖ → 0` by Cauchy–Schwarz (`abs_sum_pairing_le`).
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace NormAttainment.Nuclear

/-- **Lemma `repdual`.** -/
theorem hasRep_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : ℝ}
    (hG : HasG X G) : HasRep (StrongDual ℝ X) G := by
  intro n U
  classical
  set G₀ : ℝ := max G 0 with hG₀
  have hG₀0 : 0 ≤ G₀ := le_max_right _ _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- the first chaos: `x ↦ (ε ↦ ∑ εᵢ xᵢ)`
  let Φ : (Fin n → X) →ₗ[ℝ] ((Fin n → Bool) → X) :=
    LinearMap.pi fun ε => ∑ i, rad i ε • (LinearMap.proj i : (Fin n → X) →ₗ[ℝ] X)
  have hΦ : ∀ x ε, Φ x ε = ∑ i, rad i ε • x i := by
    intro x ε
    simp [Φ]
  -- the functional `φ ↦ ∑ᵢ (U eᵢ)(𝔼 εᵢ φ)`
  let Λ : ((Fin n → Bool) → X) →ₗ[ℝ] ℝ :=
    ∑ i, ∑ ε, (((2 : ℝ) ^ n)⁻¹ * rad i ε) •
      ((U (uvec i)).toLinearMap ∘ₗ (LinearMap.proj ε : ((Fin n → Bool) → X) →ₗ[ℝ] X))
  have hΛ : ∀ φ, Λ φ = ((2 : ℝ) ^ n)⁻¹ * ∑ i, ∑ ε, rad i ε * U (uvec i) (φ ε) := by
    intro φ
    simp [Λ, mul_sum, mul_assoc]
  have hΛΦ : ∀ x, Λ (Φ x) = ∑ i, U (uvec i) (x i) := by
    intro x
    rw [hΛ]
    simp_rw [hΦ, map_sum, map_smul, smul_eq_mul]
    have h1 : ∀ i, ∑ ε, rad i ε * ∑ j, rad j ε * U (uvec i) (x j) =
        2 ^ n * U (uvec i) (x i) := by
      intro i
      simp_rw [mul_sum]
      rw [sum_comm]
      simp_rw [← mul_assoc, ← sum_mul, sum_rad_mul_rad, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true]
    simp_rw [h1, ← mul_sum]
    field_simp
  -- the sublinear bound `N φ = G₀ ‖U‖ 𝔼 ‖φ‖`
  set C : ℝ := G₀ * ‖U‖ * ((2 : ℝ) ^ n)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  let N : ((Fin n → Bool) → X) → ℝ := fun φ => C * ∑ ε, ‖φ ε‖
  have hNhom : ∀ c : ℝ, 0 < c → ∀ φ, N (c • φ) = c * N φ := by
    intro c hc φ
    simp only [N, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, ← mul_sum]
    ring
  have hNadd : ∀ φ ψ, N (φ + ψ) ≤ N φ + N ψ := by
    intro φ ψ
    simp only [N, Pi.add_apply, ← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => norm_add_le _ _) hC0
  -- the bound on the first chaos, from `g(X) ≤ G`
  have hbound : ∀ x, |Λ (Φ x)| ≤ N (Φ x) := by
    intro x
    rw [hΛΦ]
    have h := hG n (coordMap U) x
    simp only [coordMap_apply] at h
    have hr : radNorm x = ((2 : ℝ) ^ n)⁻¹ * ∑ ε, ‖Φ x ε‖ := by
      simp [radNorm, avg_cube, hΦ]
    have hr0 : 0 ≤ radNorm x := by rw [hr]; positivity
    have hGA : G * ‖coordMap U‖ ≤ G₀ * ‖U‖ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_coordMap_le U) hG₀0)
    calc |∑ i, U (uvec i) (x i)| ≤ G * ‖coordMap U‖ * radNorm x := h
      _ ≤ G₀ * ‖U‖ * radNorm x := mul_le_mul_of_nonneg_right hGA hr0
      _ = N (Φ x) := by rw [hr]; simp only [N, C]; ring
  -- Hahn–Banach
  let f : ((Fin n → Bool) → X) →ₗ.[ℝ] ℝ := ⟨LinearMap.range Φ, Λ ∘ₗ (LinearMap.range Φ).subtype⟩
  obtain ⟨g, hgf, hgN⟩ := exists_extension_of_le_sublinear f N hNhom hNadd (by
    rintro ⟨φ, x, rfl⟩
    exact (le_abs_self _).trans (hbound x))
  have hgΦ : ∀ x, g (Φ x) = ∑ i, U (uvec i) (x i) := by
    intro x
    rw [← hΛΦ]
    exact hgf ⟨Φ x, x, rfl⟩
  have hgabs : ∀ φ, |g φ| ≤ N φ := by
    intro φ
    refine abs_le.2 ⟨?_, hgN φ⟩
    have h1 := hgN (-φ)
    have hN : N (-φ) = N φ := by simp [N]
    rw [map_neg, hN] at h1
    linarith
  have hsingle : ∀ (ε : Fin n → Bool) (x : X), N (Pi.single ε x) = C * ‖x‖ := by
    intro ε x
    simp only [N]
    congr 1
    rw [sum_eq_single ε]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  -- the function `p`
  let p : (Fin n → Bool) → StrongDual ℝ X := fun ε =>
    LinearMap.mkContinuous (((2 : ℝ) ^ n) • (g ∘ₗ LinearMap.single ℝ (fun _ => X) ε))
      (G₀ * ‖U‖) (by
        intro x
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.coe_single, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_of_pos h2n]
        calc 2 ^ n * |g (Pi.single ε x)| ≤ 2 ^ n * (C * ‖x‖) := by
              rw [← hsingle]
              exact mul_le_mul_of_nonneg_left (hgabs _) h2n.le
          _ = G₀ * ‖U‖ * ‖x‖ := by rw [hC]; field_simp)
  have hp : ∀ ε x, p ε x = 2 ^ n * g (Pi.single ε x) := fun ε x => rfl
  have hid : ∀ i, U (uvec i) = avg (fun ε => rad i ε • p ε) := by
    intro i
    ext x
    rw [avg_apply, avg_cube]
    simp only [FunLike.coe_smul, Pi.smul_apply, hp, smul_eq_mul]
    have h1 : ∑ ε : Fin n → Bool, rad i ε • (Pi.single ε x : (Fin n → Bool) → X) =
        Φ (Pi.single i x) := by
      funext ε'
      rw [hΦ, Finset.sum_apply ε']
      simp [Pi.single_apply]
    have h2 : ∑ ε : Fin n → Bool, rad i ε * (2 ^ n * g (Pi.single ε x)) =
        2 ^ n * g (Φ (Pi.single i x)) := by
      rw [← h1, map_sum, mul_sum]
      refine sum_congr rfl fun ε _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    have h3 : ∑ j, U (uvec j) ((Pi.single i x : Fin n → X) j) = U (uvec i) x := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [h2, hgΦ, h3]
    field_simp
  have hpn : ∀ ε, ‖p ε‖ ≤ G₀ * ‖U‖ := fun ε =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ⟨p, fun ε => ?_, hid⟩
  rcases le_or_gt 0 G with hG0 | hG0
  · have h1 := hpn ε
    rwa [hG₀, max_eq_left hG0] at h1
  · have hG₀z : G₀ = 0 := max_eq_right hG0.le
    have hp0 : ∀ ε, p ε = 0 := fun ε => norm_le_zero_iff.1 (by simpa [hG₀z] using hpn ε)
    have hU : U = 0 := clm_ext_uvec fun i => by rw [hid i]; simp [hp0, avg]
    simp [hU, hp0]

/-- **Lemma `mixed`.** -/
theorem exists_mixed {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {L₁ L₂ : ℝ} (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂)
    (hZ : HasRep Z L₁) (hW : HasRep W L₂) {n : ℕ} (U : EuclideanSpace ℝ (Fin n) →L[ℝ] Z)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] W) :
    ∃ (z : ℕ → Z) (w : ℕ → W), Summable (fun j => ‖z j‖ * ‖w j‖) ∧
      ∑' j, ‖z j‖ * ‖w j‖ ≤ 4 * (L₁ * L₂) * Real.sqrt (L₁ * L₂) * ‖U‖ * ‖V‖ ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        HasSum (fun j => f (z j) * h (w j)) (∑ i, f (U (uvec i)) * h (V (uvec i))) := by
  set K : ℝ := L₁ * L₂ with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le h1 h2
  have hsK : 1 ≤ √K := Real.one_le_sqrt.2 hK1
  set t : ℝ := (2 * √K)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have htK : t * L₁ * (t * L₂) = 1 / 4 := by
    have : t * L₁ * (t * L₂) = t ^ 2 * K := by rw [hK]; ring
    rw [this, ht, inv_pow, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp
    norm_num
  have hKt : K / t = 2 * K * √K := by rw [ht]; field_simp
  choose nx zz ww hsum hcost hnU hnV hid using
    fun s : MState Z W => mixed_step hZ hW ht0 ht1 s
  let st : ℕ → MState Z W := fun k => nx^[k] ⟨n, U, V⟩
  have hst : ∀ k, st (k + 1) = nx (st k) := fun k => Function.iterate_succ_apply' nx k _
  have hprod : ∀ k, ‖(st k).2.1‖ * ‖(st k).2.2‖ ≤ (1 / 4) ^ k * (‖U‖ * ‖V‖) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, one_mul]; exact le_rfl
    | succ k ih =>
      rw [hst]
      calc ‖(nx (st k)).2.1‖ * ‖(nx (st k)).2.2‖
          ≤ (t * (L₁ * ‖(st k).2.1‖)) * (t * (L₂ * ‖(st k).2.2‖)) :=
            mul_le_mul (hnU _) (hnV _) (norm_nonneg _) (by positivity)
        _ = (t * L₁ * (t * L₂)) * (‖(st k).2.1‖ * ‖(st k).2.2‖) := by ring
        _ ≤ 1 / 4 * ((1 / 4) ^ k * (‖U‖ * ‖V‖)) := by rw [htK]; gcongr
        _ = (1 / 4) ^ (k + 1) * (‖U‖ * ‖V‖) := by ring
  have hcostk : ∀ k, ∑' j, ‖zz (st k) j‖ * ‖ww (st k) j‖ ≤
      K / t * (‖U‖ * ‖V‖) * (1 / 4) ^ k := by
    intro k
    calc ∑' j, ‖zz (st k) j‖ * ‖ww (st k) j‖
        ≤ L₁ * ‖(st k).2.1‖ * (L₂ * ‖(st k).2.2‖) / t := hcost _
      _ = K / t * (‖(st k).2.1‖ * ‖(st k).2.2‖) := by rw [hK]; ring
      _ ≤ K / t * ((1 / 4) ^ k * (‖U‖ * ‖V‖)) :=
          mul_le_mul_of_nonneg_left (hprod k) (by positivity)
      _ = K / t * (‖U‖ * ‖V‖) * (1 / 4) ^ k := by ring
  have hgeo : Summable (fun k : ℕ => K / t * (‖U‖ * ‖V‖) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  -- the double family of costs
  let F : ℕ × ℕ → ℝ := fun p => ‖zz (st p.1) p.2‖ * ‖ww (st p.1) p.2‖
  have hF0 : 0 ≤ F := fun p => by positivity
  have hFrow : Summable (fun k => ∑' j, F (k, j)) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg fun j => hF0 (k, j)) hcostk hgeo
  have hFs : Summable F := (summable_prod_of_nonneg hF0).2 ⟨fun k => hsum (st k), hFrow⟩
  have hFt : ∑' p, F p ≤ 4 * K * √K * ‖U‖ * ‖V‖ := by
    rw [hFs.tsum_prod]
    calc ∑' k, ∑' j, F (k, j) ≤ ∑' k : ℕ, K / t * (‖U‖ * ‖V‖) * (1 / 4 : ℝ) ^ k :=
          hFrow.tsum_le_tsum hcostk hgeo
      _ = K / t * (‖U‖ * ‖V‖) * (4 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ ≤ 4 * K * √K * ‖U‖ * ‖V‖ := by
          rw [hKt]
          have : 0 ≤ K * √K * (‖U‖ * ‖V‖) := by positivity
          nlinarith
  -- flatten along `ℕ ≃ ℕ × ℕ`
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun N => zz (st (e N).1) (e N).2, fun N => ww (st (e N).1) (e N).2, ?_, ?_, ?_⟩
  · exact (e.summable_iff (f := F)).2 hFs
  · exact (e.tsum_eq F).trans_le hFt
  · intro f h
    let g : ℕ × ℕ → ℝ := fun p => f (zz (st p.1) p.2) * h (ww (st p.1) p.2)
    have hg : Summable g := by
      refine Summable.of_norm_bounded (hFs.mul_left (‖f‖ * ‖h‖)) fun p => ?_
      simp only [g, F, norm_mul]
      calc ‖f (zz (st p.1) p.2)‖ * ‖h (ww (st p.1) p.2)‖
          ≤ (‖f‖ * ‖zz (st p.1) p.2‖) * (‖h‖ * ‖ww (st p.1) p.2‖) :=
            mul_le_mul (f.le_opNorm _) (h.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖f‖ * ‖h‖ * (‖zz (st p.1) p.2‖ * ‖ww (st p.1) p.2‖) := by ring
    have hrow : ∀ k, HasSum (fun j => g (k, j)) ((st k).pair f h - (st (k + 1)).pair f h) := by
      intro k
      rw [hst]
      exact hid (st k) f h
    have hG := hg.hasSum.prod_fiberwise hrow
    have hpair0 : Tendsto (fun N => (st N).pair f h) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N * (‖f‖ * ‖h‖ * (‖U‖ * ‖V‖))) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).mul_const (‖f‖ * ‖h‖ * (‖U‖ * ‖V‖))
      refine squeeze_zero_norm (fun N => ?_) h0
      rw [Real.norm_eq_abs]
      calc |(st N).pair f h| ≤ ‖f‖ * ‖h‖ * (‖(st N).2.1‖ * ‖(st N).2.2‖) :=
            abs_MState_pair_le _ f h
        _ ≤ ‖f‖ * ‖h‖ * ((1 / 4) ^ N * (‖U‖ * ‖V‖)) :=
            mul_le_mul_of_nonneg_left (hprod N) (by positivity)
        _ = (1 / 4) ^ N * (‖f‖ * ‖h‖ * (‖U‖ * ‖V‖)) := by ring
    have hlim : Tendsto (fun N => ∑ k ∈ range N, ((st k).pair f h - (st (k + 1)).pair f h))
        atTop (𝓝 ((st 0).pair f h)) := by
      simp_rw [sum_range_sub']
      simpa using (tendsto_const_nhds (x := (st 0).pair f h)).sub hpair0
    have heq : ∑' p, g p = (st 0).pair f h := tendsto_nhds_unique hG.tendsto_sum_nat hlim
    have h0 : (st 0).pair f h = ∑ i, f (U (uvec i)) * h (V (uvec i)) := rfl
    have hgs : HasSum g (∑ i, f (U (uvec i)) * h (V (uvec i))) := by
      rw [← h0, ← heq]
      exact hg.hasSum
    exact (e.hasSum_iff (f := g)).2 hgs

end NormAttainment.Nuclear
