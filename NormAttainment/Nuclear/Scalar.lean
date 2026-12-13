module

public import NormAttainment.Nuclear.Scal.Finite

/-!
# Proposition `scalar`: extracting a single scalar

Blueprint `blueprint/Nuclear.md`, §6.2. Write `T Jₘ = Jₘ Aₘ + Dₘ` with `ℓ(Dₘ) ≤ M` (closest points
in `ran Jₘ`), so `‖Aₘ‖ ≤ √3 (1 + M)`; let `λ` be a limit point of `tr(Aₘ)/m`. For a contraction
`U` with columns in a stage `E m₀` and `W = U + Jₘ R` (`R` a signed permutation),
`dist(x, ran W) ≥ ‖x‖/√3` on `E m`; (dist) gives `ℓ(Bₘ - U R⁻¹AₘR) ≤ √3 (3M + o(1))`, and averaging
over signed permutations (`𝔼 R⁻¹ A R = (tr A / m) I`) gives `ℓ(T U - λ U) ≤ 3 √3 M`.

## Proof, as formalized

The finite-dimensional steps are in `NormAttainment/Nuclear/Scal/` (`Average.lean`,
`Finite.lean`); here `ℓ(v) = (∑ ‖vᵢ‖²)^{1/2}` is `Scal.ell`.

1. *Decompositions* (`Scal.exists_decomp`): `T Jₘ eⱼ = Jₘ aₘⱼ + Dₘⱼ` with `ℓ(Dₘ) ≤ M`.
2. *The scalars.* `λₘ = (∑ⱼ aₘⱼ(j)) / m`. Each diagonal entry satisfies
   `|aₘⱼ(j)| ≤ ‖aₘⱼ‖ ≤ √3 ‖Jₘ aₘⱼ‖ = √3 ‖T Jₘ eⱼ - Dₘⱼ‖ ≤ √3 (1 + M)`, hence
   `|λₘ| ≤ √3 (1 + M)`, and a subsequence `λ_{φ k}` converges to some `c` with
   `|c| ≤ √3 (1 + M)` (Bolzano–Weierstrass).
3. *Contractions with columns in a stage `E m₀`.* Given `δ > 0`, density of `⋃ E m` gives
   `bᵢ` in a common stage `E m₁` with `ℓ(T U - b) ≤ δ`. For `φ k ≥ max(n, m₀, m₁)` write
   `φ k = n + l`; the padded estimate (`Scal.padded_estimate`) gives
   `ℓ(T U - λ_{φ k} U) ≤ δ + √3 (3M + δ)`. Let `k → ∞` (continuity in the scalar), then `δ → 0`:
   `ℓ(T U - c U) ≤ 3√3 M`.
4. *All contractions.* Choose `bᵢ ∈ ⋃ E m` with `‖U eᵢ - bᵢ‖ < η` and put
   `s = ∑ ‖bᵢ - U eᵢ‖ ≤ n η` and `V = (1 + s)⁻¹ (U + ofCols (b - U e))`, a contraction with
   columns `(1 + s)⁻¹ bᵢ` in a stage. Then `‖U eᵢ - V eᵢ‖ ≤ s + η ≤ (n + 1) η` and
   `‖(T - c)(U eᵢ - V eᵢ)‖ ≤ (1 + |c|)(n + 1) η`, so step 3 for `V` gives
   `ℓ(T U - c U) ≤ 3√3 M + n (1 + |c|)(n + 1) η`; let `η → 0`.
5. *Scaling.* For `W ≠ 0` apply step 4 to `W/‖W‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

open Scal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Proposition `scalar`.** Every contraction is a scalar plus a `2`-summing operator. -/
theorem exists_scalar {M : ℝ} (hM : 0 ≤ M) (hd : HasDistBound X M) {E : ℕ → Submodule ℝ X}
    (hmono : Monotone E) (hdense : Dense (⋃ m, (E m : Set X)))
    {J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X}
    (hJ : ∀ m h, ‖h‖ / Real.sqrt 3 ≤ ‖J m h‖ ∧ ‖J m h‖ ≤ ‖h‖)
    (hsum : ∀ m, ∀ x ∈ E m, ∀ h, ‖x + J m h‖ = ‖x‖ + ‖J m h‖) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) :
    ∃ c : ℝ, |c| ≤ Real.sqrt 3 * (1 + M) ∧
      HasPi2Bound (T - c • ContinuousLinearMap.id ℝ X) (3 * Real.sqrt 3 * M) := by
  have h3 : 0 < √3 := by positivity
  -- Step 1: the decompositions `T Jₘ eⱼ = Jₘ aₘⱼ + Dₘⱼ`
  choose a D hTJ hD using fun m => exists_decomp hd hT (hJ m)
  set lam : ℕ → ℝ := fun m => (∑ j, a m j j) / m with hlam
  set K : ℝ := √3 * (1 + M) with hK
  have hK0 : 0 ≤ K := by positivity
  -- Step 2: the scalars are bounded
  have hdiag : ∀ m j, |a m j j| ≤ K := by
    intro m j
    have h1 : |a m j j| ≤ ‖a m j‖ := by
      have := PiLp.norm_apply_le (a m j) j
      rwa [Real.norm_eq_abs] at this
    have h2 : ‖a m j‖ ≤ √3 * ‖J m (a m j)‖ := by
      have := (hJ m (a m j)).1
      rw [div_le_iff₀ h3] at this
      linarith
    have hDj : ‖D m j‖ ≤ M := by
      have : ‖D m j‖ ^ 2 ≤ M ^ 2 :=
        (Finset.single_le_sum (f := fun j => ‖D m j‖ ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)).trans (hD m)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 this
    have h4 : ‖J m (a m j)‖ ≤ 1 + M := by
      have hJa : J m (a m j) = T (J m (uvec j)) - D m j := by rw [hTJ, add_sub_cancel_right]
      rw [hJa]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hDj)
      calc ‖T (J m (uvec j))‖ ≤ ‖T‖ * ‖J m (uvec j)‖ := T.le_opNorm _
        _ ≤ 1 * 1 :=
            mul_le_mul hT ((hJ m _).2.trans (norm_uvec j).le) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |a m j j| ≤ ‖a m j‖ := h1
      _ ≤ √3 * ‖J m (a m j)‖ := h2
      _ ≤ √3 * (1 + M) := mul_le_mul_of_nonneg_left h4 h3.le
  have hlamK : ∀ m, lam m ∈ Set.Icc (-K) K := by
    intro m
    rw [Set.mem_Icc, ← abs_le]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa [hlam] using hK0
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      simp only [hlam]
      rw [abs_div, abs_of_pos hm', div_le_iff₀ hm']
      calc |∑ j, a m j j| ≤ ∑ j, |a m j j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, K := Finset.sum_le_sum fun j _ => hdiag m j
        _ = K * m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  -- a limit point of the scalars
  obtain ⟨c, hc, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hlamK
  refine ⟨c, abs_le.2 hc, ?_⟩
  -- the approximation of finitely many vectors in a common stage
  have happrox : ∀ (n : ℕ) (v : Fin n → X) (η : ℝ), 0 < η →
      ∃ (m₁ : ℕ) (b : Fin n → X), (∀ i, b i ∈ E m₁) ∧ ∀ i, ‖v i - b i‖ < η := by
    intro n v η hη
    have h1 : ∀ i, ∃ m, ∃ b ∈ E m, dist (v i) b < η := by
      intro i
      obtain ⟨b, hb, hdist⟩ := hdense.exists_dist_lt (v i) hη
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hb
      exact ⟨m, b, hm, hdist⟩
    choose mi b hbE hbd using h1
    refine ⟨Finset.univ.sup mi, b, fun i => hmono (Finset.le_sup (Finset.mem_univ i)) (hbE i),
      fun i => ?_⟩
    rw [← dist_eq_norm]
    exact hbd i
  -- Step 3: contractions with columns in a stage
  have hstage : ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X), ‖U‖ ≤ 1 → ∀ m₀,
      (∀ i, U (uvec i) ∈ E m₀) →
        ell (fun i => T (U (uvec i)) - c • U (uvec i)) ≤ 3 * √3 * M := by
    intro n U hU m₀ hUE
    have hfun : ∀ t : ℝ, (fun i => T (U (uvec i)) - t • U (uvec i)) =
        (fun i => T (U (uvec i))) - t • fun i => U (uvec i) := fun t => by
      funext i
      simp
    have hcont : Continuous fun t : ℝ => ell (fun i => T (U (uvec i)) - t • U (uvec i)) := by
      simp only [hfun, ell, WithLp.toLp_sub, WithLp.toLp_smul]
      fun_prop
    have hδ : ∀ δ > 0,
        ell (fun i => T (U (uvec i)) - c • U (uvec i)) ≤ δ + √3 * (3 * M + δ) := by
      intro δ hδ
      obtain ⟨m₁, b, hbE, hbd⟩ := happrox n (fun i => T (U (uvec i))) (δ / (n + 1))
        (by positivity)
      have hell : ell (fun i => T (U (uvec i)) - b i) ≤ δ := by
        refine (ell_le_sum _).trans ?_
        calc ∑ i, ‖T (U (uvec i)) - b i‖ ≤ ∑ _i : Fin n, δ / (n + 1) :=
              Finset.sum_le_sum fun i _ => (hbd i).le
          _ = n * (δ / (n + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ δ := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
      have hev : ∀ᶠ k in atTop, ell (fun i => T (U (uvec i)) - lam (φ k) • U (uvec i)) ≤
          δ + √3 * (3 * M + δ) := by
        filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (max (max n m₀) m₁)] with k hk
        have hn : n ≤ φ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
        have hm₀ : m₀ ≤ φ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
        have hm₁ : m₁ ≤ φ k := (le_max_right _ _).trans hk
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
        rw [hl] at hm₀ hm₁
        rw [hl]
        have key := padded_estimate hM hd (hJ (n + l)) (hsum (n + l)) hT (hTJ (n + l))
          (hD (n + l)) hU (fun i => hmono hm₀ (hUE i)) (fun i => hmono hm₁ (hbE i))
        refine key.trans ?_
        gcongr
      have hlim' : Tendsto (fun k => ell (fun i => T (U (uvec i)) - lam (φ k) • U (uvec i)))
          atTop (𝓝 (ell (fun i => T (U (uvec i)) - c • U (uvec i)))) :=
        (hcont.tendsto c).comp hlim
      exact le_of_tendsto hlim' hev
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hδ (ε / (1 + √3)) (by positivity)
    have h2 : ε / (1 + √3) + √3 * (3 * M + ε / (1 + √3)) = 3 * √3 * M + ε := by
      field_simp
      ring
    linarith
  -- Step 4: all contractions
  have hcontr : ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X), ‖U‖ ≤ 1 →
      ell (fun i => T (U (uvec i)) - c • U (uvec i)) ≤ 3 * √3 * M := by
    intro n U hU
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set η : ℝ := δ / ((n + 1) ^ 2 * (1 + |c|)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨m₀, b, hbE, hbd⟩ := happrox n (fun i => U (uvec i)) η hη0
    set s : ℝ := ∑ i, ‖b i - U (uvec i)‖ with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hsη : s ≤ n * η := by
      calc s ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ => by
            rw [norm_sub_rev]; exact (hbd i).le
        _ = n * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs1 : 0 < 1 + s := by positivity
    set V : EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
      (1 + s)⁻¹ • (U + ofCols fun i => b i - U (uvec i)) with hV
    have hVn : ‖V‖ ≤ 1 := by
      rw [hV, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs1).le, inv_mul_le_iff₀ hs1, mul_one]
      exact (norm_add_le _ _).trans (add_le_add hU (norm_ofCols_le _))
    have hVe : ∀ i, V (uvec i) = (1 + s)⁻¹ • b i := by
      intro i
      simp only [hV, smul_apply, add_apply, ofCols_uvec]
      rw [add_sub_cancel]
    have hVE : ∀ i, V (uvec i) ∈ E m₀ := fun i => by
      rw [hVe]
      exact (E m₀).smul_mem _ (hbE i)
    have h1 := hstage n V hVn m₀ hVE
    have hdiff : ∀ i, ‖U (uvec i) - V (uvec i)‖ ≤ (n + 1) * η := by
      intro i
      have ht0 : 0 ≤ 1 - (1 + s)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
      have hts : 1 - (1 + s)⁻¹ ≤ s := by
        have : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp; ring
        rw [this]
        exact div_le_self hs0 (by linarith)
      have hUi : ‖U (uvec i)‖ ≤ 1 :=
        (U.le_opNorm _).trans (by rw [norm_uvec, mul_one]; exact hU)
      rw [hVe, show U (uvec i) - (1 + s)⁻¹ • b i =
          (1 - (1 + s)⁻¹) • U (uvec i) + (1 + s)⁻¹ • (U (uvec i) - b i) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0,
        Real.norm_of_nonneg (inv_pos.2 hs1).le]
      have h1 : (1 - (1 + s)⁻¹) * ‖U (uvec i)‖ ≤ s := by
        calc (1 - (1 + s)⁻¹) * ‖U (uvec i)‖ ≤ s * 1 :=
              mul_le_mul hts hUi (norm_nonneg _) hs0
          _ = s := mul_one s
      have h2 : (1 + s)⁻¹ * ‖U (uvec i) - b i‖ ≤ η := by
        calc (1 + s)⁻¹ * ‖U (uvec i) - b i‖ ≤ 1 * η :=
              mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (hbd i).le (norm_nonneg _)
                zero_le_one
          _ = η := one_mul η
      linarith
    have hS : ∀ x : X, ‖T x - c • x‖ ≤ (1 + |c|) * ‖x‖ := by
      intro x
      calc ‖T x - c • x‖ ≤ ‖T x‖ + ‖c • x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + |c| * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add ((T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hT))
              le_rfl
        _ = (1 + |c|) * ‖x‖ := by ring
    have h2 : ell (fun i => (T (U (uvec i)) - c • U (uvec i)) - (T (V (uvec i)) - c • V (uvec i)))
        ≤ δ := by
      refine (ell_le_sum _).trans ?_
      calc ∑ i, ‖(T (U (uvec i)) - c • U (uvec i)) - (T (V (uvec i)) - c • V (uvec i))‖
          ≤ ∑ _i : Fin n, (1 + |c|) * ((n + 1) * η) := Finset.sum_le_sum fun i _ => by
            rw [show (T (U (uvec i)) - c • U (uvec i)) - (T (V (uvec i)) - c • V (uvec i)) =
              T (U (uvec i) - V (uvec i)) - c • (U (uvec i) - V (uvec i)) by
                rw [map_sub, smul_sub]; abel]
            exact (hS _).trans (mul_le_mul_of_nonneg_left (hdiff i) (by positivity))
        _ = n * ((1 + |c|) * ((n + 1) * η)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ δ := by
            have hη' : (n + 1) ^ 2 * (1 + |c|) * η = δ := by
              rw [hη]; field_simp
            have hc0 : 0 ≤ |c| := abs_nonneg c
            nlinarith
    have h3 : ell (fun i => T (U (uvec i)) - c • U (uvec i)) ≤
        ell (fun i => T (V (uvec i)) - c • V (uvec i)) +
          ell (fun i => (T (U (uvec i)) - c • U (uvec i)) - (T (V (uvec i)) - c • V (uvec i))) := by
      have := ell_add_le (fun i => T (V (uvec i)) - c • V (uvec i))
        (fun i => (T (U (uvec i)) - c • U (uvec i)) - (T (V (uvec i)) - c • V (uvec i)))
      refine le_of_eq_of_le ?_ this
      congr 1
      funext i
      simp
    linarith
  -- Step 5: scaling
  intro n W
  have hSx : ∀ x, (T - c • ContinuousLinearMap.id ℝ X) x = T x - c • x := fun x => by simp
  simp only [hSx]
  rcases eq_or_ne W 0 with rfl | hW0
  · simp
  have hWpos : 0 < ‖W‖ := norm_pos_iff.2 hW0
  set U : EuclideanSpace ℝ (Fin n) →L[ℝ] X := ‖W‖⁻¹ • W with hU
  have hUn : ‖U‖ ≤ 1 := by
    rw [hU, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hWpos.ne']
  have h1 := hcontr n U hUn
  have h2 : ell (fun i => T (U (uvec i)) - c • U (uvec i)) =
      ‖W‖⁻¹ * ell (fun i => T (W (uvec i)) - c • W (uvec i)) := by
    rw [← abs_of_pos (inv_pos.2 hWpos), ← ell_smul]
    congr 1
    funext i
    simp only [hU, smul_apply, map_smul, Pi.smul_apply, smul_sub]
    rw [smul_comm c]
  rw [h2, inv_mul_le_iff₀ hWpos] at h1
  calc ∑ i, ‖T (W (uvec i)) - c • W (uvec i)‖ ^ 2
      = ell (fun i => T (W (uvec i)) - c • W (uvec i)) ^ 2 := (ell_sq _).symm
    _ ≤ (‖W‖ * (3 * √3 * M)) ^ 2 := pow_le_pow_left₀ (ell_nonneg _) h1 2
    _ = (3 * Real.sqrt 3 * M) ^ 2 * ‖W‖ ^ 2 := by ring

end NormAttainment.Nuclear
