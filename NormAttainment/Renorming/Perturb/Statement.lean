module

public import NormAttainment.Renorming.Bad
public import NormAttainment.Renorming.MeanErgodic
public import NormAttainment.Renorming.Perturb.Exclude
public import NormAttainment.Renorming.Perturb.Families

/-!
# The perturbation theorem: bad norms are nowhere dense (interface)

This file states the interface theorem `exists_near_not_isBad`: near every preliminary norm
there is a norm with a whole neighbourhood free of bad norms. It is the content of the
subsections "A local test", "Two partitions and the choice of scales", "The finite families",
"The new unit ball" and "Excluding large evaluations" of the draft, and it is the only input of
`exists_renorming_attaining` that is not proved in `NormAttainment/Renorming`.

## Conventions

* The reference norm `‖·‖₀` of the draft is the given norm `‖·‖` of `X`
  (`EquivNorm.ref 𝕜 X`), and the preliminary norm is taken in the open set of norms at distance
  less than `log 2` from it, so that `N x ≤ 2 ‖x‖` and `‖x‖ ≤ 2 N x`
  (`EquivNorm.le_two_mul_of_dist_ref_lt_log_two`). The metric on norms is
  `d(N, M) = sup_{x ≠ 0} |log (N x / M x)|` (`EquivNorm.dist_le_iff`,
  `EquivNorm.le_exp_mul_of_dist_lt`, `EquivNorm.dist_le_log_of_le`).
* Dual norms, operator norms and attainment: `EquivNorm.dual`, `EquivNorm.opNorm`,
  `EquivNorm.IsAttaining` (`NormAttainment.Renorming.Norms.Dual`).
* The preliminary norm `N` satisfies the generic preliminary properties of
  `NormAttainment.Renorming.Generic.Main`: `N` is uniformly Kadec–Klee for weak convergence,
  `N*` (`N.dual`) is uniformly Kadec–Klee for weak-star convergence, and `N` satisfies the
  rotundity condition (renorm:rot) with respect to `J` in uniform form (`EquivNorm.IsRotund`;
  its sequential form is `EquivNorm.IsRotund.tendsto_zero`).
* Bad norms are defined in `NormAttainment.Renorming.Bad` (`EquivNorm.IsBad`,
  `EquivNorm.IsBadFor`): conditions (renorm:class), (renorm:sep), (renorm:bad), with weak-star
  convergence in (renorm:bad) (equivalent to weak convergence since `X` is reflexive, see
  `weakTendsto_of_weakStarTendsto`).

## Outline of the proof in the draft

1. *A local test.* There are `s > 0`, `0 < θ < b / 100`, `0 < ρ < b / 100` such that for every
   `T = λ + K` with (renorm:sep), `|λ| ≤ 1 - 4 b`, `‖T‖_N ≤ 1 + s`: (1) a weakly convergent
   sequence `y_i ⇀ y` in the `N`-ball paired against `g_i ⇀ g` in the `N*`-ball with
   `N*(g) ≤ 1 - b / 2` and `liminf |g_i (T y_i)| ≥ 1 - s` has `N y ≤ 1 - 4 θ` (primal uniform
   Kadec–Klee property); (2) every parameter `p = (x, f, a)` in the weak closure `𝒲` of
   `{(y, g, g y)}` with `N x ≤ 1 - θ` and `|W(p)(T)| ≥ 1 - s`, `W(p) = x ⊗ f + (a - f x) z`,
   lies in `𝒫 = {N x, N* f, |a| ≤ 1 - ρ, |a - f x| ≥ ρ}` (dual uniform Kadec–Klee property for
   the first bounds, (renorm:rot) together with (renorm:sep) and `d(N, ‖·‖₀) < log 2` for
   `|a| ≤ 1 - ρ`: there `N(K_i y_i) ≥ 4 b - o(1)`, hence `‖K_i y_i‖ ≥ 2 b - o(1) ≥ b` and
   `‖y_i‖ ≤ 2 ≤ 4`, so (renorm:sep) applies).
2. *Two partitions and the choice of scales.* `H(p) = 1 - (‖x‖ + ‖f‖) / 20` drops by
   `κ(r)` along sequences of parameters escaping `r / 4`-balls (renorm:drop); scales
   `δ, γ, r, κ, d, η` are chosen in this order; `𝒫` is partitioned into regions of diameter
   `r` and cells of diameter `d`.
3. *The finite families.* For each region a finite distribution of residual pairs
   `(u_i, v_i)` with (renorm:res), (renorm:mazur), (renorm:abs), and for each cell a finite
   distribution of code pairs `(e_j, e_j*)` with (renorm:code), obtained from weakly null
   sequences, the trace functional `z` (`HasScalarTrace`) and Mazur's lemma.
4. *The new unit ball.* `B' = closed absolutely convex hull ((B ∩ V°) ∪ U)` with `U`, `V` the
   scaled lifts (renorm:lift); `N'` is its gauge, `d(N', N) ≤ log (1 + 1.1 δ)`, and
   `‖W(p)‖_{π'} ≤ A(p)^{-2} + O(η + d)` for all `p ∈ 𝒫` (renorm:gain).
5. *Excluding large evaluations.* A bad `M` with `d(M, N') < ξ` produces pairs
   `(y_i, g_i)` with (renorm:large), and a case analysis on the types of `y_i`, `g_i` contradicts
   (renorm:gain), (renorm:drop) or the local test.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Bad norms are nowhere dense** (subsections "A local test" through "Excluding large
evaluations" of the draft).

Let `X` be an infinite-dimensional separable reflexive Banach space in which every operator is a
scalar plus a compact operator and which has a scalar trace `z`, let `J : X → H` be a compact
injective operator into an inner product space, and let `N` be a preliminary norm: `N` and `N*`
are uniformly Kadec–Klee (weak, resp. weak-star convergence), `N` satisfies (renorm:rot) for `J`,
and `d(N, ‖·‖) < log 2`. Then for all `0 < b < 1 / 10`, `a₀ > 0` and `ε > 0` there is a norm `N'`
with `d(N', N) < ε` and a radius `ξ > 0` such that no norm `M` with `d(M, N') < ξ` is bad at
`(b, a₀)`. -/
theorem exists_near_not_isBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) (hN₂ : IsUKK N.dual WeakStarTendsto)
    (hN₃ : N.IsRotund J) (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N < ε ∧
      ∃ ξ > 0, ∀ M : EquivNorm 𝕜 X, dist M N' < ξ → ¬ M.IsBad J b a₀ := by
  -- blueprint `blueprint/Perturb.md`, §12; compactness and injectivity of `J` and `b < 1 / 10`
  -- are not needed
  obtain ⟨z, -, hz1, hzK⟩ := id hz
  have hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    exact norm_le_opNorm hX hinf N c hK
  -- the local test (§3)
  obtain ⟨θ, hθ, hθ4, hloc₁⟩ := exists_localTest₁ N hN₁ hb₀
  obtain ⟨s, hs, hsb, hsθ, ρ, hρ, hρθ, hloc₂⟩ :=
    exists_localTest₂ (J := J) hN₂ hN₃ hN₀ hz1 hzK hb₀ ha₀ hθ
  -- the scales (§5)
  set δ : ℝ := min (ρ * θ * s / 1000) (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set γ : ℝ := (δ * ρ / 1000) ^ 2 with hγdef
  have hγ : 0 < γ := by positivity
  set r : ℝ := γ * ρ ^ 2 / 1000 with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨κ₀, hκ₀, hdrop⟩ := exists_drop N hN₁ hN₂ hr
  set κ : ℝ := min κ₀ (1 / 100) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  set d : ℝ := δ * κ * γ * ρ ^ 2 / 10000 with hddef
  have hd : 0 < d := by positivity
  have hC : Choice θ s ρ δ γ r κ d d d :=
    { θ_pos := hθ, θ_le := hθ4, s_pos := hs, s_le := hsθ, ρ_pos := hρ, ρ_le := hρθ,
      δ_pos := hδ, δ_le := min_le_left _ _, γ_pos := hγ,
      sqrt_γ_le := by rw [hγdef, Real.sqrt_sq (by positivity)],
      r_pos := hr, r_le := le_rfl, κ_pos := hκ, κ_le := min_le_right _ _,
      d_pos := hd, d_le := le_rfl, η_pos := hd, η_le := le_rfl, ξ_pos := hd, ξ_le := le_rfl }
  -- the scheme (§6, §7) and the new norm (§8, §9)
  obtain ⟨P⟩ := exists_partition hX N ρ hr hd
  obtain ⟨F⟩ := exists_families hinf hX hT hz hz1 hzK hzN P hd
  refine ⟨F.newNorm δ γ, ?_, d, hd, fun M hM hbad => ?_⟩
  · calc dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) := F.dist_newNorm_le hC
      _ ≤ 11 / 10 * δ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 11 / 10 * δ by positivity)
          linarith
      _ < ε := by
          have := min_le_right (ρ * θ * s / 1000) (ε / 2)
          linarith
  · -- the exclusion (§11)
    obtain ⟨c, K, hbad⟩ := hbad
    exact Standing.not_isBadFor (F := F) (J := J) (b := b) (a₀ := a₀) (θ := θ) (s := s)
      (δ := δ) (γ := γ) (κ := κ) (ξ := d)
      { reflexive := hX, scalarPlusCompact := hT, choice := hC, z_id := hz1,
        z_compact := hzK, norm_z_le := hzN, test₁ := hloc₁ s hs.le hsb, test₂ := hloc₂,
        drop := hdrop.mono (min_le_left _ _) } hM hbad

end NormAttainment
