module

public import NormAttainment.Basic.RieszC
public import NormAttainment.Basic.Weak

/-!
# Mazur's lemma with absolute values

Blueprint `blueprint/Perturb.md`, §7.2.

* `WeakTendsto.prodMk`: weak convergence in a product of normed spaces, componentwise.
* `exists_convexCombination_sum_norm_le`: a weakly null sequence `a` in a normed space `E` has,
  beyond any index, convex combinations with `∑ w_k ‖ψ (a k)‖ ≤ ε ‖ψ‖` for every `ψ ∈ E*`. The
  functions `ψ ↦ ‖ψ (a k)‖` on the weak-star compact unit ball `K` of `E*` are bounded and
  pointwise null, hence weakly null in `C(K, ℝ)` (`weakTendsto_zero_of_tendsto_pointwise`), and
  Mazur's lemma (`exists_convexCombination_norm_lt`) applies in `C(K, ℝ)`.
* `exists_convexCombination_sum_norm_le_three`: the same for three sequences in `E`, `F*`, `G*`
  at once (in `E × F* × G*`). With `E = F = X` and `G = 𝓛(X)` this gives all the Mazur conditions
  of the blueprint at once, including the conditions (renorm:abs).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Weak convergence in a product, componentwise. -/
theorem WeakTendsto.prodMk {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : ℕ → E}
    {v : ℕ → F} {x : E} {y : F} (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => (u n, v n)) (x, y) := by
  intro ψ
  have h : ∀ (a : E) (b : F), ψ (a, b) = ψ.comp (ContinuousLinearMap.inl 𝕜 E F) a +
      ψ.comp (ContinuousLinearMap.inr 𝕜 E F) b := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  simp only [h]
  exact (hu _).add (hv _)

/-- **Mazur's lemma with absolute values.** A weakly null sequence has, beyond any index, convex
combinations `∑ w_k a_k` with `∑ w_k ‖ψ (a k)‖ ≤ ε ‖ψ‖` for every functional `ψ`. -/
theorem exists_convexCombination_sum_norm_le {a : ℕ → E} (ha : WeakTendsto 𝕜 a 0) (k₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      ∀ ψ : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖ψ (a k)‖ ≤ ε * ‖ψ‖ := by
  classical
  obtain ⟨M, hM⟩ := ha.exists_norm_le
  -- the weak-star compact unit ball of `E*`
  let K : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 1)
  have hK : ∀ φ : K, ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ ≤ 1 := fun φ => by
    have h := φ.2
    rwa [Set.mem_preimage, mem_closedBall_zero_iff] at h
  -- the functions `φ ↦ ‖φ (a k)‖` on `K`
  let f : ℕ → C(K, ℝ) := fun k =>
    ⟨fun φ => ‖(φ : WeakDual 𝕜 E) (a k)‖,
      (WeakDual.continuous_eval continuous_subtypeVal (a k)).norm⟩
  have hfapp : ∀ k φ, f k φ = ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖ :=
    fun k φ => rfl
  have hf : WeakTendsto ℝ f 0 := by
    refine weakTendsto_zero_of_tendsto_pointwise (C := max M 0) (fun k => ?_) fun φ => ?_
    · refine (ContinuousMap.norm_le _ (le_max_right _ _)).2 fun φ => ?_
      rw [hfapp, norm_norm]
      calc ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖
          ≤ ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ * ‖a k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * max M 0 :=
            mul_le_mul (hK φ) ((hM k).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · have := (ha (WeakDual.toStrongDual (φ : WeakDual 𝕜 E))).norm
      simpa [hfapp] using this
  obtain ⟨s, w, hs, hw0, hw1, hsmall⟩ := exists_convexCombination_norm_lt hf k₀ hε
  -- the bound on the unit ball of `E*`
  have hsum : ∀ ψ' : StrongDual 𝕜 E, ‖ψ'‖ ≤ 1 → ∑ k ∈ s, w k * ‖ψ' (a k)‖ ≤ ε := by
    intro ψ' hψ'
    let φ : K := ⟨StrongDual.toWeakDual ψ', by simpa [K] using hψ'⟩
    have h1 := (ContinuousMap.norm_coe_le_norm _ φ).trans hsmall.le
    have h2 : (∑ n ∈ s, ((w n : ℝ) : ℝ) • f n) φ = ∑ k ∈ s, w k * ‖ψ' (a k)‖ := by
      simp [hfapp, φ]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h2] at h1
    exact (Real.le_norm_self _).trans h1
  refine ⟨s, fun k => if k ∈ s then w k else 0, hs, fun k => ?_, ?_, fun ψ => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hw0 k h, le_rfl]
  · rw [← hw1]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · have hsum' : ∑ k ∈ s, (if k ∈ s then w k else 0) * ‖ψ (a k)‖ =
        ∑ k ∈ s, w k * ‖ψ (a k)‖ :=
      Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [hsum']
    rcases eq_or_ne ψ 0 with rfl | hψ
    · simp
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
    have h := hsum (((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hψpos),
        inv_mul_cancel₀ hψpos.ne'])
    have h' : ∑ k ∈ s, w k * ‖(((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (a k)‖ =
        ‖ψ‖⁻¹ * ∑ k ∈ s, w k * ‖ψ (a k)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hψpos)]
      ring
    rw [h', inv_mul_le_iff₀ hψpos] at h
    linarith

/-- **Mazur's lemma with absolute values, for three sequences at once.** For weakly null
sequences `a` in `E`, `b` in `F*` and `c` in `G*`, one convex combination of a tail makes
`∑ w_k ‖g (a k)‖ ≤ ε ‖g‖`, `∑ w_k ‖b k y‖ ≤ ε ‖y‖` and `∑ w_k ‖c k t‖ ≤ ε ‖t‖` for all `g ∈ E*`,
`y ∈ F`, `t ∈ G` (apply `exists_convexCombination_sum_norm_le` in `E × F* × G*`). -/
theorem exists_convexCombination_sum_norm_le_three {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {a : ℕ → E}
    {b : ℕ → StrongDual 𝕜 F} {c : ℕ → StrongDual 𝕜 G} (ha : WeakTendsto 𝕜 a 0)
    (hb : WeakTendsto 𝕜 b 0) (hc : WeakTendsto 𝕜 c 0) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      (∀ g : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖g (a k)‖ ≤ ε * ‖g‖) ∧
      (∀ y : F, ∑ k ∈ S, w k * ‖b k y‖ ≤ ε * ‖y‖) ∧
      (∀ t : G, ∑ k ∈ S, w k * ‖c k t‖ ≤ ε * ‖t‖) := by
  obtain ⟨S, w, hS, hw0, hw1, hsum⟩ :=
    exists_convexCombination_sum_norm_le (ha.prodMk (hb.prodMk hc)) k₀ hε
  refine ⟨S, w, hS, hw0, hw1, fun g => ?_, fun y => ?_, fun t => ?_⟩
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      g.comp (ContinuousLinearMap.fst 𝕜 E _)
    have hn : ‖ψ‖ ≤ ‖g‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q =>
      (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 F y).comp
        ((ContinuousLinearMap.fst 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_fst_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 G t).comp
        ((ContinuousLinearMap.snd 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_snd_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)

end NormAttainment
