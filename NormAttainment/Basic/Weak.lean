module

public import NormAttainment.Defs

/-!
# Weak convergence and reflexivity: the standard facts used throughout

All statements here are classical. They are the shared interface of the development: other
modules may use them while their proofs are being written.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Weak limits of sequences are unique. -/
theorem WeakTendsto.unique {u : ℕ → E} {x y : E} (hx : WeakTendsto 𝕜 u x)
    (hy : WeakTendsto 𝕜 u y) : x = y :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f => tendsto_nhds_unique (hx f) (hy f)

/-- Norm convergence implies weak convergence. -/
theorem weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  fun f => (f.continuous.tendsto x).comp h

/-- Weak convergence is preserved by reindexing along a sequence of indices tending to
infinity. -/
theorem WeakTendsto.comp_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : WeakTendsto 𝕜 (u ∘ φ) x :=
  fun f => (h f).comp hφ

/-- Subsequences of weakly convergent sequences converge weakly to the same limit. -/
theorem WeakTendsto.comp_strictMono {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakTendsto 𝕜 (u ∘ φ) x :=
  h.comp_tendsto hφ.tendsto_atTop

/-- The canonical embedding into the double dual preserves the norm. -/
theorem norm_inclusionInDoubleDual (x : E) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x

/-- Weakly convergent sequences are bounded (Banach–Steinhaus on the dual, which is always
complete). -/
theorem WeakTendsto.exists_norm_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) :
    ∃ C, ∀ n, ‖u n‖ ≤ C := by
  have hb : ∀ f : StrongDual 𝕜 E,
      ∃ C, ∀ n, ‖NormedSpace.inclusionInDoubleDual 𝕜 E (u n) f‖ ≤ C := fun f => by
    obtain ⟨C, hC⟩ := (h f).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  exact ⟨C, fun n => by simpa only [norm_inclusionInDoubleDual] using hC n⟩

/-- Weak lower semicontinuity of the norm. -/
theorem WeakTendsto.norm_le_of_eventually_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖u n‖ ≤ C) : ‖x‖ ≤ C := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  have hlim : Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 ‖x‖) := by
    simpa [hgx] using (h g).norm
  refine le_of_tendsto hlim (hC.mono fun n hn => ?_)
  calc ‖g (u n)‖ ≤ ‖g‖ * ‖u n‖ := g.le_opNorm _
    _ ≤ 1 * ‖u n‖ := by gcongr
    _ ≤ C := by simpa using hn

/-- Compact operators map weakly convergent sequences to norm convergent sequences. -/
theorem tendsto_of_isCompactOperator_of_weakTendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {K : E →L[𝕜] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (h : WeakTendsto 𝕜 u x) : Tendsto (fun n => K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact C
  have hmem : ∀ n, K (u n) ∈ L := fun n =>
    hKL ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  have hw : WeakTendsto 𝕜 (fun n => K (u n)) (K x) := fun g => h (g.comp K)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, -, ψ, hψ, hy⟩ := hL.tendsto_subseq fun n => hmem (ns n)
  have hyx : y = K x :=
    (weakTendsto_of_tendsto hy).unique ((hw.comp_tendsto hns).comp_strictMono hψ)
  exact ⟨ψ, hyx ▸ hy⟩

/-- On the dual of a reflexive space, weak-star convergence of sequences implies weak
convergence. -/
theorem weakTendsto_of_weakStarTendsto (hE : IsReflexive 𝕜 E) {u : ℕ → StrongDual 𝕜 E}
    {f : StrongDual 𝕜 E} (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  obtain ⟨x, rfl⟩ := hE Φ
  exact h x

/-- Bounded sequences of functionals on a separable space have weak-star convergent
subsequences (sequential Banach–Alaoglu). -/
theorem exists_weakStarTendsto_subseq [TopologicalSpace.SeparableSpace E]
    {u : ℕ → StrongDual 𝕜 E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 E), StrictMono φ ∧ WeakStarTendsto (u ∘ φ) f ∧
      ‖f‖ ≤ C := by
  obtain ⟨f, hf, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) C
    (x := fun n => StrongDual.toWeakDual (u n)) fun n => by simpa using hu n
  refine ⟨φ, WeakDual.toStrongDual f, hφ, fun x => ?_, by simpa using hf⟩
  exact WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim x

/-- **Hahn–Banach** for a closed subspace: a point outside a closed subspace is separated from
it by a continuous linear functional vanishing on the subspace. -/
theorem exists_dual_forall_mem_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {z : F} (hz : z ∉ S) :
    ∃ f : StrongDual 𝕜 F, (∀ y ∈ S, f y = 0) ∧ f z ≠ 0 := by
  have : IsClosed (S : Set F) := hS
  have hz' : S.mkQ z ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hz
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hz'
  refine ⟨g.comp S.mkQL, fun y hy => ?_, hg⟩
  simp [(Submodule.Quotient.mk_eq_zero S).2 hy]

/-- A normed space with separable dual is separable. -/
theorem separableSpace_of_separableSpace_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 F)] :
    TopologicalSpace.SeparableSpace F := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 F)
  -- `y n` almost norms `φ n`.
  have hy : ∀ n, ∃ y : F, ‖y‖ ≤ 1 ∧ ‖φ n‖ / 2 ≤ ‖φ n y‖ := by
    intro n
    rcases eq_or_ne (φ n) 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨y, hy1, hy2⟩ := (φ n).exists_lt_apply_of_lt_opNorm
        (half_lt_self (norm_pos_iff.2 h0))
      exact ⟨y, hy1.le, hy2.le⟩
  choose y hy1 hy2 using hy
  let S := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  -- The closed span of the `y n` is the whole space.
  have hS : ∀ z, z ∈ S := by
    intro z
    by_contra hz
    obtain ⟨g, hgS, hgz⟩ :=
      exists_dual_forall_mem_eq_zero (Submodule.isClosed_topologicalClosure _) hz
    have hg : 0 < ‖g‖ := norm_pos_iff.2 fun h => hgz (by simp [h])
    obtain ⟨n, hn⟩ := hφ.exists_dist_lt g (by positivity : 0 < ‖g‖ / 4)
    rw [dist_eq_norm] at hn
    have hgy : g (y n) = 0 :=
      hgS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have h1 : ‖φ n (y n)‖ ≤ ‖g‖ / 4 := by
      calc ‖φ n (y n)‖ = ‖(g - φ n) (y n)‖ := by simp [hgy]
        _ ≤ ‖g - φ n‖ * ‖y n‖ := (g - φ n).le_opNorm _
        _ ≤ ‖g‖ / 4 * 1 := by gcongr; exact hy1 n
        _ = ‖g‖ / 4 := by ring
    have h2 : ‖g‖ - ‖φ n‖ ≤ ‖g - φ n‖ := norm_sub_norm_le g (φ n)
    linarith [hy2 n]
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜)
      (Set.countable_range y).isSeparable).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  convert hsep
  exact (Set.eq_univ_of_forall hS).symm

/-- The dual of a separable reflexive space is separable. -/
theorem separableSpace_dual_of_isReflexive [TopologicalSpace.SeparableSpace E]
    (hE : IsReflexive 𝕜 E) : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual 𝕜 E).continuous
  exact separableSpace_of_separableSpace_dual (𝕜 := 𝕜)

/-- In a separable reflexive space, bounded sequences have weakly convergent subsequences. -/
theorem exists_weakTendsto_subseq [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (x : E), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) x ∧ ‖x‖ ≤ C := by
  have := separableSpace_dual_of_isReflexive hE
  obtain ⟨φ, Φ, hφ, hlim, hΦ⟩ := exists_weakStarTendsto_subseq (E := StrongDual 𝕜 E)
    (u := fun n => NormedSpace.inclusionInDoubleDual 𝕜 E (u n)) (C := C)
    fun n => by rw [norm_inclusionInDoubleDual]; exact hu n
  obtain ⟨x, rfl⟩ := hE Φ
  exact ⟨φ, x, hφ, fun f => hlim f, by rwa [norm_inclusionInDoubleDual] at hΦ⟩

/-- The dual of a reflexive space is reflexive. -/
theorem IsReflexive.dual (hE : IsReflexive 𝕜 E) : IsReflexive 𝕜 (StrongDual 𝕜 E) := by
  intro Φ
  refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual 𝕜 E), ?_⟩
  ext Ψ
  obtain ⟨x, rfl⟩ := hE Ψ
  rfl

/-- A Banach space whose dual is reflexive is reflexive. (Completeness is needed: an incomplete
space has the same dual as its completion but is never reflexive.) -/
theorem IsReflexive.of_dual [CompleteSpace E] (h : IsReflexive 𝕜 (StrongDual 𝕜 E)) :
    IsReflexive 𝕜 E := by
  intro Ψ₀
  by_contra hΨ₀
  push Not at hΨ₀
  set J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearMap.range (J : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  have hz : Ψ₀ ∉ S := by
    rintro ⟨x, hx⟩
    exact hΨ₀ x hx
  -- The range of the isometry `J` from the complete space `E` is closed, and `Θ ∈ E***`
  -- vanishes on it but not at `Ψ₀`.
  obtain ⟨Θ, hΘS, hΘ⟩ := @exists_dual_forall_mem_eq_zero 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _
    S (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
    Ψ₀ hz
  obtain ⟨f, rfl⟩ := h Θ
  have hf : f = 0 := by
    ext x
    simpa [J] using hΘS (J x) ⟨x, rfl⟩
  exact hΘ (by simp [hf])

/-- An infinite-dimensional separable reflexive space has a weakly null sequence of unit
vectors. -/
theorem exists_unit_weakTendsto_zero [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ WeakTendsto 𝕜 u 0 := by
  obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := 𝕜) hinf
  obtain ⟨φ, x, hφ, hx, -⟩ := exists_weakTendsto_subseq hE hfR
  -- consecutive differences of the weakly convergent subsequence
  set d : ℕ → E := fun n => f (φ (n + 1)) - f (φ n)
  have hd1 : ∀ n, 1 ≤ ‖d n‖ := fun n => hsep (hφ.injective.ne (Nat.succ_ne_self n))
  have hd0 : ∀ n, d n ≠ 0 := fun n h => by
    have := hd1 n
    rw [h, norm_zero] at this
    linarith
  have hdw : ∀ g : StrongDual 𝕜 E, Tendsto (fun n => g (d n)) atTop (𝓝 0) := by
    intro g
    have h1 : Tendsto (fun n => g (f (φ (n + 1)))) atTop (𝓝 (g x)) :=
      (hx g).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => g (f (φ n))) atTop (𝓝 (g x)) := hx g
    simpa [d] using h1.sub h2
  refine ⟨fun n => (‖d n‖⁻¹ : 𝕜) • d n, fun n => norm_smul_inv_norm (hd0 n), fun g => ?_⟩
  rw [map_zero]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (hdw g))
  rw [map_smul, smul_eq_mul, norm_mul]
  have hle : ‖(‖d n‖⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_le_one_of_one_le₀ (hd1 n)
  calc ‖(‖d n‖⁻¹ : 𝕜)‖ * ‖g (d n)‖ ≤ 1 * ‖g (d n)‖ := by gcongr
    _ = ‖g (d n)‖ := one_mul _

/-- **Mazur's lemma.** A weakly null sequence has, beyond any index, convex combinations of
arbitrarily small norm. -/
theorem exists_convexCombination_norm_lt {u : ℕ → E} (h : WeakTendsto 𝕜 u 0) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      ∑ n ∈ s, w n = 1 ∧ ‖∑ n ∈ s, ((w n : ℝ) : 𝕜) • u n‖ < ε := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  by_contra hcon
  push Not at hcon
  set v : ℕ → E := fun k => u (k + N)
  -- The convex hull of the tail misses the ball of radius `ε`.
  have hdisj : Disjoint (Metric.ball (0 : E) ε) (convexHull ℝ (Set.range v)) := by
    rw [Set.disjoint_left]
    intro y hy hyA
    rw [convexHull_range_eq_exists_affineCombination] at hyA
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hyA
    rw [Finset.affineCombination_eq_linear_combination s v w hw1, mem_ball_zero_iff] at hy
    have key := hcon (s.map (addRightEmbedding N)) (fun n => w (n - N))
      (by simp) (by simpa using hw0) (by simpa using hw1)
    simp only [Finset.sum_map, addRightEmbedding_apply, add_tsub_cancel_right] at key
    simp only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hy
    linarith
  obtain ⟨g, c, hg1, hg2⟩ := RCLike.geometric_hahn_banach_open (𝕜 := 𝕜) (convex_ball 0 ε)
    Metric.isOpen_ball (convex_convexHull ℝ _) hdisj
  have hc : 0 < c := by simpa using hg1 0 (Metric.mem_ball_self hε)
  have hle : ∀ k, c ≤ RCLike.re (g (u (k + N))) := fun k =>
    hg2 _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hlim : Tendsto (fun k => RCLike.re (g (u (k + N)))) atTop (𝓝 0) := by
    have := (RCLike.continuous_re.tendsto _).comp ((h g).comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def] using this
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact absurd (hle k) (not_le.2 hk)

/-- The closed unit ball of a reflexive space is compact in the weak topology. -/
theorem isCompact_closedBall_weakSpace (hE : IsReflexive 𝕜 E) :
    IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) := by
  have hK := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := StrongDual 𝕜 E) 0 1
  -- Reflexivity: the embedding of `(E, weak)` into `(E**, weak-star)` is onto.
  have hrange : WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 ⊆
        Set.range (NormedSpace.inclusionInDoubleDualWeak 𝕜 E) := by
    intro Φ _
    obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual Φ)
    exact ⟨toWeakSpace 𝕜 E x, hx⟩
  have hc := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).isInducing.isCompact_preimage'
    hK hrange
  have key : ∀ w : WeakSpace 𝕜 E,
      ‖WeakDual.toStrongDual (NormedSpace.inclusionInDoubleDualWeak 𝕜 E w)‖ =
        ‖(toWeakSpace 𝕜 E).symm w‖ :=
    fun w => norm_inclusionInDoubleDual ((toWeakSpace 𝕜 E).symm w)
  convert hc using 1
  ext w
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
  rw [key]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨(toWeakSpace 𝕜 E).symm w, hw, by simp⟩

end NormAttainment
