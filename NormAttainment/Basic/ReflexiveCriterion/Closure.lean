module

public import NormAttainment.Renorming.WeakAux

/-!
# Weak-star closures of weakly sequentially compact sets of functionals

Steps 1 and 2 of the proof plan in `NormAttainment.Basic.ReflexiveCriterion`. Let `X` be
separable and let `V` be a set of functionals of norm at most one in which every sequence has a
weakly convergent subsequence. Let `K` be the weak-star closure of `V`; it lies in the dual unit
ball, which is weak-star compact and metrizable.

* `weakTendsto_of_weakStarTendsto_of_mem`: a sequence of `V` converging weak-star converges weakly
  to the same limit (each subsequence has a weakly convergent subsequence, whose limit is the
  weak-star limit).
* `exists_seq_tendsto_of_mem_closure`: points of the weak-star closure of a set of functionals of
  norm at most one are weak-star limits of sequences of the set (the dual ball is metrizable).
* `isSeparable_image_closure`: for countable `V`, the set `K` lies in the norm-closed span of `V`
  (weak limits of sequences of `V` stay there), so it is norm-separable.
* `continuousOn_closure`: every `Φ ∈ X**` is weak-star continuous on `K`. Let `k₀ ∈ K` and
  `ε > 0`, and let `A` be the set of `v ∈ V` with `‖Φ v - Φ k₀‖ ≥ ε / 2`. Then `k₀` is not in the
  closure of `A` (a sequence of `A` converging weak-star to `k₀` would converge weakly), while
  every `k ∈ K` with `‖Φ k - Φ k₀‖ ≥ ε` is (it is the weak limit of a sequence of `V`). So
  `‖Φ k - Φ k₀‖ < ε` on the neighbourhood `(closure A)ᶜ` of `k₀`.
* `weakSeqCompact_union_smul`, `exists_two_mul_abs_re_le`: the hypotheses pass from `V` to
  `V ∪ I • V`, which norms `X` through real parts: `‖x‖ ≤ 2 sup |Re v x|`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The imaginary unit of `𝕜` (zero for `𝕜 = ℝ`) has norm at most one. -/
lemma norm_I_le_one : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split_ifs <;> norm_num

/-- The scalar `‖z‖` is at most `|Re z| + |Im z|`. -/
lemma norm_le_abs_re_add_abs_im (z : 𝕜) : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := norm_I_le_one
  calc ‖z‖ = ‖(RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I‖ := by rw [RCLike.re_add_im]
    _ ≤ ‖(RCLike.re z : 𝕜)‖ + ‖(RCLike.im z : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |RCLike.re z| + |RCLike.im z| * 1 := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
    _ = |RCLike.re z| + |RCLike.im z| := by rw [mul_one]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- In a set of functionals in which every sequence has a weakly convergent subsequence, weak-star
convergent sequences converge weakly to the same limit. -/
theorem weakTendsto_of_weakStarTendsto_of_mem {V : Set (StrongDual 𝕜 X)}
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
    {u : ℕ → StrongDual 𝕜 X} (hu : ∀ n, u n ∈ V) {f : StrongDual 𝕜 X}
    (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, g, hφ, hg⟩ := hseq (u ∘ ns) fun n => hu (ns n)
  have hgf : g = f := by
    ext x
    exact tendsto_nhds_unique (hg (NormedSpace.inclusionInDoubleDual 𝕜 X x))
      ((h x).comp (hns.comp hφ.tendsto_atTop))
  subst hgf
  exact ⟨φ, hg Φ⟩

section Rotation

variable {V : Set (StrongDual 𝕜 X)}

/-- If every sequence of `V` has a weakly convergent subsequence, so does every sequence of
`V ∪ c • V`. -/
lemma weakSeqCompact_union_smul
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) (c : 𝕜) :
    ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V ∪ (c • ·) '' V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f := by
  intro u hu
  have h : ∀ n, ∃ a : 𝕜, ∃ w ∈ V, ‖a‖ ≤ 1 + ‖c‖ ∧ u n = a • w := by
    intro n
    rcases hu n with h | ⟨w, hw, h⟩
    · exact ⟨1, u n, h, by simp, by simp⟩
    · exact ⟨c, w, hw, by linarith [norm_nonneg c], h.symm⟩
  choose a w hw ha hu' using h
  obtain ⟨φ, f, hφ, hf⟩ := hseq w hw
  obtain ⟨a₀, -, ψ, hψ, ha₀⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := 1 + ‖c‖)) (x := a ∘ φ)
    fun n => mem_closedBall_zero_iff.2 (ha (φ n))
  refine ⟨φ ∘ ψ, a₀ • f, hφ.comp hψ, ?_⟩
  have hseq' : u ∘ (φ ∘ ψ) = fun n => ((a ∘ φ) ∘ ψ) n • ((w ∘ φ) ∘ ψ) n :=
    funext fun n => hu' _
  rw [hseq']
  exact WeakTendsto.smul ha₀ (hf.comp_strictMono hψ)

/-- If `V` norms `X`, then `V ∪ I • V` norms `X` through real parts, up to the factor `2`. -/
lemma exists_two_mul_abs_re_le (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ V ∪ ((RCLike.I : 𝕜) • ·) '' V, ‖x‖ - ε ≤ 2 * |RCLike.re (v x)| := by
  obtain ⟨v, hv, hvx⟩ := hnorm x ε hε
  have hle := norm_le_abs_re_add_abs_im (v x)
  rcases le_total |RCLike.im (v x)| |RCLike.re (v x)| with h | h
  · exact ⟨v, Or.inl hv, by linarith⟩
  · refine ⟨(RCLike.I : 𝕜) • v, Or.inr ⟨v, hv, rfl⟩, ?_⟩
    rw [smul_apply, smul_eq_mul, RCLike.I_mul_re, abs_neg]
    linarith

end Rotation

variable [TopologicalSpace.SeparableSpace X]

/-- In the dual of a separable space, a point of the weak-star closure of a set of functionals of
norm at most one is the weak-star limit of a sequence of the set. -/
theorem exists_seq_tendsto_of_mem_closure {A : Set (WeakDual 𝕜 X)}
    (hA : ∀ a ∈ A, ‖WeakDual.toStrongDual a‖ ≤ 1) {k : WeakDual 𝕜 X} (hk : k ∈ closure A) :
    ∃ u : ℕ → WeakDual 𝕜 X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 k) := by
  set B := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have hAB : A ⊆ B := fun a ha => by simpa [B] using hA a ha
  have hkB : k ∈ B := closure_minimal hAB (WeakDual.isClosed_closedBall 0 1) hk
  have := WeakDual.metrizable_of_isCompact 𝕜 X B (WeakDual.isCompact_closedBall 0 1)
  have hk' : (⟨k, hkB⟩ : B) ∈ closure (Subtype.val ⁻¹' A : Set B) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hAB]
    exact hk
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hk'
  exact ⟨fun n => (u n : WeakDual 𝕜 X), hu, (continuous_subtypeVal.tendsto _).comp hlim⟩

section Closure

variable {V : Set (StrongDual 𝕜 X)} (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
include hV₁

omit [TopologicalSpace.SeparableSpace X] in
/-- The weak-star closure of a set of functionals of norm at most one lies in the dual unit
ball. -/
lemma norm_le_one_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) : ‖WeakDual.toStrongDual k‖ ≤ 1 := by
  have h : WeakDual.toStrongDual ⁻¹' V ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
    fun v hv => by simpa using hV₁ (WeakDual.toStrongDual v) hv
  simpa using closure_minimal h (WeakDual.isClosed_closedBall 0 1) hk

omit [TopologicalSpace.SeparableSpace X] in
/-- The weak-star closure of a set of functionals of norm at most one is weak-star compact. -/
lemma isCompact_closure_preimage : IsCompact (closure (WeakDual.toStrongDual ⁻¹' V)) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).of_isClosed_subset isClosed_closure
    fun k hk => by simpa using norm_le_one_of_mem_closure hV₁ hk

variable (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
include hseq

/-- Points of the weak-star closure of `V` are weak limits of sequences of `V`. -/
lemma exists_seq_weakTendsto_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) :
    ∃ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) ∧ WeakTendsto 𝕜 u (WeakDual.toStrongDual k) := by
  obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (fun a ha => hV₁ _ ha) hk
  exact ⟨fun n => WeakDual.toStrongDual (u n), hu,
    weakTendsto_of_weakStarTendsto_of_mem hseq hu fun x =>
      WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim x⟩

/-- For countable `V`, the weak-star closure of `V` is norm-separable: it lies in the norm-closed
span of `V`. -/
lemma isSeparable_image_closure (hVc : V.Countable) :
    TopologicalSpace.IsSeparable
      (WeakDual.toStrongDual '' closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set S := (Submodule.span 𝕜 V).topologicalClosure
  have hS : TopologicalSpace.IsSeparable (S : Set (StrongDual 𝕜 X)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜) hVc.isSeparable).closure
  refine hS.mono ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨u, hu, hlim⟩ := exists_seq_weakTendsto_of_mem_closure hV₁ hseq hk
  exact Submodule.mem_of_weakTendsto S (Submodule.isClosed_topologicalClosure _)
    (fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span (hu n))) hlim

/-- Every element of the bidual is weak-star continuous on the weak-star closure of `V`. -/
theorem continuousOn_closure (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k))
      (closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set W := WeakDual.toStrongDual ⁻¹' V
  set F := fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)
  have hW : ∀ a ∈ W, ‖WeakDual.toStrongDual a‖ ≤ 1 := fun a ha => hV₁ _ ha
  -- along sequences of `W` converging weak-star to `k`, `F` tends to `F k`
  have hF : ∀ (u : ℕ → WeakDual 𝕜 X) (k : WeakDual 𝕜 X), (∀ n, u n ∈ W) →
      Tendsto u atTop (𝓝 k) → Tendsto (fun n => F (u n)) atTop (𝓝 (F k)) :=
    fun u k hu hlim => weakTendsto_of_weakStarTendsto_of_mem hseq hu
      (fun x => WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim x) Φ
  intro k₀ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set A := W ∩ {w | ε / 2 ≤ dist (F w) (F k₀)}
  -- `k₀` is not in the closure of `A`
  have hk₀A : k₀ ∉ closure A := by
    intro h
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (A := A) (fun a ha => hW a ha.1) h
    obtain ⟨n, hn⟩ := ((hF u k₀ (fun n => (hu n).1) hlim).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).exists
    exact absurd (hu n).2 (not_le.2 hn)
  -- the points of `closure W` where `F` is far from `F k₀` are in the closure of `A`
  have hfar : ∀ k ∈ closure W, ε ≤ dist (F k) (F k₀) → k ∈ closure A := by
    intro k hk hfk
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure hW hk
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [(hF u k hu hlim).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with n hn
    refine ⟨hu n, ?_⟩
    have h1 := dist_triangle (F k) (F (u n)) (F k₀)
    have h2 := dist_comm (F k) (F (u n))
    show ε / 2 ≤ dist (F (u n)) (F k₀)
    linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hk₀A)] with k hk hkA
  by_contra hcon
  exact hkA (hfar k hk (not_lt.1 hcon))

end Closure

end NormAttainment
