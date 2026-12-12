module

public import NormAttainment.Construction.EscapeOp
public import NormAttainment.Basic.Weak

/-!
# Every operator on `X` is a scalar plus a compact operator

**Informal proof, adapted to the Lean definitions.** Let `T` be an operator, `λ` its scalar from
(low:escapeop) (`exists_tendsto_diag_and_escape`) and `K = T - λ I`, so that `K` satisfies
`EscapeNull`: `v_i(K x_i) → 0` for vectors `x_i` over `F₀` in the unit ball supported after levels
`l_i → ∞` and escaping atoms `v_i`.

1. *A compactness criterion* (`isCompactOperator_of_forall_weakTendsto`): on a separable
   reflexive space an operator `K` mapping weakly null sequences to norm null sequences is
   compact. Given `K p_n` with `‖p_n‖ ≤ 1`, a subsequence `p_{φ n}` converges weakly to some `p`
   with `‖p‖ ≤ 1` (`exists_weakTendsto_subseq`), and `K p_{φ n} - K p = K (p_{φ n} - p) → 0`; so
   the image of the unit ball is sequentially compact, hence compact.
2. *Approximation by tails* (`exists_tail_approx`). Let `N_l` be the first coordinate of level
   `l + 1` and `h_l(u) = ∑_{j < N_l} |e_j^*(u)|` (`headSize`). For `u ∈ X`, a level `l` and
   `δ > 0` there is a vector `w` over `F₀`, supported in levels `> l`, with
   `‖w - u‖ ≤ h_l(u) + δ`: approximate `u` within `δ / (N_l + 1)` by a vector `y` over `F₀`
   (`exists_F₀_approx_space`: `ι` has dense range and `F₀` is dense in `𝕜`) and delete its first
   `N_l` coordinates, each within `δ / (N_l + 1)` of `e_j^*(u)`. For weakly null `u_n`,
   `h_l(u_n) → 0` for every `l` (`tendsto_headSize`).
3. *`K` maps weakly null sequences to norm null sequences*
   (`tendsto_of_weakTendsto_of_escapeNull`). By scaling, let `‖u_n‖ ≤ 1/2`, and suppose
   `‖K u_n‖ ≥ ε` along a subsequence. Pass to a further subsequence with
   `h_n(u_n) ≤ r_n / 4`, `r_n = 1 / (n + 1)` (diagonal extraction), and replace `u_n` by `w_n`
   over `F₀` supported after level `n` with `‖w_n - u_n‖ ≤ r_n / 2`: then `‖w_n‖ ≤ 1`, `w_n` is
   weakly null, and `‖K w_n‖ ≥ ε / 2` eventually. Choose atoms `a_n` with
   `‖K w_n‖ ≤ 2 |a_n(K w_n)|` (`exists_atom_norm_le`) and apply (low:escape)
   (`exists_escape_decomposition`) with `η = ε / (16 (‖K‖ + 1))`: along a subsequence,
   `a_n = y + ∑_k b_k v_{kn}` up to `η`, with escaping `v_{kn}`. Then `y(K w_n) → 0` since `w_n` is
   weakly null, `v_{kn}(K w_n) → 0` by `EscapeNull`, and the error is at most
   `η ‖K‖ ≤ ε / 16`: so `|a_n(K w_n)| < ε / 4` eventually, a contradiction.
4. `X` is separable and reflexive (`isReflexive_space`), so `K` is compact
   (`isCompactOperator_of_escapeNull`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

/-! ### A compactness criterion on separable reflexive spaces -/

section Criterion

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a separable reflexive space, an operator mapping weakly null sequences to norm null
sequences is compact. -/
theorem isCompactOperator_of_forall_weakTendsto [TopologicalSpace.SeparableSpace E]
    (hE : IsReflexive 𝕜 E) (K : E →L[𝕜] E)
    (hK : ∀ u : ℕ → E, WeakTendsto 𝕜 u 0 → Tendsto (fun n => K (u n)) atTop (𝓝 0)) :
    IsCompactOperator K := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact (K : E →ₗ[𝕜] E) one_pos).2
    ⟨K '' Metric.closedBall 0 1, IsSeqCompact.isCompact fun x hx => ?_, subset_rfl⟩
  choose p hp hpx using hx
  obtain ⟨φ, p₀, hφ, hw, hp₀⟩ := exists_weakTendsto_subseq hE (C := 1)
    (fun n => mem_closedBall_zero_iff.1 (hp n))
  refine ⟨K p₀, ⟨p₀, mem_closedBall_zero_iff.2 hp₀, rfl⟩, φ, hφ, ?_⟩
  have h0 : WeakTendsto 𝕜 (fun n => p (φ n) - p₀) 0 := fun f => by
    simpa [map_sub] using (hw f).sub_const (f p₀)
  have h1 := (hK _ h0).add_const (K p₀)
  simp only [map_sub, sub_add_cancel, zero_add] at h1
  exact h1.congr fun n => by rw [Function.comp_apply, hpx]

end Criterion

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-! ### Approximation by finite vectors over `F₀` -/

/-- Finite vectors are approximated by finite vectors over `F₀`. -/
theorem exists_F₀_approx (x : ℕ →₀ 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ →₀ 𝕜, (∀ j, y j ∈ F₀ 𝕜 S) ∧ ‖ι 𝕜 S y - ι 𝕜 S x‖ < δ := by
  induction x using Finsupp.induction_linear generalizing δ with
  | zero => exact ⟨0, fun _ => zero_mem _, by simpa using hδ⟩
  | add f g hf hg =>
    obtain ⟨y₁, hy₁, h₁⟩ := hf (half_pos hδ)
    obtain ⟨y₂, hy₂, h₂⟩ := hg (half_pos hδ)
    refine ⟨y₁ + y₂, fun j => add_mem (hy₁ j) (hy₂ j), ?_⟩
    calc ‖ι 𝕜 S (y₁ + y₂) - ι 𝕜 S (f + g)‖ =
          ‖(ι 𝕜 S y₁ - ι 𝕜 S f) + (ι 𝕜 S y₂ - ι 𝕜 S g)‖ := by
          rw [map_add, map_add]; abel_nf
      _ ≤ ‖ι 𝕜 S y₁ - ι 𝕜 S f‖ + ‖ι 𝕜 S y₂ - ι 𝕜 S g‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h₁ h₂
      _ = δ := add_halves δ
  | single a b =>
    obtain ⟨q, hq, hbq⟩ := (dense_F₀ S).exists_dist_lt b hδ
    refine ⟨Finsupp.single a q, fun j => ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [hq, zero_mem _]
    · have h : Finsupp.single a q - Finsupp.single a b = (q - b) • Finsupp.single a (1 : 𝕜) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_sub]
      rw [← map_sub, h, map_smul, norm_smul, norm_ι_single, mul_one, ← dist_eq_norm, dist_comm]
      exact hbq

/-- Elements of `X` are approximated by finite vectors over `F₀`. -/
theorem exists_F₀_approx_space (u : Space 𝕜 S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ →₀ 𝕜, (∀ j, y j ∈ F₀ 𝕜 S) ∧ ‖ι 𝕜 S y - u‖ < δ := by
  obtain ⟨x, hx⟩ := (denseRange_ι (𝕜 := 𝕜) (S := S)).exists_dist_lt u (half_pos hδ)
  obtain ⟨y, hy, hxy⟩ := exists_F₀_approx S x (half_pos hδ)
  refine ⟨y, hy, ?_⟩
  calc ‖ι 𝕜 S y - u‖ ≤ ‖ι 𝕜 S y - ι 𝕜 S x‖ + ‖ι 𝕜 S x - u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ / 2 + δ / 2 := by
        rw [← dist_eq_norm (ι 𝕜 S x), dist_comm]
        exact add_lt_add hxy hx
    _ = δ := add_halves δ

/-- Coordinates from the first coordinate of level `l + 1` on have level `> l`. -/
theorem lt_lev_of_levelStart_le {l j : ℕ} (hj : levelStart S.t₀ (l + 1) ≤ j) :
    l < lev S.t₀ j := by
  by_contra h
  push Not at h
  have h1 := lt_levelStart_lev_succ S.t₀ j
  have h2 := levelStart_mono S.t₀ (show lev S.t₀ j + 1 ≤ l + 1 by omega)
  omega

/-- The size `h_l(u) = ∑_{j < N_l} |e_j^*(u)|` of the head of `u` (the levels `≤ l`). -/
def headSize (l : ℕ) (u : Space 𝕜 S) : ℝ :=
  ∑ j ∈ Finset.range (levelStart S.t₀ (l + 1)), ‖coordFun 𝕜 S j u‖

theorem tendsto_headSize {u : ℕ → Space 𝕜 S} (hu : WeakTendsto 𝕜 u 0) (l : ℕ) :
    Tendsto (fun n => headSize S l (u n)) atTop (𝓝 0) := by
  have := tendsto_finsetSum (Finset.range (levelStart S.t₀ (l + 1)))
    fun j _ => (hu (coordFun 𝕜 S j)).norm
  simpa [headSize] using this

/-- **Approximation by tails**: a vector over `F₀` supported in levels `> l` within
`h_l(u) + δ` of `u`. -/
theorem exists_tail_approx (u : Space 𝕜 S) (l : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℕ →₀ 𝕜, (∀ j, w j ∈ F₀ 𝕜 S) ∧ (∀ j ∈ w.support, l < lev S.t₀ j) ∧
      ‖ι 𝕜 S w - u‖ ≤ headSize S l u + δ := by
  classical
  set N := levelStart S.t₀ (l + 1) with hN
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨y, hyF, hy⟩ := exists_F₀_approx_space S u (div_pos hδ hN1)
  refine ⟨y.filter fun j => ¬ j < N, fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [Finsupp.filter_apply]
    split_ifs <;> first | exact hyF j | exact zero_mem _
  · rw [Finsupp.support_filter, Finset.mem_filter] at hj
    exact lt_lev_of_levelStart_le S (not_lt.1 hj.2)
  · have hsplit : ι 𝕜 S (y.filter fun j => ¬ j < N) =
        ι 𝕜 S y - ι 𝕜 S (y.filter fun j => j < N) := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, Finsupp.filter_add_filter_not]
    have hhead : ‖ι 𝕜 S (y.filter fun j => j < N)‖ ≤ headSize S l u + N * (δ / (N + 1)) := by
      refine (norm_ι_le_sum _).trans ?_
      have hsub : (y.filter fun j => j < N).support ⊆ Finset.range N := by
        intro j hj
        rw [Finsupp.support_filter, Finset.mem_filter] at hj
        exact Finset.mem_range.2 hj.2
      calc ∑ j ∈ (y.filter fun j => j < N).support, ‖(y.filter fun j => j < N) j‖
          ≤ ∑ j ∈ Finset.range N, ‖(y.filter fun j => j < N) j‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
        _ ≤ ∑ j ∈ Finset.range N, (‖coordFun 𝕜 S j u‖ + δ / (N + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finsupp.filter_apply_pos (fun j => j < N) y (Finset.mem_range.1 hj),
              ← coordFun_ι (S := S) j y]
            calc ‖coordFun 𝕜 S j (ι 𝕜 S y)‖ =
                  ‖coordFun 𝕜 S j u + coordFun 𝕜 S j (ι 𝕜 S y - u)‖ := by
                  rw [map_sub, add_sub_cancel]
              _ ≤ ‖coordFun 𝕜 S j u‖ + ‖coordFun 𝕜 S j (ι 𝕜 S y - u)‖ := norm_add_le _ _
              _ ≤ ‖coordFun 𝕜 S j u‖ + δ / (N + 1) := by
                  gcongr
                  exact (norm_atomEval_apply_le ⟨coordAtom 𝕜 S j, coordAtom_mem_V j⟩ _).trans
                    hy.le
        _ = headSize S l u + N * (δ / (N + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rfl
    rw [hsplit]
    calc ‖ι 𝕜 S y - ι 𝕜 S (y.filter fun j => j < N) - u‖ ≤
          ‖ι 𝕜 S y - u‖ + ‖ι 𝕜 S (y.filter fun j => j < N)‖ := by
          rw [sub_right_comm]
          exact norm_sub_le _ _
      _ ≤ δ / (N + 1) + (headSize S l u + N * (δ / (N + 1))) := add_le_add hy.le hhead
      _ = headSize S l u + δ := by field_simp; ring

/-- Some atom computes the norm of `y` up to a factor `2`. -/
theorem exists_atom_norm_le (y : Space 𝕜 S) : ∃ a : ↥(V 𝕜 S), ‖y‖ ≤ 2 * ‖atomEval 𝕜 S a y‖ := by
  by_contra h
  push Not at h
  have h1 : ‖y‖ ≤ ‖y‖ / 2 := norm_le_of_forall (by positivity) fun a => by linarith [h a]
  have h2 := h ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩
  have h3 := norm_nonneg (atomEval 𝕜 S ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩ y)
  linarith

/-! ### Complete continuity -/

/-- The escape property of an operator `K` (the conclusion of (low:escapeop) for
`K = T - λ I`): `v_i(K x_i) → 0` for vectors `x_i` over `F₀` in the unit ball supported after
levels `l_i → ∞` and escaping atoms `v_i`. -/
def EscapeNull (K : Space 𝕜 S →L[𝕜] Space 𝕜 S) : Prop :=
  ∀ (x : ℕ → ℕ →₀ 𝕜) (l : ℕ → ℕ) (v : ℕ → ↥(V 𝕜 S)), Tendsto l atTop atTop →
    (∀ i j, x i j ∈ F₀ 𝕜 S) → (∀ i, ∀ j ∈ (x i).support, l i < lev S.t₀ j) →
    (∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1) → Escaping S v →
    Tendsto (fun i => atomEval 𝕜 S (v i) (K (ι 𝕜 S (x i)))) atTop (𝓝 0)

/-- **Complete continuity**, for sequences in the ball of radius `1/2`. -/
theorem tendsto_of_weakTendsto_of_escapeNull_aux {K : Space 𝕜 S →L[𝕜] Space 𝕜 S}
    (hK : EscapeNull S K) {u : ℕ → Space 𝕜 S} (hu : WeakTendsto 𝕜 u 0)
    (hu1 : ∀ n, ‖u n‖ ≤ 1 / 2) : Tendsto (fun n => K (u n)) atTop (𝓝 0) := by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  have hfr' : ∃ᶠ n in atTop, ε ≤ ‖K (u n)‖ := frequently_atTop.2 fun N => by
    obtain ⟨n, hn, h⟩ := hfr N
    exact ⟨n, hn, by rwa [dist_zero_right] at h⟩
  -- 1. a subsequence with `‖K u_n‖ ≥ ε`
  obtain ⟨φ₀, hφ₀, hKu⟩ := extraction_of_frequently_atTop hfr'
  have hu₀ : WeakTendsto 𝕜 (u ∘ φ₀) 0 := hu.comp_strictMono hφ₀
  -- 2. a further subsequence with small heads
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hrdef
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hr1 : ∀ n, r n ≤ 1 := fun n => by
    simp only [hrdef]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ₁, hφ₁, hhead⟩ := extraction_forall_of_eventually
    (P := fun l n => headSize S l ((u ∘ φ₀) n) ≤ r l / 4)
    fun l => (tendsto_headSize S hu₀ l).eventually (Iic_mem_nhds (by have := hr0 l; positivity))
  set u₂ : ℕ → Space 𝕜 S := fun n => u (φ₀ (φ₁ n)) with hu₂def
  have hu₂ : WeakTendsto 𝕜 u₂ 0 := hu₀.comp_strictMono hφ₁
  -- 3. tails over `F₀`
  choose w hwF hwl hw using fun n =>
    exists_tail_approx S (u₂ n) n (δ := r n / 4) (by have := hr0 n; positivity)
  have hwd : ∀ n, ‖ι 𝕜 S (w n) - u₂ n‖ ≤ r n / 2 := fun n => by
    have h1 := hw n
    have h2 : headSize S n (u₂ n) ≤ r n / 4 := hhead n
    linarith
  have hw1 : ∀ n, ‖ι 𝕜 S (w n)‖ ≤ 1 := fun n => by
    have h1 : ‖ι 𝕜 S (w n)‖ ≤ ‖u₂ n‖ + ‖ι 𝕜 S (w n) - u₂ n‖ := by
      calc ‖ι 𝕜 S (w n)‖ = ‖u₂ n + (ι 𝕜 S (w n) - u₂ n)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 := hwd n
    have h3 := hr1 n
    have h4 : ‖u₂ n‖ ≤ 1 / 2 := hu1 _
    linarith
  have hd : Tendsto (fun n => ι 𝕜 S (w n) - u₂ n) atTop (𝓝 0) :=
    squeeze_zero_norm hwd (by simpa using hrt.div_const 2)
  have hww : WeakTendsto 𝕜 (fun n => ι 𝕜 S (w n)) 0 := fun f => by
    have h1 := (hu₂ f).add (weakTendsto_of_tendsto (𝕜 := 𝕜) hd f)
    rw [map_zero, add_zero] at h1
    rw [map_zero]
    exact h1.congr fun n => by rw [← map_add, add_sub_cancel]
  -- 4. `‖K w_n‖ ≥ ε / 2` eventually
  have hKw : ∀ᶠ n in atTop, ε / 2 ≤ ‖K (ι 𝕜 S (w n))‖ := by
    have h1 : ∀ᶠ n in atTop, ‖K‖ * (r n / 2) ≤ ε / 2 := by
      have : Tendsto (fun n => ‖K‖ * (r n / 2)) atTop (𝓝 0) := by
        simpa using (hrt.div_const 2).const_mul ‖K‖
      exact this.eventually (Iic_mem_nhds (half_pos hε))
    refine h1.mono fun n hn => ?_
    have h2 : ε ≤ ‖K (u₂ n)‖ := hKu (φ₁ n)
    have h3 : ‖K (ι 𝕜 S (w n)) - K (u₂ n)‖ ≤ ‖K‖ * (r n / 2) := by
      rw [← map_sub]
      exact K.le_opNorm_of_le (hwd n)
    have h4 : ‖K (u₂ n)‖ ≤ ‖K (ι 𝕜 S (w n))‖ + ‖K (ι 𝕜 S (w n)) - K (u₂ n)‖ := by
      calc ‖K (u₂ n)‖ = ‖K (ι 𝕜 S (w n)) - (K (ι 𝕜 S (w n)) - K (u₂ n))‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  -- 5. norming atoms and the escape decomposition
  choose a ha using fun n => exists_atom_norm_le S (K (ι 𝕜 S (w n)))
  obtain ⟨φ₃, hφ₃, hdec⟩ := exists_escape_decomposition S a
  set η : ℝ := ε / (16 * (‖K‖ + 1)) with hηdef
  have hK1 : ‖K‖ + 1 ≠ 0 := by positivity
  have hη : 0 < η := by positivity
  have hηK : η * ‖K‖ ≤ ε / 16 := by
    have h1 : η * (‖K‖ + 1) = ε / 16 := by
      rw [hηdef]
      field_simp
    calc η * ‖K‖ ≤ η * (‖K‖ + 1) := by gcongr; linarith
      _ = ε / 16 := h1
  obtain ⟨y, -, m, b, v, hv, hev⟩ := hdec η hη
  have hZ : ∀ i, ‖K (ι 𝕜 S (w (φ₃ i)))‖ ≤ ‖K‖ := fun i => by
    simpa using K.le_opNorm_of_le (hw1 (φ₃ i))
  have hy0 : Tendsto (fun i => y (K (ι 𝕜 S (w (φ₃ i))))) atTop (𝓝 0) := by
    have := (hww (y.comp K)).comp hφ₃.tendsto_atTop
    simpa [Function.comp_def] using this
  have hv0 : ∀ k, Tendsto (fun i => atomEval 𝕜 S (v k i) (K (ι 𝕜 S (w (φ₃ i))))) atTop
      (𝓝 0) := fun k =>
    hK (fun i => w (φ₃ i)) φ₃ (v k) hφ₃.tendsto_atTop (fun i j => hwF _ j)
      (fun i j hj => hwl _ j hj) (fun i => hw1 _) (hv k)
  have hg : Tendsto (fun i => ‖y (K (ι 𝕜 S (w (φ₃ i))))‖ +
      ∑ k, ‖b k‖ * ‖atomEval 𝕜 S (v k i) (K (ι 𝕜 S (w (φ₃ i))))‖) atTop (𝓝 0) := by
    have := hy0.norm.add
      (tendsto_finsetSum Finset.univ fun k _ => (hv0 k).norm.const_mul ‖b k‖)
    simpa using this
  obtain ⟨i, hi1, hi2, hi3⟩ := ((hφ₃.tendsto_atTop.eventually hKw).and
    (hev.and (hg.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 16))))).exists
  -- 6. the contradiction at a single index
  set Z := K (ι 𝕜 S (w (φ₃ i))) with hZdef
  set D := atomEval 𝕜 S (a (φ₃ i)) - y - ∑ k, b k • atomEval 𝕜 S (v k i) with hDdef
  have hsplit : atomEval 𝕜 S (a (φ₃ i)) Z =
      D Z + y Z + ∑ k, b k * atomEval 𝕜 S (v k i) Z := by
    simp only [hDdef, sub_apply, sum_apply, smul_apply, smul_eq_mul]
    ring
  have hDZ : ‖D Z‖ ≤ η * ‖K‖ :=
    (D.le_opNorm Z).trans (mul_le_mul hi2 (hZ i) (norm_nonneg _) hη.le)
  have hsum : ‖∑ k, b k * atomEval 𝕜 S (v k i) Z‖ ≤
      ∑ k, ‖b k‖ * ‖atomEval 𝕜 S (v k i) Z‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
  have hnorm : ‖atomEval 𝕜 S (a (φ₃ i)) Z‖ ≤
      ‖D Z‖ + ‖y Z‖ + ‖∑ k, b k * atomEval 𝕜 S (v k i) Z‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h5 : ‖Z‖ ≤ 2 * ‖atomEval 𝕜 S (a (φ₃ i)) Z‖ := ha (φ₃ i)
  have h6 : ε / 2 ≤ ‖Z‖ := hi1
  linarith

/-- **Complete continuity**: an operator with the escape property maps weakly null sequences to
norm null sequences. -/
theorem tendsto_of_weakTendsto_of_escapeNull {K : Space 𝕜 S →L[𝕜] Space 𝕜 S}
    (hK : EscapeNull S K) {u : ℕ → Space 𝕜 S} (hu : WeakTendsto 𝕜 u 0) :
    Tendsto (fun n => K (u n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hu.exists_norm_le
  set M : ℝ := 2 * (|C| + 1) with hMdef
  have hC1 : |C| + 1 ≠ 0 := by positivity
  have hM : 0 < M := by positivity
  have hM' : ((M : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hM.ne'
  set c : 𝕜 := ((M : ℝ) : 𝕜)⁻¹ with hcdef
  have hc : ‖c‖ = M⁻¹ := by rw [hcdef, norm_inv, RCLike.norm_ofReal, abs_of_pos hM]
  have h := tendsto_of_weakTendsto_of_escapeNull_aux S hK (u := fun n => c • u n)
    (fun f => by simpa using (hu f).const_mul c)
    (fun n => by
      rw [norm_smul, hc]
      calc M⁻¹ * ‖u n‖ ≤ M⁻¹ * (|C| + 1) := by
            gcongr
            exact (hC n).trans ((le_abs_self C).trans (by linarith))
        _ = 1 / 2 := by rw [hMdef]; field_simp)
  have h2 := h.const_smul ((M : ℝ) : 𝕜)
  rw [smul_zero] at h2
  refine h2.congr fun n => ?_
  rw [map_smul, smul_smul, hcdef, mul_inv_cancel₀ hM', one_smul]

/-- **An operator with the escape property is compact** (`X` is separable and reflexive). -/
theorem isCompactOperator_of_escapeNull {K : Space 𝕜 S →L[𝕜] Space 𝕜 S} (hK : EscapeNull S K) :
    IsCompactOperator K :=
  isCompactOperator_of_forall_weakTendsto (isReflexive_space S) K fun _ hu =>
    tendsto_of_weakTendsto_of_escapeNull S hK hu

end NormAttainment.Construction
