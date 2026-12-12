module

public import NormAttainment.Renorming.Bad

/-!
# Parameters of the perturbation argument

Blueprint `blueprint/Perturb.md`, §2. A *parameter* is a triple `p = (x, f, a)`
(`NormAttainment.Param`). For a preliminary norm `N`:

* `Param.c p = a - f x` and `Param.W z p = x ⊗ f + c_p z`, a functional on `𝓛(X)`
  (`W z p T = f (T x) + c_p z(T)`);
* `Param.D N p q = N (x - x') + N* (f - f') + ‖a - a'‖`, the norm metric of the draft;
* `Param.H N p = 1 - (N x + N* f) / 20` and `Param.A N δ p = 1 + δ H(p)`;
* `Param.IsParam N p`: `p ∈ 𝒲`, i.e. `p` has a *defining sequence* `(y i, g i)` in `B × B*`
  with `y i ⇀ x`, `g i → f` weak-star and `g i (y i) → a`;
* `Param.IsGood N ρ p`: `p ∈ 𝒫_ρ`, i.e. `p ∈ 𝒲`, `N x, N* f, ‖a‖ ≤ 1 - ρ` and `ρ ≤ ‖c_p‖`;
* `Param.Conv p q`: weak × weak-star × scalar convergence of a sequence of parameters.

Leaves (blueprint §2.3, §2.4): `Param.exists_conv_subseq` (bounded sequences of parameters have
convergent subsequences) and `Param.IsParam.of_conv` (`𝒲` is closed under limits of sequences).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

/-- A parameter `p = (x, f, a)` of the perturbation argument (blueprint §2.1). -/
structure Param (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  /-- The first head. -/
  x : X
  /-- The second head. -/
  f : StrongDual 𝕜 X
  /-- The limiting pairing. -/
  a : 𝕜

namespace Param

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `c_p = a - f(x)`. -/
def c (p : Param 𝕜 X) : 𝕜 := p.a - p.f p.x

/-- `W(p) = x ⊗ f + c_p z`, as a functional on `𝓛(X)`. -/
def W (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X) : StrongDual 𝕜 (X →L[𝕜] X) :=
  ev p.x p.f + p.c • z

variable (N : EquivNorm 𝕜 X)

/-- The norm metric `D(p, q) = N (x - x') + N* (f - f') + ‖a - a'‖`. -/
def D (p q : Param 𝕜 X) : ℝ := N (p.x - q.x) + N.dual (p.f - q.f) + ‖p.a - q.a‖

/-- `H(p) = 1 - (N x + N* f) / 20`. -/
def H (p : Param 𝕜 X) : ℝ := 1 - (N p.x + N.dual p.f) / 20

/-- The scale factor `A(p) = 1 + δ H(p)`. -/
def A (δ : ℝ) (p : Param 𝕜 X) : ℝ := 1 + δ * H N p

/-- `p ∈ 𝒲`: `p` has a defining sequence in `B × B*`. -/
def IsParam (p : Param 𝕜 X) : Prop :=
  ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X), (∀ i, N (y i) ≤ 1) ∧ (∀ i, N.dual (g i) ≤ 1) ∧
    WeakTendsto 𝕜 y p.x ∧ WeakStarTendsto g p.f ∧ Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)

/-- `p ∈ 𝒫_ρ`. -/
def IsGood (ρ : ℝ) (p : Param 𝕜 X) : Prop :=
  IsParam N p ∧ N p.x ≤ 1 - ρ ∧ N.dual p.f ≤ 1 - ρ ∧ ‖p.a‖ ≤ 1 - ρ ∧ ρ ≤ ‖p.c‖

/-- Convergence of a sequence of parameters: weak, weak-star and scalar convergence. -/
def Conv (p : ℕ → Param 𝕜 X) (q : Param 𝕜 X) : Prop :=
  WeakTendsto 𝕜 (fun i => (p i).x) q.x ∧ WeakStarTendsto (fun i => (p i).f) q.f ∧
    Tendsto (fun i => (p i).a) atTop (𝓝 q.a)

/-! ### Elementary facts -/

variable {N}

theorem W_apply (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X) (T : X →L[𝕜] X) :
    p.W z T = p.f (T p.x) + p.c * z T := rfl

/-- (renorm:w): `W(p)(λ I + K) = λ a + f (K x)`. -/
theorem W_apply_smul_add {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1) {K : X →L[𝕜] X} (hzK : z K = 0) (p : Param 𝕜 X)
    (c : 𝕜) : p.W z (c • ContinuousLinearMap.id 𝕜 X + K) = c * p.a + p.f (K p.x) := by
  rw [W_apply, map_add, map_smul, hz1, hzK, smul_eq_mul, mul_one, add_zero]
  simp only [Param.c, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul]
  ring

theorem IsParam.zero : IsParam N (⟨0, 0, 0⟩ : Param 𝕜 X) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp,
    WeakTendsto.const 0, WeakStarTendsto.const 0, ?_⟩
  simp

theorem IsParam.bounds {p : Param 𝕜 X} (h : IsParam N p) :
    N p.x ≤ 1 ∧ N.dual p.f ≤ 1 ∧ ‖p.a‖ ≤ 1 := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := h
  refine ⟨N.le_of_weakTendsto hyx (Eventually.of_forall hy),
    N.dual_le_of_weakStarTendsto hgf (Eventually.of_forall hg), ?_⟩
  refine le_of_tendsto ha.norm (Eventually.of_forall fun i => ?_)
  have h1 := N.norm_apply_le_dual_mul (g i) (y i)
  have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
    mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
  linarith

theorem IsGood.isParam {ρ : ℝ} {p : Param 𝕜 X} (h : IsGood N ρ p) : IsParam N p := h.1

theorem D_comm (p q : Param 𝕜 X) : D N p q = D N q p := by
  rw [D, D, N.map_sub_rev, N.dual.map_sub_rev, norm_sub_rev]

theorem D_nonneg (p q : Param 𝕜 X) : 0 ≤ D N p q := by
  have := N.nonneg (p.x - q.x)
  have := N.dual.nonneg (p.f - q.f)
  have := norm_nonneg (p.a - q.a)
  rw [D]
  linarith

theorem D_triangle (p q r : Param 𝕜 X) : D N p r ≤ D N p q + D N q r := by
  have h1 : N (p.x - r.x) ≤ N (p.x - q.x) + N (q.x - r.x) := by
    rw [← sub_add_sub_cancel p.x q.x r.x]
    exact map_add_le_add N _ _
  have h2 : N.dual (p.f - r.f) ≤ N.dual (p.f - q.f) + N.dual (q.f - r.f) := by
    rw [← sub_add_sub_cancel p.f q.f r.f]
    exact map_add_le_add N.dual _ _
  have h3 : ‖p.a - r.a‖ ≤ ‖p.a - q.a‖ + ‖q.a - r.a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  simp only [D]
  linarith

/-! ### Leaves: compactness and closedness of `𝒲` -/

/-- **Compactness of bounded sets of parameters** (blueprint §2.3). -/
theorem exists_conv_subseq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → Param 𝕜 X} {C : ℝ} (hx : ∀ i, N (p i).x ≤ C) (hf : ∀ i, N.dual (p i).f ≤ C)
    (ha : ∀ i, ‖(p i).a‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (q : Param 𝕜 X), StrictMono φ ∧ Conv (p ∘ φ) q := by
  have h1 : ∀ i, ‖(p i).x‖ ≤ N.lower⁻¹ * C := fun i =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨φ₁, x, hφ₁, hx₁, -⟩ := exists_weakTendsto_subseq hX h1
  have h2 : ∀ i, ‖(p (φ₁ i)).f‖ ≤ N.dual.lower⁻¹ * C := fun i =>
    (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left (hf _) (inv_nonneg.2 N.dual.lower_pos.le))
  obtain ⟨φ₂, f, hφ₂, hf₂, -⟩ := exists_weakStarTendsto_subseq h2
  have h3 : ∀ i, (p (φ₁ (φ₂ i))).a ∈ Metric.closedBall (0 : 𝕜) C := fun i => by
    simpa using ha _
  obtain ⟨a, -, φ₃, hφ₃, ha₃⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall h3
  exact ⟨φ₁ ∘ φ₂ ∘ φ₃, ⟨x, f, a⟩, hφ₁.comp (hφ₂.comp hφ₃),
    (hx₁.comp_strictMono hφ₂).comp_strictMono hφ₃, hf₂.comp_strictMono hφ₃, ha₃⟩

omit [NormedSpace 𝕜 X] in
/-- Uniformly Lipschitz sequences of functions converging on a dense sequence of points to a
Lipschitz function converge everywhere. -/
theorem tendsto_of_denseRange_of_lipschitz {E : Type*} [PseudoMetricSpace E] {F : ℕ → E → 𝕜}
    {G : E → 𝕜} {L : ℝ} (hF : ∀ i x y, ‖F i x - F i y‖ ≤ L * dist x y)
    (hG : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) {w : ℕ → E} (hw : DenseRange w)
    (h : ∀ m, Tendsto (fun i => F i (w m)) atTop (𝓝 (G (w m)))) (x : E) :
    Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL : 0 < 3 * (|L| + 1) := by positivity
  obtain ⟨m, hm⟩ := hw.exists_dist_lt x (div_pos hε hL)
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 (h m) (ε / 3) (by positivity)
  refine ⟨I, fun i hi => ?_⟩
  have h1 := hF i x (w m)
  have h2 := hG (w m) x
  have h3 := hI i hi
  rw [dist_eq_norm] at h3 ⊢
  have hd : L * dist x (w m) ≤ ε / 3 := by
    calc L * dist x (w m) ≤ |L| * dist x (w m) :=
          mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
      _ ≤ (|L| + 1) * (ε / (3 * (|L| + 1))) :=
          mul_le_mul (by linarith) hm.le dist_nonneg (by positivity)
      _ = ε / 3 := by field_simp
  have hd' : L * dist (w m) x ≤ ε / 3 := by rwa [dist_comm]
  calc ‖F i x - G x‖ = ‖(F i x - F i (w m)) + (F i (w m) - G (w m)) + (G (w m) - G x)‖ := by
        congr 1; ring
    _ ≤ ‖F i x - F i (w m)‖ + ‖F i (w m) - G (w m)‖ + ‖G (w m) - G x‖ := norm_add₃_le
    _ < ε := by linarith

omit [NormedSpace 𝕜 X] in
/-- If `dist (u i) (v i) ≤ 1 / (i + 1)` eventually and `v i → a`, then `u i → a`. -/
theorem tendsto_of_dist_le_one_div {u v : ℕ → 𝕜} {a : 𝕜}
    (h : ∀ᶠ i in atTop, dist (u i) (v i) ≤ 1 / ((i : ℝ) + 1)) (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1) + dist (v i) a) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hv
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) (h.mono fun i hi => ?_) h0
  linarith [dist_triangle (u i) (v i) a]

/-- **`𝒲` is closed under limits of sequences** (blueprint §2.4): a diagonal argument along
countable dense subsets of `X*` and `X` (both separable). -/
theorem IsParam.of_conv [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (hp : ∀ i, IsParam N (p i)) (hpq : Conv p q) :
    IsParam N q := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) :=
    separableSpace_dual_of_isReflexive hX
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq X
  choose y g hy hg hyx hgf ha using hp
  have hk : ∀ i, ∃ k, (∀ m ∈ Finset.range (i + 1),
      dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
        dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1)) ∧
      dist (g i k (y i k)) (p i).a ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (i + 1),
        dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
          dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro m _
      exact ((hyx i (φ m)).eventually (Metric.closedBall_mem_nhds _ hpos)).and
        ((hgf i (w m)).eventually (Metric.closedBall_mem_nhds _ hpos))
    exact (h1.and ((ha i).eventually (Metric.closedBall_mem_nhds _ hpos))).exists
  choose k hk using hk
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  have hmem : ∀ m, ∀ᶠ i in atTop, m ∈ Finset.range (i + 1) := fun m =>
    eventually_atTop.2 ⟨m, fun i hi => Finset.mem_range.2 (by omega)⟩
  refine ⟨fun i => y i (k i), fun i => g i (k i), fun i => hy i _, fun i => hg i _, ?_, ?_, ?_⟩
  · -- weak convergence, tested on the dense sequence `φ`
    have hB : ∀ i, ‖y i (k i)‖ ≤ N.lower⁻¹ := fun i => by
      simpa using (N.norm_le_mul (y i (k i))).trans
        (mul_le_mul_of_nonneg_left (hy i _) (inv_nonneg.2 N.lower_pos.le))
    intro ψ
    refine tendsto_of_denseRange_of_lipschitz (F := fun i ψ => ψ (y i (k i)))
      (G := fun ψ => ψ q.x) (L := max N.lower⁻¹ ‖q.x‖) (fun i ψ₁ ψ₂ => ?_) (fun ψ₁ ψ₂ => ?_) hφ
      (fun m => ?_) ψ
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).1) (hqx (φ m))
  · -- weak-star convergence, tested on the dense sequence `w`
    have hB : ∀ i, ‖g i (k i)‖ ≤ N.dual.lower⁻¹ := fun i => by
      simpa using (N.dual.norm_le_mul (g i (k i))).trans
        (mul_le_mul_of_nonneg_left (hg i _) (inv_nonneg.2 N.dual.lower_pos.le))
    intro v
    refine tendsto_of_denseRange_of_lipschitz (F := fun i v => g i (k i) v)
      (G := fun v => q.f v) (L := max N.dual.lower⁻¹ ‖q.f‖) (fun i v₁ v₂ => ?_)
      (fun v₁ v₂ => ?_) hw (fun m => ?_) v
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).2) (hqf (w m))
  · exact tendsto_of_dist_le_one_div (Eventually.of_forall fun i => (hk i).2) hqa

/-- A bounded weak-star convergent sequence of functionals against the image of a weakly
convergent sequence under a compact operator. -/
theorem tendsto_apply_compact {g : ℕ → StrongDual 𝕜 X} {f : StrongDual 𝕜 X} {B : ℝ}
    (hg : ∀ i, N.dual (g i) ≤ B) (hgf : WeakStarTendsto g f) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {y : ℕ → X} {x : X} (hyx : WeakTendsto 𝕜 y x) :
    Tendsto (fun i => g i (K (y i))) atTop (𝓝 (f (K x))) := by
  have hKy := tendsto_of_isCompactOperator_of_weakTendsto hK hyx
  have hN : Tendsto (fun i => N (K (y i) - K x)) atTop (𝓝 0) :=
    N.tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hKy)
  have h1 : Tendsto (fun i => g i (K (y i)) - g i (K x)) atTop (𝓝 0) := by
    have := hN.const_mul B
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun i => ?_) this
    rw [← map_sub]
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right (hg i) (N.nonneg _))
  have h2 := h1.add (hgf (K x))
  simp only [sub_add_cancel, zero_add] at h2
  exact h2

/-- Along a defining sequence of `p`, `g i (T (y i)) → W(p)(T)` for every operator `T`
(blueprint §2.2; `T = λ I + K` with `K` compact, `K (y i) → K x` in norm). -/
theorem tendsto_apply_of_defining (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X} (hg : ∀ i, N.dual (g i) ≤ 1)
    (hyx : WeakTendsto 𝕜 y p.x) (hgf : WeakStarTendsto g p.f)
    (ha : Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)) (T : X →L[𝕜] X) :
    Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
  obtain ⟨c, K, hK, rfl⟩ := hT T
  rw [W_apply_smul_add hz1 (hzK K hK)]
  refine ((ha.const_mul c).add (tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    smul_eq_mul]

/-- Continuity of `W` along convergent sequences of parameters bounded by one: `W(p i)(T) →
W(q)(T)` (compactness of the compact part of `T`). -/
theorem tendsto_W_of_conv (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ℕ → Param 𝕜 X}
    {q : Param 𝕜 X} (hf : ∀ i, N.dual (p i).f ≤ 1) (hpq : Conv p q) (T : X →L[𝕜] X) :
    Tendsto (fun i => (p i).W z T) atTop (𝓝 (q.W z T)) := by
  obtain ⟨hx, hfc, ha⟩ := hpq
  obtain ⟨c, K, hK, rfl⟩ := hT T
  simp only [W_apply_smul_add hz1 (hzK K hK)]
  exact (ha.const_mul c).add (tendsto_apply_compact hf hfc hK hx)

/-- Lipschitz bounds of the norm metric (blueprint §2.2), for heads in the unit balls. -/
theorem norm_c_sub_le {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1) (hqx : N q.x ≤ 1) :
    ‖p.c - q.c‖ ≤ D N p q := by
  have h1 : ‖p.f (p.x - q.x)‖ ≤ N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (p.x - q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * N (p.x - q.x) := mul_le_mul_of_nonneg_right hpf (N.nonneg _)
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) q.x‖ ≤ N.dual (p.f - q.f) :=
    calc _ ≤ N.dual (p.f - q.f) * N q.x := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * 1 := mul_le_mul_of_nonneg_left hqx (N.dual.nonneg _)
      _ = _ := mul_one _
  have heq : p.c - q.c = (p.a - q.a) - (p.f (p.x - q.x) + (p.f - q.f) q.x) := by
    simp only [c, map_sub, sub_apply]
    ring
  rw [heq, D]
  calc _ ≤ ‖p.a - q.a‖ + (‖p.f (p.x - q.x)‖ + ‖(p.f - q.f) q.x‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

theorem norm_W_sub_le {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1)
    (hqx : N q.x ≤ 1) (T : X →L[𝕜] X) :
    ‖p.W z T - q.W z T‖ ≤ 2 * D N p q * N.opNorm T := by
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T (p.x - q.x))‖ ≤ N.opNorm T * N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (T (p.x - q.x)) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * N (p.x - q.x)) :=
          mul_le_mul hpf (N.le_opNorm _ _) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) (T q.x)‖ ≤ N.dual (p.f - q.f) * N.opNorm T :=
    calc _ ≤ N.dual (p.f - q.f) * N (T q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * (N.opNorm T * 1) :=
          mul_le_mul_of_nonneg_left ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqx hT)) (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖(p.c - q.c) * z T‖ ≤ D N p q * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_sub_le hpf hqx) (hz T) (norm_nonneg _) (D_nonneg _ _)
  have heq : p.W z T - q.W z T =
      p.f (T (p.x - q.x)) + (p.f - q.f) (T q.x) + (p.c - q.c) * z T := by
    simp only [W_apply, map_sub, sub_apply]
    ring
  have hD : N (p.x - q.x) + N.dual (p.f - q.f) ≤ D N p q := by
    rw [D]
    linarith [norm_nonneg (p.a - q.a)]
  rw [heq]
  calc _ ≤ ‖p.f (T (p.x - q.x))‖ + ‖(p.f - q.f) (T q.x)‖ + ‖(p.c - q.c) * z T‖ :=
        norm_add₃_le
    _ ≤ N.opNorm T * N (p.x - q.x) + N.dual (p.f - q.f) * N.opNorm T +
        D N p q * N.opNorm T := by gcongr
    _ ≤ 2 * D N p q * N.opNorm T := by nlinarith [mul_le_mul_of_nonneg_left hD hT]

theorem abs_H_sub_le (p q : Param 𝕜 X) : |H N p - H N q| ≤ D N p q / 20 := by
  have h1 := abs_le.1 (N.abs_sub_le p.x q.x)
  have h2 := abs_le.1 (N.dual.abs_sub_le p.f q.f)
  have h3 := norm_nonneg (p.a - q.a)
  simp only [H, D]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem H_mem {p : Param 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    9 / 10 ≤ H N p ∧ H N p ≤ 1 := by
  have := N.nonneg p.x
  have := N.dual.nonneg p.f
  constructor <;> · rw [H]; linarith

theorem A_mem {δ : ℝ} (hδ : 0 ≤ δ) {p : Param 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    1 + 9 / 10 * δ ≤ A N δ p ∧ A N δ p ≤ 1 + δ := by
  obtain ⟨h1, h2⟩ := H_mem hx hf
  constructor <;> · rw [A]; nlinarith

end Param

end NormAttainment
