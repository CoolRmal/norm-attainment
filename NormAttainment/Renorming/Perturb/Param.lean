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
  sorry

/-- **`𝒲` is closed under limits of sequences** (blueprint §2.4): a diagonal argument along
countable dense subsets of `X*` and `X` (both separable). -/
theorem IsParam.of_conv [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (hp : ∀ i, IsParam N (p i)) (hpq : Conv p q) :
    IsParam N q := by
  sorry

/-- Along a defining sequence of `p`, `g i (T (y i)) → W(p)(T)` for every operator `T`
(blueprint §2.2; `T = λ I + K` with `K` compact, `K (y i) → K x` in norm). -/
theorem tendsto_apply_of_defining (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X} (hy : ∀ i, N (y i) ≤ 1) (hg : ∀ i, N.dual (g i) ≤ 1)
    (hyx : WeakTendsto 𝕜 y p.x) (hgf : WeakStarTendsto g p.f)
    (ha : Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)) (T : X →L[𝕜] X) :
    Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
  sorry

/-- Continuity of `W` along convergent sequences of parameters bounded by one: `W(p i)(T) →
W(q)(T)` (compactness of the compact part of `T`). -/
theorem tendsto_W_of_conv (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ℕ → Param 𝕜 X}
    {q : Param 𝕜 X} (hf : ∀ i, N.dual (p i).f ≤ 1) (hpq : Conv p q) (T : X →L[𝕜] X) :
    Tendsto (fun i => (p i).W z T) atTop (𝓝 (q.W z T)) := by
  sorry

/-- Lipschitz bounds of the norm metric (blueprint §2.2), for heads in the unit balls. -/
theorem norm_c_sub_le {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1) (hqx : N q.x ≤ 1) :
    ‖p.c - q.c‖ ≤ D N p q := by
  sorry

theorem norm_W_sub_le {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1)
    (hqx : N q.x ≤ 1) (T : X →L[𝕜] X) :
    ‖p.W z T - q.W z T‖ ≤ 2 * D N p q * N.opNorm T := by
  sorry

theorem abs_H_sub_le (p q : Param 𝕜 X) : |H N p - H N q| ≤ D N p q / 20 := by
  sorry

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
