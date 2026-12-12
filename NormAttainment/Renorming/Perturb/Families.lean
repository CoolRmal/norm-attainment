module

public import NormAttainment.Renorming.Perturb.Scheme

/-!
# Existence of the partition and of the finite families

Blueprint `blueprint/Perturb.md`, §6 and §7.2–§7.5.

* `exists_partition` (leaf, §6): regions and cells from a dense sequence of parameters.
* `ResidualFamily N z p ε xs fs`: a finite residual family of `p ∈ 𝒲` at tolerance `ε`, tested
  against finite sets `xs ⊆ X`, `fs ⊆ X*`, with Mazur weights (§7.2).
  `exists_residual_seq` (leaf: thinning of a defining sequence) and `exists_mazur` (leaf: Mazur's
  lemma in `X × X* × 𝓛(X)* × C(K₁) × C(K₂)`) give `exists_residualFamily`;
  `ResidualFamily.exists_allowed` (leaf, §7.3) is the deletion step.
* `CodeFamily N z ε xs fs`: a finite code family (§7.4); `exists_code_seq` (leaf) and
  `exists_mazur` give `exists_codeFamily`.
* `exists_families` (leaf, §7.5): the recursion over regions and cells.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### The partition -/

/-- **Regions and cells** (blueprint §6, leaf): the parameters form a separable space for the
norm metric `D`; regions are the first-hit cells of a dense sequence at radius `r / 2`, cells
those at radius `d / 2`. -/
theorem exists_partition [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (N : EquivNorm 𝕜 X) (ρ : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    Nonempty (Partition N ρ r d) := by
  sorry

/-! ### Residual families -/

/-- A finite residual family of a parameter `p ∈ 𝒲` at tolerance `ε`, tested against the finite
sets `xs` and `fs`, with Mazur weights `w` (blueprint §7.2). -/
structure ResidualFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X)
    (ε : ℝ) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  R : Finset ℕ
  u : ℕ → X
  v : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_add_u : ∀ k ∈ R, N (p.x + u k) ≤ 1
  dual_add_v : ∀ k ∈ R, N.dual (p.f + v k) ≤ 1
  diag : ∀ k ∈ R, ‖v k (u k) - p.c‖ ≤ ε
  offdiag : ∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → ‖v k' (u k)‖ ≤ ε
  head : ∀ k ∈ R, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε
  test_x : ∀ k ∈ R, ∀ x ∈ xs, ‖v k x‖ ≤ ε
  test_f : ∀ k ∈ R, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k ∈ R, w k = 1
  mazur_u : N (∑ k ∈ R, ((w k : ℝ) : 𝕜) • u k) ≤ ε
  mazur_v : N.dual (∑ k ∈ R, ((w k : ℝ) : 𝕜) • v k) ≤ ε
  mazur_uv : ∀ T : X →L[𝕜] X,
    ‖∑ k ∈ R, ((w k : ℝ) : 𝕜) * v k (T (u k)) - p.c * z T‖ ≤ ε * N.opNorm T
  /-- (renorm:abs) -/
  abs_u : ∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ R, w k * ‖g (u k)‖ ≤ ε ^ 2
  /-- (renorm:abs) -/
  abs_v : ∀ y : X, N y ≤ 1 → ∑ k ∈ R, w k * ‖v k y‖ ≤ ε ^ 2

/-- **Thinning a defining sequence** (blueprint §7.2, leaf): residual sequences of `p ∈ 𝒲` that
are weakly (weak-star) null, with `v k (T (u k)) → c_p z(T)`, and with all diagonal,
off-diagonal, head and test pairings within `ε`. -/
theorem exists_residual_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ → X) (v : ℕ → StrongDual 𝕜 X), (∀ k, N (p.x + u k) ≤ 1) ∧
      (∀ k, N.dual (p.f + v k) ≤ 1) ∧ WeakTendsto 𝕜 u 0 ∧ WeakStarTendsto v 0 ∧
      (∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T))) ∧
      (∀ k, ‖v k (u k) - p.c‖ ≤ ε) ∧ (∀ k k', k ≠ k' → ‖v k' (u k)‖ ≤ ε) ∧
      (∀ k, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧ (∀ k, ∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧
      (∀ k, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε) := by
  sorry

/-- **Mazur's lemma for pairs** (blueprint §7.2, leaf). For bounded sequences `u k ⇀ 0` in `X`
and `v k → 0` weak-star in `X*` with `v k (T (u k)) → Φ T` for every operator `T`, a single
convex combination of a tail makes small: `∑ w u`, `∑ w v`, `∑ w (u ⊗ v) - Φ` (in `𝓛(X)*`), and
the averages of `|g (u k)|` over `g ∈ B*` and of `|v k y|` over `y ∈ B` (via weak nullity in
`C(K₁, ℝ)` and `C(K₂, ℝ)`, `K₁ = B*` weak-star and `K₂ = B` weak, both compact). Uses the
reflexivity of `𝓛(X)` (`isReflexive_opSpace`). -/
theorem exists_mazur [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X)
    {u : ℕ → X} {v : ℕ → StrongDual 𝕜 X} {B : ℝ} (hu : ∀ k, N (u k) ≤ B)
    (hv : ∀ k, N.dual (v k) ≤ B) (hu0 : WeakTendsto 𝕜 u 0) (hv0 : WeakStarTendsto v 0)
    {Φ : StrongDual 𝕜 (X →L[𝕜] X)} (huv : ∀ T, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (Φ T)))
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) ≤ ε ∧ N.dual (∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) ≤ ε ∧
      (∀ T : X →L[𝕜] X, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T‖ ≤ ε * N.opNorm T) ∧
      (∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ S, w k * ‖g (u k)‖ ≤ ε) ∧
      (∀ y : X, N y ≤ 1 → ∑ k ∈ S, w k * ‖v k y‖ ≤ ε) := by
  sorry

/-- **Residual families exist** (blueprint §7.2): `exists_residual_seq` followed by
`exists_mazur` at tolerance `ε ^ 2`. -/
theorem exists_residualFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Nonempty (ResidualFamily N z p ε xs fs) := by
  sorry

/-- **Deletion** (blueprint §7.3, leaf): for heads `(x, f) ∈ B × B*`, discarding the residuals
with `|f (u k)| > ε` or `|v k x| > ε` (mass `≤ 2 ε` by Markov and (renorm:abs)) and
renormalizing keeps the Mazur bounds at level `26 ε`. -/
theorem ResidualFamily.exists_allowed {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : Param 𝕜 X} (hp : p.IsParam N) {ε : ℝ}
    {xs : Finset X} {fs : Finset (StrongDual 𝕜 X)} (F : ResidualFamily N z p ε xs fs)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {x : X} {f : StrongDual 𝕜 X} (hx : N x ≤ 1)
    (hf : N.dual f ≤ 1) :
    ∃ (R' : Finset ℕ) (w' : ℕ → ℝ), R' ⊆ F.R ∧ (∀ k, 0 ≤ w' k) ∧ ∑ k ∈ R', w' k = 1 ∧
      (∀ k ∈ R', ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε) ∧
      N (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.u k) ≤ 26 * ε ∧
      N.dual (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.v k) ≤ 26 * ε ∧
      ∀ T : X →L[𝕜] X,
        ‖∑ k ∈ R', ((w' k : ℝ) : 𝕜) * F.v k (T (F.u k)) - p.c * z T‖ ≤ 26 * ε * N.opNorm T := by
  sorry

/-! ### Code families -/

/-- A finite code family at tolerance `ε`, tested against the finite sets `xs` and `fs`, with
Mazur weights `w` (blueprint §7.4). -/
structure CodeFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (ε : ℝ)
    (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  Q : Finset ℕ
  e : ℕ → X
  e' : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_e : ∀ j ∈ Q, N (e j) ≤ 3
  dual_e' : ∀ j ∈ Q, N.dual (e' j) ≤ 3
  e'_e : ∀ j ∈ Q, e' j (e j) = 1
  offdiag : ∀ j ∈ Q, ∀ j' ∈ Q, j ≠ j' → ‖e' j' (e j)‖ ≤ ε
  test_x : ∀ j ∈ Q, ∀ x ∈ xs, ‖e' j x‖ ≤ ε
  test_f : ∀ j ∈ Q, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j ∈ Q, w j = 1
  mazur : ∀ T : X →L[𝕜] X, ‖∑ j ∈ Q, ((w j : ℝ) : 𝕜) * e' j (T (e j)) - z T‖ ≤ ε * N.opNorm T

/-- **Code sequences** (blueprint §7.4, leaf): a weakly null normalized sequence `e`, with
functionals `e'` (`N* e' ≤ 3`, `e' j (e j) = 1`) that are weak-star null, thinned so that all
off-diagonal and test pairings are within `ε`. -/
theorem exists_code_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNorm 𝕜 X) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ → X) (e' : ℕ → StrongDual 𝕜 X), (∀ j, N (e j) ≤ 3) ∧ (∀ j, N.dual (e' j) ≤ 3) ∧
      (∀ j, e' j (e j) = 1) ∧ WeakTendsto 𝕜 e 0 ∧ WeakStarTendsto e' 0 ∧
      (∀ j j', j ≠ j' → ‖e' j' (e j)‖ ≤ ε) ∧ (∀ j, ∀ x ∈ xs, ‖e' j x‖ ≤ ε) ∧
      (∀ j, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε) := by
  sorry

/-- **Code families exist** (blueprint §7.4): `exists_code_seq` followed by `exists_mazur`
(`e' j (T (e j)) = λ + e' j (K (e j)) → z T` for `T = λ I + K`). -/
theorem exists_codeFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CodeFamily N z ε xs fs) := by
  sorry

/-! ### The recursion -/

/-- **The finite families exist** (blueprint §7.5, leaf): residual families region by region
(`exists_residualFamily` at `base n`, then `ResidualFamily.exists_allowed` for every cell), then
code families cell by cell along an enumeration of `ℕ × ℕ` (`exists_codeFamily`), each tested
against the finitely many earlier objects and against `φ i`, `w i` (`i ≤ n`) for dense sequences
`φ`, `w` of `X*`, `X`, with tolerance `≤ 1 / (n + 1)`. -/
theorem exists_families [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : Partition N ρ r d) {η : ℝ}
    (hη : 0 < η) : Nonempty (Families N z P η) := by
  sorry

end NormAttainment
