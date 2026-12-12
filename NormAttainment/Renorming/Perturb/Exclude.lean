module

public import NormAttainment.Renorming.Perturb.Gain
public import NormAttainment.Renorming.Perturb.LocalTest
public import NormAttainment.Renorming.Perturb.Drop
public import NormAttainment.Renorming.Bad

/-!
# Excluding large evaluations

Blueprint `blueprint/Perturb.md`, §11. Fix the scheme `F`, the new norm `N' = F.newNorm δ γ`
and a norm `M` with `d(M, N') < ξ` that is bad via `T = c • 1 + K`.

* `Standing F J b a₀ θ s δ γ κ ξ`: the standing assumptions (choices, trace functional, local
  tests, drop).
* `BadOp`: the properties of `T` used below; `BadOp.of_isBadFor` (proved).
* `Large ξ T y g`: (renorm:large).
* `Standing.exists_selection` (leaf, §11.1), `Standing.not_large_old` (leaf, §11.2).
* `NewCase`: both sides lifted; leaves `Standing.not_newCase_bdd` (§11.4),
  `Standing.not_newCase_lt`, `Standing.not_newCase_gt` (§11.5), `Standing.not_newCase_ne`,
  `Standing.not_newCase_pos`, `Standing.not_newCase_zero` (§11.7); the case split
  `Standing.not_newCase` (§11.3).
* `Standing.not_isBadFor`: the conclusion of §11.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Comparison of operator norms of comparable norms. -/
theorem EquivNorm.opNorm_le_mul_of_le {N M : EquivNorm 𝕜 X} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h₁ : ∀ x, N x ≤ a * M x) (h₂ : ∀ x, M x ≤ b * N x) (T : X →L[𝕜] X) :
    N.opNorm T ≤ a * b * M.opNorm T := by
  refine N.opNorm_le (mul_nonneg (mul_nonneg ha hb) (M.opNorm_nonneg T)) fun x => ?_
  calc N (T x) ≤ a * M (T x) := h₁ _
    _ ≤ a * (M.opNorm T * M x) := mul_le_mul_of_nonneg_left (M.le_opNorm T x) ha
    _ ≤ a * (M.opNorm T * (b * N x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (M.opNorm_nonneg T)) ha
    _ = a * b * M.opNorm T * N x := by ring

/-- Large evaluations (renorm:large): eventually `|g i (T (y i))| ≥ e^{-2ξ} - ε`, for every
`ε > 0`. -/
def Large (ξ : ℝ) (T : X →L[𝕜] X) (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, Real.exp (-(2 * ξ)) - ε ≤ ‖g i (T (y i))‖

theorem Large.comp {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (h : Large ξ T y g) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Large ξ T (y ∘ φ) (g ∘ φ) := fun ε hε => hφ.eventually (h ε hε)

/-- The properties of the bad operator `T = c • 1 + K` used in the exclusion (blueprint §11). -/
structure BadOp (J : X →L[𝕜] H) (b a₀ δ ξ : ℝ) (N N' : EquivNorm 𝕜 X) (c : 𝕜)
    (K : X →L[𝕜] X) : Prop where
  compact : IsCompactOperator K
  norm_c : ‖c‖ ≤ 1 - 4 * b
  sep : SepCond J b a₀ c K
  opNorm_new : N'.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)
  opNorm_old :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)

/-- The standing assumptions of the exclusion step (blueprint §11). -/
structure Standing {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : Partition N ρ r d} (F : Families N z P η) (J : X →L[𝕜] H)
    (b a₀ θ s δ γ κ ξ : ℝ) : Prop where
  reflexive : IsReflexive 𝕜 X
  scalarPlusCompact : IsScalarPlusCompact 𝕜 X
  choice : Choice θ s ρ δ γ r κ d η ξ
  z_id : z (ContinuousLinearMap.id 𝕜 X) = 1
  z_compact : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
  norm_z_le : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T
  test₁ : LocalTest₁ N b θ s
  test₂ : LocalTest₂ N J z b a₀ θ s ρ
  drop : Drop N r κ

/-- Both sides lifted (blueprint §11.3): `y i = Y_{ℓ i}` and `g i = G_{ℓ' i}` for valid lifts,
with `y i ⇀ y₀`, `N y₀ ≤ 1 - 3 θ` and large evaluations. -/
structure NewCase {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : Partition N ρ r d} (F : Families N z P η) (θ δ γ ξ : ℝ) (T : X →L[𝕜] X)
    (ℓ ℓ' : ℕ → Lift) : Prop where
  valid : ∀ i, F.Valid (ℓ i)
  valid' : ∀ i, F.Valid (ℓ' i)
  weak : ∃ y₀, WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ i)) y₀ ∧ N y₀ ≤ 1 - 3 * θ
  large : Large ξ T (fun i => F.Y δ γ (ℓ i)) (fun i => F.G δ γ (ℓ' i))

section

variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} {F : Families N z P η} {J : X →L[𝕜] H}
  {b a₀ θ s δ γ κ ξ : ℝ}

theorem NewCase.comp {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → Lift} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨hv, hv', ⟨y₀, hy, hy₀⟩, hL⟩ := h
  exact ⟨fun i => hv _, fun i => hv' _, ⟨y₀, hy.comp_strictMono hφ, hy₀⟩,
    hL.comp hφ.tendsto_atTop⟩

/-- The bad operator of a bad norm near the new norm. -/
theorem BadOp.of_isBadFor (hC : Choice θ s ρ δ γ r κ d η ξ) {M : EquivNorm 𝕜 X}
    (hM : dist M (F.newNorm δ γ) < ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hbad : M.IsBadFor J b a₀ c K) : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K := by
  have hnew : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      Real.exp (2 * ξ) := by
    have := EquivNorm.opNorm_le_mul_of_le (N := F.newNorm δ γ) (M := M)
      (Real.exp_pos ξ).le (Real.exp_pos ξ).le (fun x => EquivNorm.le_exp_mul_of_dist_lt' hM x)
      (fun x => EquivNorm.le_exp_mul_of_dist_lt hM x) (c • ContinuousLinearMap.id 𝕜 X + K)
    rw [hbad.opNorm_eq, mul_one, ← Real.exp_add] at this
    rwa [two_mul]
  refine ⟨hbad.isCompactOperator, hbad.norm_le, hbad.sep, hnew, ?_⟩
  have hC1 := hC.one_le_C
  have := EquivNorm.opNorm_le_mul_of_le (N := N) (M := F.newNorm δ γ) (by linarith)
    (by linarith) (F.le_newNorm hC) (F.newNorm_le hC) (c • ContinuousLinearMap.id 𝕜 X + K)
  calc _ ≤ _ := this
    _ ≤ (1 + 11 / 10 * δ) * (1 + 11 / 10 * δ) * Real.exp (2 * ξ) :=
        mul_le_mul_of_nonneg_left hnew (by nlinarith)
    _ = _ := by ring

/-! ### Leaves -/

/-- **Selection** (blueprint §11.1, leaf): from the badness of `M`, vectors `y i` of the
generating set `(B ∩ V°) ∪ U` of the new unit ball (norming `f i ∘ T`), weakly convergent to
`y₀` with `N y₀ ≤ 1 - 3 θ` (local test (1)), and functionals `g i ∈ B* ∪ V` (by (N2)) with
large evaluations. -/
theorem Standing.exists_selection [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNorm 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) :
    ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X),
      (∀ i, (N (y i) ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h (y i)‖ ≤ 1) ∨ y i ∈ F.U δ γ) ∧
      (∀ i, N.dual (g i) ≤ 1 ∨ g i ∈ F.V δ γ) ∧ WeakTendsto 𝕜 y y₀ ∧ N y₀ ≤ 1 - 3 * θ ∧
      Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := by
  sorry

/-- **At most one side lifted** (blueprint §11.2, leaf): a limit parameter `p ∈ 𝒲` of
`(y i, g i / C)` or `(y i / C, g i)` lies in `𝒫_ρ` by local test (2), and the gain at `p`
contradicts the large evaluations. -/
theorem Standing.not_large_old [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ) (hg : ∀ i, N.dual (g i) ≤ 1 + 11 / 10 * δ)
    (hor : ∀ i, N (y i) ≤ 1 ∨ N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ) (hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g) : False := by
  sorry

/-- **Case (a)** (blueprint §11.4, leaf): a fixed region and residual; then `y i` stays within
`6 r + 12 √γ` of `y₀`. -/
theorem Standing.not_newCase_bdd (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') {n k : ℕ}
    (hn : ∀ i, (ℓ i).n = n) (hk : ∀ i, (ℓ i).k = k) : False := by
  sorry

/-- **Case (b), primal side later** (blueprint §11.5, leaf). -/
theorem Standing.not_newCase_lt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hlt : ∀ i, (ℓ' i).n < (ℓ i).n) (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    False := by
  sorry

/-- **Case (b), dual side later** (blueprint §11.5, leaf). -/
theorem Standing.not_newCase_gt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hgt : ∀ i, (ℓ i).n < (ℓ' i).n) (htend : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    False := by
  sorry

/-- **Case (c), distinct residuals** (blueprint §11.7, leaf): `|1 - t| ≤ γ`. -/
theorem Standing.not_newCase_ne (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k ≠ (ℓ' i).k)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  sorry

/-- **Case (c), equal residuals, `t ∈ {γ, 2γ}`** (blueprint §11.7, leaf): the gain at the
representative with the larger scale factor. -/
theorem Standing.not_newCase_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k = (ℓ' i).k) (hne : ∀ i, ℓ i ≠ ℓ' i)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  sorry

/-- **Case (c), equal lifts, `t = 0`** (blueprint §11.7, leaf): the limit parameter `p ∈ 𝒫_ρ`
of the representatives, the drop (renorm:drop) along the escaping representatives (P3), and
the gain at `p`. -/
theorem Standing.not_newCase_zero [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  sorry

/-- **The case split** (blueprint §11.3, leaf): pass to a subsequence in one of the cases
(a), (b), (c). -/
theorem Standing.not_newCase [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') : False := by
  sorry

/-! ### The exclusion -/

/-- **No norm near the new norm is bad** (blueprint §11). -/
theorem Standing.not_isBadFor [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNorm 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) : False := by
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  obtain ⟨y, g, y₀, hy, hg, hyy, hy₀, hL⟩ := hS.exists_selection hM hbad
  have hC1 := hC.one_le_C
  by_cases hfr : ∃ᶠ i in atTop, ¬ (y i ∈ F.U δ γ ∧ g i ∈ F.V δ γ)
  · -- at most one side lifted, along a subsequence
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old hB (y := y ∘ φ) (g := g ∘ φ) (y₀ := y₀) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (hyy.comp_strictMono hφ) hy₀ (hL.comp hφ.tendsto_atTop)
    · rcases hy (φ i) with h | h
      · exact h.1.trans hC1
      · exact F.forall_U_le hC _ h
    · rcases hg (φ i) with h | h
      · exact h.trans hC1
      · exact F.forall_V_le hC _ h
    · rcases hy (φ i) with h | h
      · exact Or.inl h.1
      · rcases hg (φ i) with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ (hφP i)
  · -- both sides lifted on a tail
    rw [Filter.not_frequently] at hfr
    simp only [not_not] at hfr
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hfr
    have hU : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).1
    have hV : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).2
    choose ℓ hℓ hℓY using hU
    choose ℓ' hℓ' hℓG using hV
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h1 : (fun i => F.Y δ γ (ℓ i)) = y ∘ fun i => i + i₀ := funext hℓY
    have h2 : (fun i => F.G δ γ (ℓ' i)) = g ∘ fun i => i + i₀ := funext hℓG
    refine hS.not_newCase hB (ℓ := ℓ) (ℓ' := ℓ') ⟨hℓ, hℓ', ⟨y₀, ?_, hy₀⟩, ?_⟩
    · rw [h1]
      exact hyy.comp_strictMono hshift
    · rw [h1, h2]
      exact hL.comp hshift.tendsto_atTop

end

end NormAttainment
