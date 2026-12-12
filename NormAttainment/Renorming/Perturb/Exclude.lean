module

public import NormAttainment.Renorming.Perturb.Gain
public import NormAttainment.Renorming.Perturb.LocalTest
public import NormAttainment.Renorming.Perturb.Drop
public import NormAttainment.Renorming.Bad
public import NormAttainment.Renorming.Perturb.Exclude.Cases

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

/-! ### Auxiliary facts -/

/-- Large evaluations are incompatible with an eventual bound `B + a i` with `B < e^{-2ξ}` and
`a i → 0`. -/
theorem Large.false_of_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ))) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hle : ∀ᶠ i in atTop, ‖g i (T (y i))‖ ≤ B + a i) : False := by
  have hε : 0 < (Real.exp (-(2 * ξ)) - B) / 2 := by linarith
  obtain ⟨i, h1, h2, h3⟩ := ((hL _ hε).and (hle.and (ha.eventually (gt_mem_nhds hε)))).exists
  linarith

theorem Large.false_of_forall_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X}
    {g : ℕ → StrongDual 𝕜 X} (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ)))
    (hle : ∀ i, ‖g i (T (y i))‖ ≤ B) : False :=
  hL.false_of_le hB (a := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun i => by simpa using hle i)

/-- Pass to a subsequence along which a frequent property holds. -/
theorem NewCase.extract {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → Lift} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {p : ℕ → Prop} (hp : ∃ᶠ i in atTop, p i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, p (φ i)) ∧ NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨φ, hφ, hpφ⟩ := Filter.extraction_of_frequently_atTop hp
  exact ⟨φ, hφ, hpφ, h.comp hφ⟩

/-- The trace functional forces `X ≠ 0`, and the local test (1) at `T = 1` then forces
`b > 0`. -/
theorem Standing.b_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) : 0 < b := by
  have hC := hS.choice
  by_contra hb
  push Not at hb
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ContinuousLinearMap.id 𝕜 X = 0 := ContinuousLinearMap.ext fun x => by simp [h x]
    have h1 := hS.z_id
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hNx := N.pos_of_ne_zero hx
  have hNy : N ((((N x)⁻¹ : ℝ) : 𝕜) • x) = 1 := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hNx.le), inv_mul_cancel₀ hNx.ne']
  have hy0 : (((N x)⁻¹ : ℝ) : 𝕜) • x ≠ 0 := fun h => by
    rw [h, map_zero] at hNy
    exact zero_ne_one hNy
  obtain ⟨f, hf, hfy⟩ := N.exists_dual_eq_one hy0
  have hT : ∀ v : X, ((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) v = v := fun v => by simp
  have hev : ∀ _ : ℕ, 1 - s ≤
      ‖f (((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) ((((N x)⁻¹ : ℝ) : 𝕜) • x))‖ := fun _ => by
    rw [hT, hfy, hNy, RCLike.ofReal_one, norm_one]
    linarith [hC.s_pos]
  have h := hS.test₁ 1 0 isCompactOperator_zero (by simp)
    ((N.opNorm_le zero_le_one fun v => by rw [hT, one_mul]).trans (by linarith [hC.s_pos]))
    (fun _ => (((N x)⁻¹ : ℝ) : 𝕜) • x) (fun _ => f) ((((N x)⁻¹ : ℝ) : 𝕜) • x) f
    (fun _ => hNy.le) (fun _ => hf.le) (WeakTendsto.const _) (WeakStarTendsto.const f)
    (by rw [hf]; linarith) hev
  rw [hNy] at h
  linarith [hC.θ_pos]

theorem Standing.norm_c_le_one (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) : ‖c‖ ≤ 1 := by
  have := hS.b_pos
  have := hB.norm_c
  linarith

theorem Standing.τ_le_two (hS : Standing F J b a₀ θ s δ γ κ ξ) :
    (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
  have := Exclusion.τ_le hS.choice
  have := Exclusion.δ_le hS.choice
  linarith

theorem Standing.opNorm_le_one_add (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜}
    {K : X →L[𝕜] X} (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s :=
  hB.opNorm_old.trans (Exclusion.τ_le_one_add hS.choice)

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
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  have hc := hS.norm_c_le_one hB
  have hb := hS.b_pos
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have heξ := Real.exp_pos ξ
  -- comparison of the dual norms
  have hN'M : ∀ f, (F.newNorm δ γ).dual f ≤ Real.exp ξ * M.dual f := fun f =>
    EquivNorm.dual_le_of_le heξ.le (fun x => EquivNorm.le_exp_mul_of_dist_lt hM x) f
  have hMN' : ∀ f, M.dual f ≤ Real.exp ξ * (F.newNorm δ γ).dual f := fun f =>
    EquivNorm.dual_le_of_le heξ.le (fun x => EquivNorm.le_exp_mul_of_dist_lt' hM x) f
  have hNN' : ∀ f, N.dual f ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f := fun f =>
    EquivNorm.dual_le_of_le hCpos.le (fun x => F.newNorm_le hC x) f
  obtain ⟨f, f₀, hf, hff, hf₀, hfT⟩ := hbad.bad
  have hMf : ∀ i, (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := fun i => by
    rw [inv_mul_le_iff₀ heξ]
    exact hMN' _
  -- the vectors `y i`, almost norming `f i ∘ T` for the new norm (N3)
  have hy : ∀ i : ℕ, ∃ v : X, ((N v ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h v‖ ≤ 1) ∨ v ∈ F.U δ γ) ∧
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) < ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) v)‖ := fun i => by
    have hlt : (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) <
        (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := by
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.exists_lt_of_lt_dual_newNorm hC hlt with ⟨v, hv1, hv2, hv3⟩ | ⟨v, hv, hv'⟩
    · exact ⟨v, Or.inl ⟨hv1, hv2⟩, hv3⟩
    · exact ⟨v, Or.inr hv, hv'⟩
  choose y hyS hyf using hy
  -- the functionals `g i`, almost norming `T (y i)` for the new norm (N2)
  have hg : ∀ i : ℕ, ∃ w : StrongDual 𝕜 X, (N.dual w ≤ 1 ∨ w ∈ F.V δ γ) ∧
      (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ - 1 / ((i : ℝ) + 1) <
        ‖w ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h1 : ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
        Real.exp ξ * F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      refine ((F.newNorm δ γ).norm_apply_le_dual_mul _ _).trans ?_
      have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
      rw [mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 ((F.newNorm δ γ).nonneg _)
    have hlt : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ -
        1 / ((i : ℝ) + 1) < F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      have h2 : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
          F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
        rw [inv_mul_le_iff₀ heξ]
        exact h1
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.lt_or_exists_lt_of_lt_newNorm hC hlt with h | ⟨w, hw, hw'⟩
    · obtain ⟨w, hw1, hwx⟩ := N.exists_dual_le_one ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))
      refine ⟨w, Or.inl hw1, ?_⟩
      rw [hwx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      exact h
    · exact ⟨w, Or.inr hw, hw'⟩
  choose g hgS hgf using hg
  -- large evaluations
  have hlow : ∀ i, (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1) ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h2 := mul_le_mul_of_nonneg_left (by linarith [hyf i, hMf i] :
      (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) ≤ ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖)
      (inv_nonneg.2 heξ.le)
    linarith [hgf i]
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 : Tendsto (fun i => (Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) atTop
      (𝓝 (Real.exp (-ξ))) := by
    have := (hfT.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * 1 - 0 = Real.exp (-ξ) by
      rw [mul_one, sub_zero, Real.exp_neg]] at this
  have hlim2 : Tendsto (fun i => (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1)) atTop (𝓝 (Real.exp (-(2 * ξ)))) := by
    have := (hlim1.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * Real.exp (-ξ) - 0 = Real.exp (-(2 * ξ)) by
      rw [sub_zero, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring] at this
  have hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := fun ε hε =>
    (hlim2.eventually (lt_mem_nhds (by linarith :
      Real.exp (-(2 * ξ)) - ε < Real.exp (-(2 * ξ))))).mono fun i hi => hi.le.trans (hlow i)
  -- the tail on which the local test (1) applies
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
    (hlim1.eventually (lt_mem_nhds (Exclusion.selection_lt hC)))
  have hbig : ∀ i ≥ i₀, (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) ≤
      ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i hi => by
    linarith [hi₀ i hi, hyf i, hMf i]
  -- a weakly convergent subsequence of the tail
  have hyN : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ := fun i => by
    rcases hyS i with h | h
    · linarith [h.1]
    · exact F.forall_U_le hC _ h
  obtain ⟨φ, y₀, hφ, hyφ, -⟩ := exists_weakTendsto_subseq hS.reflexive
    (u := fun i => y (i + i₀)) (C := N.lower⁻¹ * (1 + 11 / 10 * δ)) fun i =>
      (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hyN _) (inv_nonneg.2 N.lower_pos.le))
  have hψ : StrictMono fun i => φ i + i₀ := fun a b hab => Nat.add_lt_add_right (hφ hab) i₀
  -- the local test (1) for `(y i / C, f i / (C e^ξ))`
  have hNf : ∀ i, N.dual (f i) ≤ (1 + 11 / 10 * δ) * Real.exp ξ := fun i => by
    have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
    rw [mul_one] at h2
    exact (hNN' (f i)).trans (mul_le_mul_of_nonneg_left h2 hCpos.le)
  have hNf₀ : N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := by
    have h2 := (hN'M f₀).trans (mul_le_mul_of_nonneg_left hf₀ heξ.le)
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f₀ := hNN' f₀
      _ ≤ (1 + 11 / 10 * δ) * (Real.exp ξ * (1 - b)) := mul_le_mul_of_nonneg_left h2 hCpos.le
      _ = _ := by ring
  have hDpos : 0 < (1 + 11 / 10 * δ) * Real.exp ξ := mul_pos hCpos heξ
  have hy1 : ∀ i, N ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)) ≤ 1 := fun i => by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos, mul_one]
    exact hyN _
  have hg1 : ∀ i, N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀)) ≤ 1 :=
    fun i => by
      rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos, mul_one]
      exact hNf _
  have hg₀ : N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f₀) ≤ 1 - b / 2 := by
    rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos]
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := hNf₀
      _ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hDpos.le
  have hCne : 1 + 11 / 10 * δ ≠ 0 := hCpos.ne'
  have heξne : Real.exp ξ ≠ 0 := heξ.ne'
  have hev : ∀ i, 1 - s ≤ ‖(((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀))
      ((c • ContinuousLinearMap.id 𝕜 X + K) ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)))‖ :=
    fun i => by
      rw [map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hDpos.le),
        abs_of_nonneg (inv_nonneg.2 hCpos.le)]
      have h1 := hbig (φ i + i₀) (Nat.le_add_left _ _)
      have h2 : ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
          ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) = 1 - s := by
        calc ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
              ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) =
            (((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ) * Real.exp ξ)) *
              (((1 + 11 / 10 * δ)⁻¹ * (1 + 11 / 10 * δ)) * (1 - s)) := by ring
          _ = 1 - s := by rw [inv_mul_cancel₀ hDpos.ne', inv_mul_cancel₀ hCne, one_mul, one_mul]
      calc 1 - s = _ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hCpos.le)) (inv_nonneg.2 hDpos.le)
  have h₁ := hS.test₁ c K hB.compact hc (hS.opNorm_le_one_add hB) _ _ _ _ hy1 hg1
    (hyφ.const_smul _) ((hff.comp_strictMono hψ).const_smul _) hg₀ hev
  have hy₀ : N y₀ ≤ 1 - 3 * θ := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos] at h₁
    exact h₁.trans (Exclusion.selection_le hC)
  exact ⟨fun i => y (φ i + i₀), fun i => g (φ i + i₀), y₀, fun i => hyS _, fun i => hgS _,
    hyφ, hy₀, hL.comp hψ.tendsto_atTop⟩

/-- The core of §11.2: sequences in the unit balls `B`, `B*` with evaluations eventually at least
`e^{-2ξ} / C - ε`. -/
theorem Standing.not_large_old_aux [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1) (hg : ∀ i, N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ)
    (hL : ∀ ε > 0, ∀ᶠ i in atTop, (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) - ε ≤
      ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hgy : ∀ i, ‖g i (y i)‖ ≤ 1 := fun i => by
    have h1 := N.norm_apply_le_dual_mul (g i) (y i)
    have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
      mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
    linarith
  -- a limit parameter of `(y i, g i, g i (y i))`
  obtain ⟨φ, q, hφ, hqx, hqf, hqa⟩ := Param.exists_conv_subseq hS.reflexive
    (p := fun i => (⟨y i, g i, g i (y i)⟩ : Param 𝕜 X)) (C := 1) hy hg hgy
  have hqx' : WeakTendsto 𝕜 (fun i => y (φ i)) q.x := hqx
  have hqf' : WeakStarTendsto (fun i => g (φ i)) q.f := hqf
  have hqa' : Tendsto (fun i => g (φ i) (y (φ i))) atTop (𝓝 q.a) := hqa
  have hx : q.x = y₀ := hqx'.unique (hyy.comp_strictMono hφ)
  have hqP : q.IsParam N :=
    ⟨fun i => y (φ i), fun i => g (φ i), fun i => hy _, fun i => hg _, hqx', hqf', hqa'⟩
  -- the evaluations converge to `W(q)(T)`
  have hW := Param.tendsto_apply_of_defining hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => hg (φ i)) hqx' hqf' hqa' (c • ContinuousLinearMap.id 𝕜 X + K)
  have hWlow : (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) ≤
      ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    le_of_forall_sub_le fun ε hε =>
      ge_of_tendsto hW.norm (hφ.tendsto_atTop.eventually (hL ε hε))
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    (Exclusion.old_le hC).trans hWlow
  -- `q ∈ 𝒫_ρ` by the local test (2), and the gain at `q`
  have hqx1 : N q.x ≤ 1 - θ := by
    rw [hx]
    linarith [hC.θ_pos]
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx1 hWs
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hA := Param.A_mem hδ hqP.bounds.1 hqP.bounds.2.1
  have hA0 : 0 < 1 + 9 / 10 * δ := by linarith
  have hinv : (Param.A N δ q ^ 2)⁻¹ ≤ ((1 + 9 / 10 * δ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hA0.le hA.1 2)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have i1 : (Param.A N δ q ^ 2)⁻¹ *
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) :=
    mul_le_mul hinv hB.opNorm_new (EquivNorm.opNorm_nonneg _ _) (inv_nonneg.2 (by positivity))
  have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0
  have := Exclusion.old_lt hC
  linarith

/-- **At most one side lifted** (blueprint §11.2, leaf): a limit parameter `p ∈ 𝒲` of
`(y i, g i / C)` or `(y i / C, g i)` lies in `𝒫_ρ` by local test (2), and the gain at `p`
contradicts the large evaluations. -/
theorem Standing.not_large_old [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ) (hg : ∀ i, N.dual (g i) ≤ 1 + 11 / 10 * δ)
    (hor : ∀ i, N (y i) ≤ 1 ∨ N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ) (hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have hCinv : (1 + 11 / 10 * δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
  have hCinv0 : 0 ≤ (1 + 11 / 10 * δ)⁻¹ := inv_nonneg.2 hCpos.le
  by_cases hfr : ∃ᶠ i in atTop, N (y i) ≤ 1
  · -- the vectors lie in `B` along a subsequence: rescale the functionals
    obtain ⟨φ, hφ, hφy⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old_aux hB (y := fun i => y (φ i))
      (g := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • g (φ i)) hφy (fun i => ?_)
      (hyy.comp_strictMono hφ) hy₀ (fun ε hε => ?_)
    · rw [N.dual.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hg _
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]
  · -- the functionals lie in `B*` on a tail: rescale the vectors
    rw [Filter.not_frequently] at hfr
    have hev : ∀ᶠ i in atTop, N.dual (g i) ≤ 1 :=
      hfr.mono fun i hi => (hor i).resolve_left hi
    obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_of_eventually_atTop hev
    refine hS.not_large_old_aux hB (y := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i))
      (g := fun i => g (φ i)) (y₀ := (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y₀) (fun i => ?_) hφg
      ((hyy.comp_strictMono hφ).const_smul _) ?_ (fun ε hε => ?_)
    · rw [N.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hy _
    · rw [N.apply_ofReal_smul hCinv0]
      nlinarith [mul_le_mul_of_nonneg_right hCinv (N.nonneg y₀)]
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [map_smul, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]

/-- **Case (a)** (blueprint §11.4, leaf): a fixed region and residual; then `y i` stays within
`6 r + 12 √γ` of `y₀`. -/
theorem Standing.not_newCase_bdd (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') {n k : ℕ}
    (hn : ∀ i, (ℓ i).n = n) (hk : ∀ i, (ℓ i).k = k) : False := by
  have hC := hS.choice
  obtain ⟨hv, hv', ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  -- `Y_{ℓ i}` stays close to `x_n + u_{n,k}`, and so does its weak limit
  have hR : ∀ i, N (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) ≤
      (1 + δ) * (r + 3 * Real.sqrt γ) + δ := fun i => by
    have := Exclusion.norm_Y_sub_le F hC (hv i)
    rwa [hn i, hk i] at this
  have hR₀ : N (y₀ - ((P.base n).x + F.u n k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ :=
    N.le_of_weakTendsto (hyy.sub (WeakTendsto.const _)) (Eventually.of_forall hR)
  refine hL.false_of_forall_le (Exclusion.bdd_lt hC) fun i => ?_
  have hY : N (F.Y δ γ (ℓ i)) ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by
    have h1 : y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) -
        (y₀ - ((P.base n).x + F.u n k)) = F.Y δ γ (ℓ i) := by abel
    have h2 := map_add_le_add N y₀ (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k))
    have h3 := map_sub_le_add N (y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)))
      (y₀ - ((P.base n).x + F.u n k))
    rw [h1] at h3
    linarith [hR i]
  have hg := F.dual_G_le hC (hv' i)
  have h0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := (N.nonneg _).trans hY
  refine (Exclusion.norm_apply_apply_le N _ _ _).trans ?_
  exact mul_le_mul hg (mul_le_mul hB.opNorm_old hY (N.nonneg _) (by positivity))
    (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith [hC.one_le_C])

/-- **Case (b), primal side later** (blueprint §11.5, leaf). -/
theorem Standing.not_newCase_lt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hlt : ∀ i, (ℓ' i).n < (ℓ i).n) (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := ((F.tendsto_K_terms hB.compact hv htend).1.const_mul (1 + 11 / 10 * δ)).const_mul
    (1 + δ)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.lt_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_lt F hC hc hB.opNorm_old (hv i) (hv' i) (hlt i))

/-- **Case (b), dual side later** (blueprint §11.5, leaf). -/
theorem Standing.not_newCase_gt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hgt : ∀ i, (ℓ i).n < (ℓ' i).n) (htend : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := (((F.tendsto_K_terms hB.compact hv' htend).2.2.1.const_mul
    (1 + 11 / 10 * δ)).const_mul (2 / ρ)).const_mul (1 + δ)
  rw [mul_zero, mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.gt_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_gt F hC hc hB.opNorm_old (hv i) (hv' i) (hgt i))

/-- **Case (c), distinct residuals** (blueprint §11.7, leaf): `|1 - t| ≤ γ`. -/
theorem Standing.not_newCase_ne (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k ≠ (ℓ' i).k)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((Exclusion.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.ne_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_ne F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) hB.compact hc hB.opNorm_old hS.τ_le_two)

/-- **Case (c), equal residuals, `t ∈ {γ, 2γ}`** (blueprint §11.7, leaf): the gain at the
representative with the larger scale factor. -/
theorem Standing.not_newCase_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k = (ℓ' i).k) (hne : ∀ i, ℓ i ≠ ℓ' i)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((Exclusion.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.pos_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_pos F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) (hne i) hB.compact hc hB.opNorm_old hB.opNorm_new)

/-- **Case (c), equal lifts, `t = 0`** (blueprint §11.7, leaf): the limit parameter `p ∈ 𝒫_ρ`
of the representatives, the drop (renorm:drop) along the escaping representatives (P3), and
the gain at `p`. -/
theorem Standing.not_newCase_zero [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  have hδ := hC.δ_pos
  have hρ := hC.ρ_pos
  obtain ⟨hv, -, ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  have hb : ∀ i, N (P.rep (ℓ i).n (ℓ i).m).x ≤ 1 ∧ N.dual (P.rep (ℓ i).n (ℓ i).m).f ≤ 1 ∧
      ‖(P.rep (ℓ i).n (ℓ i).m).a‖ ≤ 1 := fun i => (P.rep_isParam _ _).bounds
  -- a limit parameter `q` of the representatives, and a limit `Ā` of their scale factors
  obtain ⟨φ, q, hφ, hpq⟩ := Param.exists_conv_subseq hS.reflexive
    (p := fun i => P.rep (ℓ i).n (ℓ i).m) (C := 1) (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i => (hb i).2.2)
  obtain ⟨Ā, hĀmem, ψ, hψ, hĀ⟩ := (isCompact_Icc (a := 1 + 9 / 10 * δ) (b := 1 + δ)).tendsto_subseq
    (x := fun i => Param.A N δ (P.rep (ℓ (φ i)).n (ℓ (φ i)).m))
    (fun i => Exclusion.A_rep_mem hδ.le _ _)
  have hχ : StrictMono fun i => φ (ψ i) := hφ.comp hψ
  have hpqχ : Param.Conv (fun i => P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m) q :=
    Exclusion.conv_comp hpq hψ
  have hĀχ : Tendsto (fun i => Param.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) atTop
      (𝓝 Ā) := hĀ
  have htendχ : Tendsto (fun i => (ℓ (φ (ψ i))).n) atTop atTop := htend.comp hχ.tendsto_atTop
  have hvχ : ∀ i, F.Valid (ℓ (φ (ψ i))) := fun i => hv _
  have hqP : q.IsParam N := Param.IsParam.of_conv hS.reflexive (fun i => P.rep_isParam _ _) hpqχ
  have hqb := hqP.bounds
  have hĀ1 : 1 ≤ Ā := by linarith [hĀmem.1]
  -- the weak limit of the lifted vectors is `Ā x_q`, so `N x_q ≤ 1 - 3 θ`
  have hYw : WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ (φ (ψ i)))) (((Ā : ℝ) : 𝕜) • q.x) := by
    have h1 := Exclusion.weakTendsto_u F hvχ htendχ
    have h2 := (Exclusion.weakTendsto_e F hvχ htendχ).smul_zero_of_bounded
      (c := fun i => (((ℓ (φ (ψ i))).sgn γ : ℝ) : 𝕜)) (A := Real.sqrt γ)
      (fun i => (Exclusion.norm_sgn γ _).le)
    have h3 := ((hpqχ.1.add h1).add h2).smul (hĀχ.ofReal' (K := 𝕜))
    simpa only [add_zero, Families.Y] using h3
  have hy₀q : y₀ = ((Ā : ℝ) : 𝕜) • q.x := (hyy.comp_strictMono hχ).unique hYw
  have hqx : N q.x ≤ 1 - θ := by
    have h1 : N y₀ = Ā * N q.x := by rw [hy₀q, N.apply_ofReal_smul (by linarith)]
    have h2 : N q.x ≤ Ā * N q.x := le_mul_of_one_le_left (N.nonneg _) hĀ1
    linarith [hC.θ_pos]
  -- the limit of the evaluations: `e^{-2ξ} ≤ Ā² (‖W(q)(T)‖ + 14 η / ρ)`
  have hbound : ∀ j, ‖F.G δ γ (ℓ j) ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ (ℓ j)))‖ ≤
      Param.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          ‖(P.rep (ℓ j).n (ℓ j).m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Param.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          (14 * η / ρ + 10 / ρ * Exclusion.Kterms F K (ℓ j) (ℓ j)) := fun j =>
    Exclusion.norm_G_T_Y_le_of_eq F hC hS.z_id hS.z_compact (hv j) hB.compact hc
      (hB.opNorm_old.trans hS.τ_le_two)
  have hWχ := Param.tendsto_W_of_conv hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => (hb _).2.1) hpqχ (c • ContinuousLinearMap.id 𝕜 X + K)
  have hKχ := Exclusion.tendsto_Kterms F hB.compact hvχ hvχ htendχ htendχ
  have hlim := ((hĀχ.pow 2).mul hWχ.norm).add
    ((hĀχ.pow 2).mul ((hKχ.const_mul (10 / ρ)).const_add (14 * η / ρ)))
  have he : Real.exp (-(2 * ξ)) ≤
      Ā ^ 2 * (‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ) := by
    have h1 : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Ā ^ 2 * (14 * η / ρ + 10 / ρ * 0) :=
      le_of_forall_sub_le fun ε hε => ge_of_tendsto hlim
        ((hχ.tendsto_atTop.eventually (hL ε hε)).mono fun i hi => hi.trans (hbound _))
    rw [mul_zero, add_zero, ← mul_add] at h1
    exact h1
  -- `q ∈ 𝒫_ρ` by the local test (2)
  have hW0 : 0 ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ := by
    have := hC.η_pos
    positivity
  have hĀ2 : Ā ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀmem.2 2
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    Exclusion.zero_le hC (he.trans (mul_le_mul_of_nonneg_right hĀ2 hW0))
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx hWs
  -- the drop along the escaping representatives: `Ā ≤ A(q) - δ κ`
  obtain ⟨n₀, hn₀⟩ := P.escape q
  obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.1 (htendχ.eventually_ge_atTop n₀)
  have hD : ∀ i, r / 4 ≤
      Param.D N (P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q :=
    fun i => hn₀ _ _ (hv _).1 (hi₁ _ (Nat.le_add_left _ _))
  have hdrop := hS.drop (fun i => P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q
    (fun i => (hb _).1) (fun i => (hb _).2.1) (Exclusion.conv_shift hpqχ i₁) hD
  have hĀ' : Tendsto (fun i => Param.A N δ (P.rep (ℓ (φ (ψ (i + i₁)))).n
      (ℓ (φ (ψ (i + i₁)))).m)) atTop (𝓝 Ā) :=
    (tendsto_add_atTop_iff_nat
      (f := fun i => Param.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) i₁).2 hĀχ
  have hĀq : Ā ≤ Param.A N δ q - δ * κ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hĀ' ((hdrop (ε / δ) (div_pos hε hδ)).mono fun i hi => ?_)
    have h1 := mul_le_mul_of_nonneg_left hi hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h1
    simp only [Param.A]
    linarith
  -- the gain at `q`
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hAq := Param.A_mem hδ.le hqb.1 hqb.2.1
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW : ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      (Param.A N δ q ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    hgain.trans (add_le_add (mul_le_mul_of_nonneg_left hB.opNorm_new (inv_nonneg.2 (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0))
  exact Exclusion.zero_false hC hAq.1 hAq.2 hĀ1 hĀq (norm_nonneg _) hW he

/-- **The case split** (blueprint §11.3, leaf): pass to a subsequence in one of the cases
(a), (b), (c). -/
theorem Standing.not_newCase [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') : False := by
  by_cases htend : Tendsto (fun i => (ℓ i).n) atTop atTop
  · -- escaping regions: cases (b) and (c)
    by_cases h1 : ∃ᶠ i in atTop, (ℓ' i).n < (ℓ i).n
    · obtain ⟨φ, hφ, hφ1, h'⟩ := h.extract h1
      exact hS.not_newCase_lt hB h' hφ1 (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h1
    by_cases h2 : ∃ᶠ i in atTop, (ℓ i).n < (ℓ' i).n
    · obtain ⟨φ, hφ, hφ2, h'⟩ := h.extract h2
      exact hS.not_newCase_gt hB h' hφ2
        (tendsto_atTop_mono (fun i => (hφ2 i).le) (htend.comp hφ.tendsto_atTop))
    rw [Filter.not_frequently] at h2
    have hn : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n :=
      (h1.and h2).mono fun i hi => le_antisymm (not_lt.1 hi.1) (not_lt.1 hi.2)
    by_cases h3 : ∃ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k ≠ (ℓ' i).k
    · obtain ⟨φ, hφ, hφ3, h'⟩ := h.extract h3
      exact hS.not_newCase_ne hB h' (fun i => (hφ3 i).1) (fun i => (hφ3 i).2)
        (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h3
    have hk : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k :=
      (hn.and h3).mono fun i hi => ⟨hi.1, not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩⟩
    by_cases h4 : ∃ᶠ i in atTop, ((ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k) ∧ ℓ i ≠ ℓ' i
    · obtain ⟨φ, hφ, hφ4, h'⟩ := h.extract h4
      exact hS.not_newCase_pos hB h' (fun i => (hφ4 i).1.1) (fun i => (hφ4 i).1.2)
        (fun i => (hφ4 i).2) (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h4
    have heq : ∀ᶠ i in atTop, ℓ i = ℓ' i :=
      (hk.and h4).mono fun i hi => not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 heq
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h' := h.comp hshift
    have he : ℓ' ∘ (fun i => i + i₀) = ℓ ∘ (fun i => i + i₀) :=
      funext fun i => (hi₀ _ (Nat.le_add_left _ _)).symm
    rw [he] at h'
    exact hS.not_newCase_zero hB h' (htend.comp hshift.tendsto_atTop)
  · -- the regions do not escape: a fixed region and residual along a subsequence, case (a)
    obtain ⟨B, hB'⟩ : ∃ B, ∃ᶠ i in atTop, (ℓ i).n < B := by
      by_contra hcon
      refine htend (Filter.tendsto_atTop.2 fun B => ?_)
      have h1 : ¬ ∃ᶠ i in atTop, (ℓ i).n < B := fun h => hcon ⟨B, h⟩
      rw [Filter.not_frequently] at h1
      exact h1.mono fun i hi => not_lt.1 hi
    have h1 : ∃ᶠ i in atTop, ∃ n ∈ Finset.range B, (ℓ i).n = n :=
      hB'.mono fun i hi => ⟨_, Finset.mem_range.2 hi, rfl⟩
    obtain ⟨n, -, hn⟩ := (Filter.frequently_exists_finset (Finset.range B)).1 h1
    obtain ⟨φ, hφ, hφn, h'⟩ := h.extract hn
    have h2 : ∃ᶠ i in atTop, ∃ k ∈ F.R n, (ℓ (φ i)).k = k :=
      Filter.Frequently.of_forall fun i => ⟨_, by
        rw [← hφn i]
        exact F.Ra_subset _ _ (h'.valid i).2.1, rfl⟩
    obtain ⟨k, -, hk⟩ := (Filter.frequently_exists_finset (F.R n)).1 h2
    obtain ⟨ψ, -, hψk, h''⟩ := h'.extract hk
    exact hS.not_newCase_bdd hB h'' (fun i => hφn (ψ i)) hψk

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
