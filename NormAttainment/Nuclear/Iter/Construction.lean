module

public import NormAttainment.Nuclear.Iter.Stages

/-!
# The limit pair of the iteration

Blueprint `blueprint/Nuclear.md`, §5.1 and §5.3. Given `h : RoundProperty G M L η`, the stages
`stage h m` (`Stage.lean`) form two sequences of isometric embeddings `ιE h`, `ιF h`. Their completed
direct limits (`DirectLimit.lean`) are `X h` and `Y h`, with embeddings `embX h m`, `embY h m`, and
the stage pairings, which are compatible with the embeddings, extend to `pair h` of norm `≤ 1`.
The stage `E m` of `IsConstruction` is the range of `embX h m` (similarly `F m`), and
`J m = embX h (m + 1) ∘ (round h m).J`.

Transport of the properties (`isConstruction`):

* `bound`: `‖pair h‖ ≤ 1`.
* `norms`, `norms_flip`: round `j` norms each `z` of stage `j` up to `1 - 2⁻ʲ` by a vector of
  norm `≤ 1` of stage `j + 1`; `DirectLimit.norms_of_stages` (late stages and density).
* `mono`, `finiteDimensional`, `dense`: the embeddings are compatible, the stages are
  finite-dimensional, and the union of the stages is dense.
* `hasG`: the stage `E m` is linearly isometric to `(stage h m).E`, which has `g ≤ G`.
* `request`: pull the arrays `U, V` back to stage `m` (`exists_comp_eq_of_mem_range`; the
  operator norms do not change), apply the request of round `m`, and push the centre and the
  coefficient function forward. A bilinear form `β` on `X × Y` restricts to stage `m + 1` with no
  larger norm, which gives the certificate since `M ≥ 0` (`nonneg_M`).
* `slack`: the composite `stage m → stage m'` of the round embeddings is an `η`-extension
  (`DirectLimit.isEtaExt_trans`), hence `Slack` by `slack_of_isEtaExt` (Hahn–Banach).
* `J_mem`, `J_bound`, `J_sum`, `J_unit`: from the round, through the isometry `embX h (m + 1)`
  (for `J_sum` write `x = embX h m z = embX h (m + 1) (ιE h m z)`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Iter

variable {G M L η : ℝ} (h : RoundProperty G M L η)

/-- The first limit space. -/
abbrev X : Type := DirectLimit.Lim (ιE h)

/-- The second limit space. -/
abbrev Y : Type := DirectLimit.Lim (ιF h)

/-- The embedding of the first space of stage `k`. -/
def embX (k : ℕ) : (stage h k).E →ₗᵢ[ℝ] X h := DirectLimit.emb (ιE h) k

/-- The embedding of the second space of stage `k`. -/
def embY (k : ℕ) : (stage h k).F →ₗᵢ[ℝ] Y h := DirectLimit.emb (ιF h) k

theorem embX_succ (k : ℕ) (x : (stage h k).E) : embX h (k + 1) (ιE h k x) = embX h k x :=
  DirectLimit.emb_succ (ιE h) k x

theorem embY_succ (k : ℕ) (y : (stage h k).F) : embY h (k + 1) (ιF h k y) = embY h k y :=
  DirectLimit.emb_succ (ιF h) k y

/-- The pairing of the limit spaces. -/
def pair : X h →L[ℝ] Y h →L[ℝ] ℝ :=
  DirectLimit.limPair (ι := ιE h) (ι' := ιF h) (β := fun k => (stage h k).b)
    (fun k => (stage h k).norm_b_le) (b_ιE_ιF h)

theorem pair_emb (k : ℕ) (x : (stage h k).E) (y : (stage h k).F) :
    pair h (embX h k x) (embY h k y) = (stage h k).b x y :=
  DirectLimit.limPair_emb (ι := ιE h) (ι' := ιF h) (β := fun k => (stage h k).b)
    (fun k => (stage h k).norm_b_le) (b_ιE_ιF h) k x y

theorem norm_pair_le : ‖pair h‖ ≤ 1 :=
  DirectLimit.norm_limPair_le (ι := ιE h) (ι' := ιF h) (β := fun k => (stage h k).b)
    (fun k => (stage h k).norm_b_le) (b_ιE_ιF h)

theorem abs_pair_le (x : X h) (y : Y h) : |pair h x y| ≤ ‖x‖ * ‖y‖ :=
  DirectLimit.abs_limPair_le (ι := ιE h) (ι' := ιF h) (β := fun k => (stage h k).b)
    (fun k => (stage h k).norm_b_le) (b_ιE_ιF h) x y

/-- The stage `E m` as a subspace of `X`. -/
def Esub (m : ℕ) : Submodule ℝ (X h) := LinearMap.range (embX h m).toLinearMap

/-- The stage `F m` as a subspace of `Y`. -/
def Fsub (m : ℕ) : Submodule ℝ (Y h) := LinearMap.range (embY h m).toLinearMap

/-- The free map of round `m`, into `X`. -/
def Jmap (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] X h :=
  (embX h (m + 1)).toContinuousLinearMap.comp (Jr h m)

theorem Jmap_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    Jmap h m v = embX h (m + 1) (Jr h m v) := rfl

theorem norms : Norms (pair h) := by
  refine DirectLimit.norms_of_stages (ιE h) (pair h) (norm_pair_le h) fun j z => ?_
  obtain ⟨y, hy, hzy⟩ := round_norming h j z
  refine ⟨embY h (j + 1) y, by rwa [LinearIsometry.norm_map], ?_⟩
  change (1 - (2 : ℝ)⁻¹ ^ j) * ‖z‖ ≤ pair h (embX h j z) (embY h (j + 1) y)
  rw [← embX_succ, pair_emb]
  exact hzy

theorem norms_flip : Norms (pair h).flip := by
  refine DirectLimit.norms_of_stages (ιF h) (pair h).flip
    (by rw [ContinuousLinearMap.opNorm_flip]; exact norm_pair_le h) fun j z => ?_
  obtain ⟨x, hx, hzx⟩ := round_norming_flip h j z
  refine ⟨embX h (j + 1) x, by rwa [LinearIsometry.norm_map], ?_⟩
  change (1 - (2 : ℝ)⁻¹ ^ j) * ‖z‖ ≤ pair h (embX h (j + 1) x) (embY h j z)
  rw [← embY_succ, pair_emb]
  exact hzx

theorem mono : Monotone (Esub h) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨ιE h k x, embX_succ h k x⟩

theorem mono_flip : Monotone (Fsub h) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨ιF h k y, embY_succ h k y⟩

theorem dense : Dense (⋃ m, (Esub h m : Set (X h))) := by
  have : (⋃ m, (Esub h m : Set (X h))) = ⋃ m, Set.range (DirectLimit.emb (ιE h) m) := by
    simp only [Esub, embX, LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
  rw [this]
  exact DirectLimit.dense_iUnion_range_emb _

theorem dense_flip : Dense (⋃ m, (Fsub h m : Set (Y h))) := by
  have : (⋃ m, (Fsub h m : Set (Y h))) = ⋃ m, Set.range (DirectLimit.emb (ιF h) m) := by
    simp only [Fsub, embY, LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
  rw [this]
  exact DirectLimit.dense_iUnion_range_emb _

/-- A bilinear form on `X × Y` restricted to stage `k`. -/
def restrict (k : ℕ) (β : X h →L[ℝ] Y h →L[ℝ] ℝ) :
    (stage h k).E →L[ℝ] (stage h k).F →L[ℝ] ℝ :=
  ((β.comp (embX h k).toContinuousLinearMap).flip.comp (embY h k).toContinuousLinearMap).flip

theorem restrict_apply (k : ℕ) (β : X h →L[ℝ] Y h →L[ℝ] ℝ) (x : (stage h k).E)
    (y : (stage h k).F) : restrict h k β x y = β (embX h k x) (embY h k y) := rfl

theorem norm_restrict_le (k : ℕ) (β : X h →L[ℝ] Y h →L[ℝ] ℝ) : ‖restrict h k β‖ ≤ ‖β‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg β) fun x y => ?_
  rw [restrict_apply]
  calc ‖β (embX h k x) (embY h k y)‖ ≤ ‖β‖ * ‖embX h k x‖ * ‖embY h k y‖ := β.le_opNorm₂ _ _
    _ = ‖β‖ * ‖x‖ * ‖y‖ := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

theorem request_limit : ∀ m n, n ≤ m → ∀ (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X h)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y h), ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
    (∀ i, U (uvec i) ∈ Esub h m) → (∀ i, V (uvec i) ∈ Fsub h m) →
    (∀ i j, pair h (U (uvec i)) (V (uvec j)) = 0) →
    ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] X h) (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] Y h),
      ‖U₀‖ ≤ 1 ∧ ‖V₀‖ ≤ 1 ∧ (∀ i, U₀ (uvec i) ∈ Esub h m) ∧ (∀ i, V₀ (uvec i) ∈ Fsub h m) ∧
      (∀ i j, pair h (U₀ (uvec i)) (V₀ (uvec j)) = 0) ∧
      ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧
      (∀ β : X h →L[ℝ] Y h →L[ℝ] ℝ, |∑ i, β (U₀ (uvec i)) (V₀ (uvec i))| ≤ M * ‖β‖) ∧
      ∃ p : (Fin n → Bool) → X h, (∀ ε, ‖p ε‖ ≤ L) ∧
        ∀ i, U₀ (uvec i) = avg (fun ε => rad i ε • p ε) := by
  intro m n hn U V hU hV hUm hVm hUV
  obtain ⟨U', rfl⟩ := exists_comp_eq_of_mem_range (embX h m) U hUm
  obtain ⟨V', rfl⟩ := exists_comp_eq_of_mem_range (embY h m) V hVm
  rw [LinearIsometry.norm_toContinuousLinearMap_comp] at hU hV
  have hUV' : ∀ i j, (stage h m).b (U' (uvec i)) (V' (uvec j)) = 0 := by
    intro i j
    rw [← pair_emb]
    exact hUV i j
  obtain ⟨U₀, V₀, hU₀, hV₀, hUV₀, hUU, hVV, hβ, p, hp, hpU⟩ :=
    round_request h m n hn U' V' hU hV hUV'
  refine ⟨(embX h m).toContinuousLinearMap.comp U₀, (embY h m).toContinuousLinearMap.comp V₀,
    by rwa [LinearIsometry.norm_toContinuousLinearMap_comp],
    by rwa [LinearIsometry.norm_toContinuousLinearMap_comp],
    fun i => ⟨U₀ (uvec i), rfl⟩, fun i => ⟨V₀ (uvec i), rfl⟩, fun i j => ?_, ?_, ?_,
    fun β => ?_, ?_⟩
  · change pair h (embX h m (U₀ (uvec i))) (embY h m (V₀ (uvec j))) = 0
    rw [pair_emb]
    exact hUV₀ i j
  · rw [← ContinuousLinearMap.comp_sub, LinearIsometry.norm_toContinuousLinearMap_comp]
    exact hUU
  · rw [← ContinuousLinearMap.comp_sub, LinearIsometry.norm_toContinuousLinearMap_comp]
    exact hVV
  · have h1 := hβ (restrict h (m + 1) β)
    have hsum : ∑ i, restrict h (m + 1) β (ιE h m (U₀ (uvec i)))
        (ιF h m (V₀ (uvec i))) =
        ∑ i, β (embX h m (U₀ (uvec i))) (embY h m (V₀ (uvec i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [restrict_apply]
      exact congrArg₂ (fun a b => β a b) (embX_succ h m _) (embY_succ h m _)
    rw [hsum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_restrict_le h (m + 1) β) (nonneg_M h))
  · refine ⟨fun ε => embX h (m + 1) (p ε), fun ε => by rw [LinearIsometry.norm_map]; exact hp ε,
      fun i => ?_⟩
    change embX h m (U₀ (uvec i)) = _
    rw [← embX_succ, hpU i]
    simp [avg, map_sum, map_smul]

theorem slack (hη1 : η ≤ 1) : ∀ m m', m ≤ m' → Slack (Esub h m) (Esub h m') η := fun m m' hmm' =>
  slack_of_isEtaExt (embX h m) (embX h m') (DirectLimit.trans (ιE h) hmm')
    (DirectLimit.emb_trans (ιE h) hmm') hη1
    (DirectLimit.isEtaExt_trans (ιE h) hη1 (isEtaExt_ιE h) hmm')

theorem J_sum (m : ℕ) : ∀ x ∈ Esub h m, ∀ v, ‖x + Jmap h m v‖ = ‖x‖ + ‖Jmap h m v‖ := by
  rintro _ ⟨z, rfl⟩ v
  change ‖embX h m z + Jmap h m v‖ = ‖embX h m z‖ + ‖Jmap h m v‖
  rw [Jmap_apply, ← embX_succ, ← map_add]
  simp only [LinearIsometry.norm_map]
  exact Jr_sum h m z v

/-- **The limit pair** satisfies `IsConstruction`. -/
theorem isConstruction (hη1 : η ≤ 1) :
    IsConstruction (pair h) (Esub h) (Fsub h) (Jmap h) G M L η where
  bound := abs_pair_le h
  norms := norms h
  norms_flip := norms_flip h
  mono := mono h
  mono_flip := mono_flip h
  finiteDimensional m := LinearMap.finiteDimensional_range _
  finiteDimensional_flip m := LinearMap.finiteDimensional_range _
  dense := dense h
  dense_flip := dense_flip h
  hasG m := HasG.of_linearIsometryEquiv (embX h m).equivRange (stage h m).hasG
  request := request_limit h
  slack := slack h hη1
  J_mem m v := ⟨Jr h m v, rfl⟩
  J_bound m v := by
    rw [Jmap_apply, LinearIsometry.norm_map]
    exact Jr_bound h m v
  J_sum := J_sum h
  J_unit m hm := by
    rw [Jmap_apply, LinearIsometry.norm_map]
    exact Jr_unit h m hm

instance : CompleteSpace (X h) := inferInstance

instance : TopologicalSpace.SeparableSpace (X h) := inferInstance

end NormAttainment.Nuclear.Iter
