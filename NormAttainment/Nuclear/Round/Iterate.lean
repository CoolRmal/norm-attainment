module

public import NormAttainment.Nuclear.Round.Sums

/-!
# Simultaneous extensions in succession

Blueprint `blueprint/Nuclear.md`, §5.2 ("perform the four simultaneous extensions in
succession"). A *job* is a dimension `n` with two maps `U : ℓ₂ⁿ → E₁`, `V : ℓ₂ⁿ → F₁` into a base
stage `(E₁, F₁, b₁)`; `JobHyp` collects the hypotheses of Proposition `sim` and `JobDone` its
conclusion read in a later stage through isometric embeddings `κ, κ'`.

`exists_stage_of_jobs`: given `SimProperty G α η` and a finite list of jobs satisfying the
hypotheses, every stage over the base (isometric embeddings compatible with the pairings,
`‖b‖ ≤ 1`, `g ≤ G` on both sides) has an extension, which is an `η`-extension on the first side,
in which every job is done. Induction on the list: apply `sim` to the image of the first job in
the current stage (the images of contractions bounded below by `1/4` under isometries are again
such, and annihilation is read through the compatibility of the pairings), then the induction
hypothesis to the remaining jobs in the new stage. The conclusion for the first job persists
under the later embeddings (`JobDone.comp`: push `p` forward, and compose the bilinear forms
with the isometries, which does not increase their norms), and `η`-extensions compose.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Round

section Jobs

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']

variable (E F) in
/-- A request for Proposition `sim`: a dimension `n` and two maps `ℓ₂ⁿ → E, F`. -/
abbrev Job : Type _ :=
  Σ n : ℕ, (EuclideanSpace ℝ (Fin n) →L[ℝ] E) × (EuclideanSpace ℝ (Fin n) →L[ℝ] F)

/-- The hypotheses of Proposition `sim` for a job: contractions bounded below by `1/4` whose
ranges are annihilated by the pairing. -/
def JobHyp (b : E →L[ℝ] F →L[ℝ] ℝ) (j : Job E F) : Prop :=
  ‖j.2.1‖ ≤ 1 ∧ ‖j.2.2‖ ≤ 1 ∧ (∀ h, ‖h‖ / 4 ≤ ‖j.2.1 h‖) ∧ (∀ h, ‖h‖ / 4 ≤ ‖j.2.2 h‖) ∧
    ∀ i k, b (j.2.1 (uvec i)) (j.2.2 (uvec k)) = 0

/-- The conclusion of Proposition `sim` for a job, read in a later stage through `κ, κ'`: a
function `p` on the cube with values in the unit ball and first coefficients `α Ueᵢ`, and the
bilinear bound `|∑ β(Ueᵢ, Veᵢ)| ≤ α⁻² ‖β‖`. -/
def JobDone (α : ℝ) (κ : E →ₗᵢ[ℝ] E') (κ' : F →ₗᵢ[ℝ] F') (j : Job E F) : Prop :=
  (∃ p : (Fin j.1 → Bool) → E', (∀ ε, ‖p ε‖ ≤ 1) ∧
    ∀ i, avg (fun ε => rad i ε • p ε) = α • κ (j.2.1 (uvec i))) ∧
  ∀ β : E' →L[ℝ] F' →L[ℝ] ℝ,
    |∑ i, β (κ (j.2.1 (uvec i))) (κ' (j.2.2 (uvec i)))| ≤ α⁻¹ ^ 2 * ‖β‖

/-- Composing a bilinear form with two linear isometries does not increase its norm. -/
theorem norm_bilinearComp_le (β : E' →L[ℝ] F' →L[ℝ] ℝ) (ρ : E →ₗᵢ[ℝ] E') (ρ' : F →ₗᵢ[ℝ] F') :
    ‖β.bilinearComp ρ.toContinuousLinearMap ρ'.toContinuousLinearMap‖ ≤ ‖β‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg β) fun x y => by
    simpa using β.le_opNorm₂ (ρ x) (ρ' y)

/-- Composing a contraction with a linear isometry gives a contraction. -/
theorem norm_comp_le_one {n : ℕ} (κ : E →ₗᵢ[ℝ] E') {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hU : ‖U‖ ≤ 1) : ‖κ.toContinuousLinearMap.comp U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    simpa using U.le_of_opNorm_le hU h

/-- The conclusion for a job persists in later stages. -/
theorem JobDone.comp {α : ℝ} {κ : E →ₗᵢ[ℝ] E'} {κ' : F →ₗᵢ[ℝ] F'} {j : Job E F}
    (h : JobDone α κ κ' j) (ρ : E' →ₗᵢ[ℝ] E'') (ρ' : F' →ₗᵢ[ℝ] F'') :
    JobDone α (ρ.comp κ) (ρ'.comp κ') j := by
  obtain ⟨⟨p, hp, hpU⟩, hβ⟩ := h
  refine ⟨⟨fun ε => ρ (p ε), fun ε => by simpa using hp ε, fun i => ?_⟩, fun β => ?_⟩
  · have := avg_map ρ.toLinearMap (fun ε => rad i ε • p ε)
    simp only [LinearIsometry.coe_toLinearMap, map_smul] at this
    rw [this, hpU i, map_smul]
    rfl
  · have := hβ (β.bilinearComp ρ.toContinuousLinearMap ρ'.toContinuousLinearMap)
    refine this.trans ?_
    gcongr
    exact norm_bilinearComp_le β ρ ρ'

end Jobs

/-- **Simultaneous extensions in succession.** Proposition `sim` applied in turn to a finite list
of jobs in a base stage `(E₁, F₁, b₁)`, starting from any stage `(E, F, b)` over the base. -/
theorem exists_stage_of_jobs {G α η : ℝ} (hsim : SimProperty G α η) (hη1 : η ≤ 1)
    {E₁ F₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] (b₁ : E₁ →L[ℝ] F₁ →L[ℝ] ℝ) (l : List (Job E₁ F₁))
    (hl : ∀ j ∈ l, JobHyp b₁ j) :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (κ : E₁ →ₗᵢ[ℝ] E) (κ' : F₁ →ₗᵢ[ℝ] F) (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 →
      (∀ x y, b (κ x) (κ' y) = b₁ x y) → HasG E G → HasG F G →
      ∃ (E' F' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
        (_ : FiniteDimensional ℝ E') (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F')
        (_ : FiniteDimensional ℝ F') (ρ : E →ₗᵢ[ℝ] E') (ρ' : F →ₗᵢ[ℝ] F')
        (b' : E' →L[ℝ] F' →L[ℝ] ℝ),
        ‖b'‖ ≤ 1 ∧ (∀ x y, b' (ρ x) (ρ' y) = b x y) ∧ HasG E' G ∧ HasG F' G ∧
        IsEtaExt ρ η ∧ ∀ j ∈ l, JobDone α (ρ.comp κ) (ρ'.comp κ') j := by
  induction l with
  | nil =>
    intro E F _ _ _ _ _ _ κ κ' b hb _ hE hF
    exact ⟨E, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, LinearIsometry.id, LinearIsometry.id, b, hb, fun x y => rfl, hE, hF,
      isEtaExt_id η, fun j hj => absurd hj List.not_mem_nil⟩
  | cons a l ih =>
    intro E F _ _ _ _ _ _ κ κ' b hb hbκ hE hF
    obtain ⟨hU, hV, hUl, hVl, hUV⟩ := hl a List.mem_cons_self
    obtain ⟨E₂, F₂, i1, i2, i3, i4, i5, i6, σ, σ', b₂, hb₂, hbσ, hE₂, hF₂, hησ, -, hp, -, hβ⟩ :=
      hsim E F b hb hE hF a.1 (κ.toContinuousLinearMap.comp a.2.1)
        (κ'.toContinuousLinearMap.comp a.2.2) (norm_comp_le_one κ hU) (norm_comp_le_one κ' hV)
        (fun h => by simpa using hUl h) (fun h => by simpa using hVl h)
        (fun i k => by simpa [hbκ] using hUV i k)
    obtain ⟨E', F', j1, j2, j3, j4, j5, j6, ρ, ρ', b', hb', hbρ, hE', hF', hηρ, hdone⟩ :=
      ih (fun j hj => hl j (List.mem_cons_of_mem a hj)) E₂ F₂ (σ.comp κ) (σ'.comp κ') b₂ hb₂
        (fun x y => by simp [hbσ, hbκ]) hE₂ hF₂
    refine ⟨E', F', j1, j2, j3, j4, j5, j6, ρ.comp σ, ρ'.comp σ', b', hb',
      fun x y => by simp [hbρ, hbσ], hE', hF', isEtaExt_comp hη1 hησ hηρ, ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · have h0 : JobDone α (σ.comp κ) (σ'.comp κ') j := ⟨hp, hβ⟩
      exact h0.comp ρ ρ'
    · exact hdone j hj

end NormAttainment.Nuclear.Round
