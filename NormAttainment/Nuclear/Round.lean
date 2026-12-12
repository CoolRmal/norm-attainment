module

public import NormAttainment.Nuclear.Defs
public import NormAttainment.Nuclear.Round.Stage

/-!
# One round of the iteration

Blueprint `blueprint/Nuclear.md`, §5.2. In round `m`: add the free summand `L₁({±1}ᵐ)` on each
side (maps `J, K` to the coordinate signs) and finite `ℓ₁` summands pairing with a
`(1 - 2⁻ᵐ)`-norming set of the other side (other new pairings zero; `g` of an `ℓ₁` sum is the
maximum, `g(L₁) ≤ √3 ≤ G`); take a finite `2⁻ᵐ`-net of the compact set of annihilating pairs of
contractions into the old stages; for each centre apply Proposition `sim` to the four pairs
`U_± = (U ± J)/2`, `V_± = (V ± K)/2` in succession. Then `∑ Ueᵢ ⊗ Veᵢ = ∑_{±,±} ∑ U_±eᵢ ⊗ V_±eᵢ`
gives the certificate with `M = 4 α⁻²`, and `p = (p₊ + p₋)/α` the coefficient function with
`L = 2/α`. All extensions are `η`-extensions, and these compose.

## Proof, as formalized

Let `E, F` be finite-dimensional with `g ≤ G`, `‖b‖ ≤ 1`, and fix `m`.

1. *Norming families* (`exists_norming`). `f : Fin kE → B_{E*}` and `g : Fin kF → B_{F*}` with
   `max_j f_j(x) ≥ (1 - 2⁻ᵐ)‖x‖` and `max_j g_j(y) ≥ (1 - 2⁻ᵐ)‖y‖`.
2. *First stage* (`Round/Stage.lean`). `E₁ = E ⊕₁ ℓ₁({±1}ᵐ ⊕ Fin kF)` and
   `F₁ = F ⊕₁ ℓ₁({±1}ᵐ ⊕ Fin kE)` with the contractive pairing
   `b₁(x, y) = b(x, y) + ∑ⱼ x(j) g_j(y) + ∑ⱼ f_j(x) y(j)`. By `g(ℓ₁) ≤ √3 ≤ G` and the `ℓ₁` sum
   rule, `g(E₁), g(F₁) ≤ G` (`Round/Sums.lean`). The inclusion `E → E₁` is an `η`-extension.
   The free map `J : ℓ₂ᵐ → L₁({±1}ᵐ) ⊆ E₁`, `eᵢ ↦ εᵢ`, satisfies `‖h‖/√3 ≤ ‖J h‖ ≤ ‖h‖`
   (Khintchine, `Round/Khintchine.lean`), `‖J e₀‖ = 1` and `‖x + J h‖ = ‖x‖ + ‖J h‖` for
   `x ∈ E` (the `ℓ₁` sum).
3. *Nets.* For each `n ≤ m` a finite `2⁻ᵐ`-net `t n` of the compact set of annihilating pairs of
   contractions `ℓ₂ⁿ → E, F`, with centres in the set.
4. *Jobs.* For each centre `(U, V)` and signs `σ, τ` the pair `(U_σ, V_τ)`; these are
   contractions bounded below by `1/(2√3) ≥ 1/4`, and `b₁(U_σ eᵢ, V_τ eₖ) = b(Ueᵢ, Veₖ)/4 = 0`.
   Proposition `sim` is applied to all jobs in succession (`exists_stage_of_jobs`,
   `Round/Iterate.lean`), giving `ρ : E₁ → E'`, `ρ' : F₁ → F'` and `b'`; `ρ` is an
   `η`-extension, hence so is `ι = ρ ∘ (E → E₁)`.
5. *Norming.* `x ∈ E` is normed by the atom `j` of `F₁` with `f_j(x) ≥ (1 - 2⁻ᵐ)‖x‖`, since
   `b₁(x, δ_j) = f_j(x)`; symmetrically for `F`.
6. *Requests.* Given `(U, V)` with `n ≤ m`, take a centre `(U₀, V₀)` within `2⁻ᵐ`. Since
   `U₀ = U₊ + U₋` and `V₀ = V₊ + V₋`, for every bounded bilinear `β` on `E' × F'`,
   `∑ β(U₀eᵢ, V₀eᵢ) = ∑_{σ,τ} ∑ β(U_σeᵢ, V_τeᵢ)`, a sum of four terms each bounded by
   `α⁻² ‖β‖`: the certificate with `M = 4α⁻²`. With `p₊, p₋` the functions of the jobs
   `(U₊, V₊)` and `(U₋, V₊)` (values in the unit ball, first coefficients `α U_±eᵢ`),
   `p = α⁻¹ (p₊ + p₋)` has `‖p‖ ≤ 2α⁻¹ = L` and first coefficients `U₀eᵢ`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

namespace Round

/-- The bilinear expansion of `∑ β(a₁ + a₂, c₁ + c₂)` into four sums, each bounded by `C`. -/
theorem abs_sum_add_add_le {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (β : E' →L[ℝ] F' →L[ℝ] ℝ) {n : ℕ}
    (a₁ a₂ : Fin n → E') (c₁ c₂ : Fin n → F') {C : ℝ}
    (h11 : |∑ i, β (a₁ i) (c₁ i)| ≤ C) (h12 : |∑ i, β (a₁ i) (c₂ i)| ≤ C)
    (h21 : |∑ i, β (a₂ i) (c₁ i)| ≤ C) (h22 : |∑ i, β (a₂ i) (c₂ i)| ≤ C) :
    |∑ i, β (a₁ i + a₂ i) (c₁ i + c₂ i)| ≤ 4 * C := by
  have e : ∑ i, β (a₁ i + a₂ i) (c₁ i + c₂ i) = ∑ i, β (a₁ i) (c₁ i) + ∑ i, β (a₁ i) (c₂ i) +
      ∑ i, β (a₂ i) (c₁ i) + ∑ i, β (a₂ i) (c₂ i) := by
    simp only [map_add, add_apply, Finset.sum_add_distrib]
    ring
  rw [e]
  calc |∑ i, β (a₁ i) (c₁ i) + ∑ i, β (a₁ i) (c₂ i) + ∑ i, β (a₂ i) (c₁ i) +
        ∑ i, β (a₂ i) (c₂ i)|
      ≤ |∑ i, β (a₁ i) (c₁ i)| + |∑ i, β (a₁ i) (c₂ i)| + |∑ i, β (a₂ i) (c₁ i)| +
        |∑ i, β (a₂ i) (c₂ i)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_three _ _ _
    _ ≤ 4 * C := by linarith

end Round

open Round in
/-- **One round** from Proposition `sim`. -/
theorem roundProperty_of_simProperty {G α η : ℝ} (hG : Real.sqrt 3 ≤ G) (hα : 0 < α)
    (hα1 : α ≤ 1) (hη : 0 ≤ η) (hη1 : η < 1) (h : SimProperty G α η) :
    RoundProperty G (4 * α⁻¹ ^ 2) (2 * α⁻¹) η := by
  -- `α ≤ 1` is not needed for one round
  have _ : α ≤ 1 := hα1
  intro E F _ _ _ _ _ _ b hb hE hF m
  have hδ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  obtain ⟨kE, f, hf, hfn⟩ := exists_norming E hδ
  obtain ⟨kF, g, hg, hgn⟩ := exists_norming F hδ
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg 3).trans hG
  have hE₁ : HasG (Stage1 E m kF) G :=
    hasG_withLp_prod hG0 hE (hasG_mono (hasG_piLp_one _) hG)
  have hF₁ : HasG (Stage1 F m kE) G :=
    hasG_withLp_prod hG0 hF (hasG_mono (hasG_piLp_one _) hG)
  choose t ht using fun n => exists_net b n hδ
  have hl : ∀ j ∈ jobList m kE kF t, JobHyp (pairing1 m b f g) j := by
    intro j hj
    obtain ⟨n, hn, c, hc, σ, τ, rfl⟩ := exists_of_mem_jobList hj
    exact jobHyp_halfU hn ((ht n).1 c hc) σ τ
  obtain ⟨E', F', i1, i2, i3, i4, i5, i6, ρ, ρ', b', hb', hbρ, hE', hF', hηρ, hdone⟩ :=
    exists_stage_of_jobs h hη1.le (pairing1 m b f g) (jobList m kE kF t) hl
      (Stage1 E m kF) (Stage1 F m kE) LinearIsometry.id LinearIsometry.id (pairing1 m b f g)
      (norm_pairing1_le hb hf hg) (fun _ _ => rfl) hE₁ hF₁
  set ι := ρ.comp (inlL1 E (L1 ((Fin m → Bool) ⊕ Fin kF)))
  set ι' := ρ'.comp (inlL1 F (L1 ((Fin m → Bool) ⊕ Fin kE)))
  set J := ρ.toContinuousLinearMap.comp (stageFree E m kF)
  have hJ : ∀ h, ‖J h‖ = ‖freeMap m (Fin kF) h‖ := by
    intro h
    simp [J, stageFree_apply]
  refine ⟨E', F', i1, i2, i3, i4, i5, i6, ι, ι', b', J, hb', ?_, hE', hF',
    isEtaExt_comp hη1.le (isEtaExt_inlL1 hη) hηρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [ι, ι', hbρ, pairing1_apply]
  · intro x
    obtain ⟨j, hj⟩ := hfn x
    refine ⟨ρ' (inrL1 F (L1 ((Fin m → Bool) ⊕ Fin kE)) (PiLp.single 1 (Sum.inr j) 1)), ?_, ?_⟩
    · simp
    · simpa [ι, hbρ, pairing1_apply, Pi.single_apply] using hj
  · intro y
    obtain ⟨j, hj⟩ := hgn y
    refine ⟨ρ (inrL1 E (L1 ((Fin m → Bool) ⊕ Fin kF)) (PiLp.single 1 (Sum.inr j) 1)), ?_, ?_⟩
    · simp
    · simpa [ι', hbρ, pairing1_apply, Pi.single_apply] using hj
  · intro h
    rw [hJ]
    exact ⟨le_norm_freeMap h, norm_freeMap_le h⟩
  · intro x h
    rw [hJ]
    have e : ι x + J h = ρ (WithLp.toLp 1 (x, freeMap m (Fin kF) h)) := by
      simp only [ι, J, LinearIsometry.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_comp, LinearIsometry.coe_toContinuousLinearMap, ← map_add]
      congr 1
      exact withLp_prod_ext (by simp [stageFree_apply]) (by simp [stageFree_apply])
    rw [e, LinearIsometry.norm_map, WithLp.prod_norm_eq_of_L1]
    simp
  · intro hm
    rw [hJ]
    exact norm_freeMap_uvec hm
  · intro n hn U V hU hV hUV
    obtain ⟨c₀, hc₀t, hUc, hVc⟩ := (ht n).2 (U, V) ⟨hU, hV, hUV⟩
    obtain ⟨hU₀, hV₀, hUV₀⟩ := (ht n).1 c₀ hc₀t
    have hd : ∀ σ τ : Bool, JobDone α (ρ.comp LinearIsometry.id) (ρ'.comp LinearIsometry.id)
        (⟨n, (halfU E m kF σ c₀.1, halfU F m kE τ c₀.2)⟩ :
          Job (Stage1 E m kF) (Stage1 F m kE)) :=
      fun σ τ => hdone _ (mem_jobList hn hc₀t σ τ)
    have hιU : ∀ i, ι (c₀.1 (uvec i)) =
        ρ (halfU E m kF true c₀.1 (uvec i)) + ρ (halfU E m kF false c₀.1 (uvec i)) := by
      intro i
      rw [← map_add, halfU_add]
      rfl
    have hιV : ∀ i, ι' (c₀.2 (uvec i)) =
        ρ' (halfU F m kE true c₀.2 (uvec i)) + ρ' (halfU F m kE false c₀.2 (uvec i)) := by
      intro i
      rw [← map_add, halfU_add]
      rfl
    refine ⟨c₀.1, c₀.2, hU₀, hV₀, hUV₀, hUc.le, hVc.le, fun β => ?_, ?_⟩
    · have hβ : ∀ σ τ : Bool, |∑ i, β (ρ (halfU E m kF σ c₀.1 (uvec i)))
          (ρ' (halfU F m kE τ c₀.2 (uvec i)))| ≤ α⁻¹ ^ 2 * ‖β‖ :=
        fun σ τ => (hd σ τ).2 β
      simp only [hιU, hιV]
      have := abs_sum_add_add_le β _ _ _ _ (hβ true true) (hβ true false) (hβ false true)
        (hβ false false)
      linarith
    · obtain ⟨⟨p₁, hp₁, hp₁U⟩, -⟩ := hd true true
      obtain ⟨⟨p₂, hp₂, hp₂U⟩, -⟩ := hd false true
      refine ⟨fun ε => α⁻¹ • (p₁ ε + p₂ ε), fun ε => ?_, fun i => ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα]
        have h0 := norm_add_le (p₁ ε) (p₂ ε)
        have h1 := hp₁ ε
        have h2 := hp₂ ε
        calc α⁻¹ * ‖p₁ ε + p₂ ε‖ ≤ α⁻¹ * 2 := by gcongr; linarith
          _ = 2 * α⁻¹ := by ring
      · have e : (fun ε => rad i ε • (α⁻¹ • (p₁ ε + p₂ ε))) =
            fun ε => α⁻¹ • (rad i ε • p₁ ε) + α⁻¹ • (rad i ε • p₂ ε) := by
          funext ε
          rw [smul_comm, smul_add, smul_add]
        rw [e, avg_add, avg_smul, avg_smul, hp₁U i, hp₂U i, hιU i, ← smul_add, ← smul_add,
          inv_smul_smul₀ hα.ne']
        rfl

end NormAttainment.Nuclear
