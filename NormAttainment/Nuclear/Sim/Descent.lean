module

public import NormAttainment.Nuclear.Sim.Pushout
public import NormAttainment.Nuclear.Sim.PushAux.Avg

/-!
# The extended pairing on two pushouts (blueprint §4.5, "The new form")

`Pushout.exists_bilin` (leaf): the form
`b̃((x, s), (y, t)) = b(x, y) + κ(s, y) + μ(t, x)` on `(E ⊕₁ B_E) × (F ⊕₁ B_F)` descends to the
pushouts and is contractive.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Descent of the extended pairing** (blueprint §4.5).

*Proof.* `b̃` vanishes on `(-u s, s) × (F ⊕₁ B_F)` for `s ∈ S_E`:
`-b(u s, y) + κ(s, y) - μ(t, u s) = 0` by `hκS` and `hμu`; and on `(E ⊕₁ B_E) × (-v t, t)` for
`t ∈ S_F`: `-b(x, v t) - κ(s, v t) + μ(t, x) = 0` by `hκv` and `hμS`. So it descends (twice
`Submodule.liftQ`; continuity is automatic in finite dimensions).
`|b̃| ≤ ‖x‖‖y‖ + ‖s‖‖y‖ + ‖t‖‖x‖ ≤ (‖x‖ + ‖s‖)(‖y‖ + ‖t‖)`, and near-optimal representatives
(`Pushout.exists_near`) give `‖b'‖ ≤ 1`. -/
theorem Pushout.exists_bilin {E F BE BF : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup BE] [NormedSpace ℝ BE] [FiniteDimensional ℝ BE]
    [NormedAddCommGroup BF] [NormedSpace ℝ BF] [FiniteDimensional ℝ BF]
    {SE : Submodule ℝ BE} {SF : Submodule ℝ BF} {u : BE →ₗ[ℝ] E} {v : BF →ₗ[ℝ] F}
    (b : E →L[ℝ] F →L[ℝ] ℝ) (hb : ‖b‖ ≤ 1) (κ : BE →ₗ[ℝ] F →ₗ[ℝ] ℝ) (μ : BF →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hκ : ∀ s y, |κ s y| ≤ ‖s‖ * ‖y‖) (hμ : ∀ t x, |μ t x| ≤ ‖t‖ * ‖x‖)
    (hκS : ∀ s ∈ SE, ∀ y, κ s y = b (u s) y) (hμS : ∀ t ∈ SF, ∀ x, μ t x = b x (v t))
    (hκv : ∀ s, ∀ t ∈ SF, κ s (v t) = 0) (hμu : ∀ t, ∀ s ∈ SE, μ t (u s) = 0) :
    ∃ b' : Pushout SE u →L[ℝ] Pushout SF v →L[ℝ] ℝ, ‖b'‖ ≤ 1 ∧
      ∀ x s y t, b' (Pushout.inl SE u x + Pushout.inr SE u s)
        (Pushout.inl SF v y + Pushout.inr SF v t) = b x y + κ s y + μ t x := by
  -- the form `b̃` on `(E ⊕₁ B_E) × (F ⊕₁ B_F)`
  let β : WithLp 1 (E × BE) →ₗ[ℝ] WithLp 1 (F × BF) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q => b p.fst q.fst + κ p.snd q.fst + μ q.snd p.fst)
      (fun p p' q => by simp only [WithLp.add_fst, WithLp.add_snd, map_add,
          add_apply, LinearMap.add_apply]; ring)
      (fun c p q => by simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul,
          smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun p q q' => by simp only [WithLp.add_fst, WithLp.add_snd, map_add,
          LinearMap.add_apply]; ring)
      (fun c p q => by simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul,
          LinearMap.smul_apply, smul_eq_mul]; ring)
  have hβ' : ∀ p q, β p q = b p.fst q.fst + κ p.snd q.fst + μ q.snd p.fst := fun _ _ => rfl
  have hβ : ∀ x s y t, β (WithLp.toLp 1 (x, s)) (WithLp.toLp 1 (y, t)) =
      b x y + κ s y + μ t x := fun _ _ _ _ => rfl
  -- `b̃` kills the relations of the second pushout
  have h1 : pushoutRel SF v ≤ LinearMap.ker β.flip := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Pushout.mem_pushoutRel.1 hq
    refine LinearMap.ext fun p => ?_
    rw [LinearMap.flip_apply, LinearMap.zero_apply, hβ']
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg]
    rw [hκv _ t ht, hμS t ht]
    ring
  let β₁ := (pushoutRel SF v).liftQ β.flip h1
  -- and those of the first pushout
  have h2 : pushoutRel SE u ≤ LinearMap.ker β₁.flip := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Pushout.mem_pushoutRel.1 hp
    refine LinearMap.ext fun w => ?_
    obtain ⟨q, rfl⟩ := (pushoutRel SF v).mkQ_surjective w
    rw [LinearMap.flip_apply, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.flip_apply, hβ']
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, neg_apply]
    rw [hκS s hs, hμu _ s hs]
    ring
  let b₀ : Pushout SE u →ₗ[ℝ] Pushout SF v →ₗ[ℝ] ℝ := (pushoutRel SE u).liftQ β₁.flip h2
  have hb₀ : ∀ x s y t, b₀ (Pushout.inl SE u x + Pushout.inr SE u s)
      (Pushout.inl SF v y + Pushout.inr SF v t) = b x y + κ s y + μ t x := by
    intro x s y t
    rw [Pushout.inl_add_inr, Pushout.inl_add_inr]
    exact hβ x s y t
  -- the bound `|b₀ z w| ≤ ‖z‖ ‖w‖`, through near-optimal representatives
  have hbound : ∀ z w, ‖b₀ z w‖ ≤ 1 * ‖z‖ * ‖w‖ := by
    intro z w
    rw [one_mul, Real.norm_eq_abs]
    refine PushAux.le_mul_of_forall_pos (norm_nonneg _) (norm_nonneg _) fun δ hδ => ?_
    obtain ⟨x, s, rfl, hxs⟩ := Pushout.exists_near SE u z hδ
    obtain ⟨y, t, rfl, hyt⟩ := Pushout.exists_near SF v w hδ
    rw [hb₀]
    have hbxy : |b x y| ≤ ‖x‖ * ‖y‖ := by
      rw [← Real.norm_eq_abs]
      refine (b.le_opNorm₂ x y).trans ?_
      have := mul_nonneg (norm_nonneg x) (norm_nonneg y)
      nlinarith
    have := hκ s y
    have := hμ t x
    have := norm_nonneg x
    have := norm_nonneg s
    have := norm_nonneg y
    have := norm_nonneg t
    calc |b x y + κ s y + μ t x| ≤ |b x y| + |κ s y| + |μ t x| := abs_add_three _ _ _
      _ ≤ (‖x‖ + ‖s‖) * (‖y‖ + ‖t‖) := by nlinarith
      _ ≤ _ := by gcongr
  refine ⟨b₀.mkContinuous₂ 1 hbound, LinearMap.mkContinuous₂_norm_le _ zero_le_one _, ?_⟩
  intro x s y t
  rw [LinearMap.mkContinuous₂_apply, hb₀]

end NormAttainment.Nuclear.Sim
