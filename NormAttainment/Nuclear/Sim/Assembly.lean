module

public import NormAttainment.Nuclear.Sim.Khintchine
public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Sim.Stable
public import NormAttainment.Nuclear.Sim.Descent
public import NormAttainment.Nuclear.Sim.Trace
public import NormAttainment.Nuclear.Sim.PushAux.Glue

/-!
# Proposition `sim` from its data (blueprint §4.5, second part)

`simConclusion_of_simData` (leaf): the two pushouts, the extended pairing, the functions
`p, q` on the cube and the tensor bound, from `SimData` and the numerical conditions on
`α, η, K`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Proposition `sim` from its data** (blueprint §4.5, second part).

*Construction.* Let `Ω = {±1}ⁿ × Ω₁`, `N = |Ω|`, `ξᵢ(ε, ω) = εᵢ`, `B = L₁(Ω)` as
`PiLp 1 (fun _ : Ω => ℝ)` (norm `∑ |s(ω)| = N ‖s‖_{L₁}`),
`S_E = H + Q₁` and `S_F = H + P₁` (transported to `PiLp 1`), and
`u s = α U (∑ᵢ (∑_ω s(ω) ξᵢ(ω)) eᵢ)`, `v t = α V (∑ᵢ (∑_ω t(ω) ξᵢ(ω)) eᵢ)`; thus `u ξᵢ = N α Ueᵢ`
and `u = 0` on `Q₁`.
* `‖u s‖ ≤ α D ‖s‖ ≤ η ‖s‖` on `S_E`: for `s = ξ·c + q`, `‖u s‖ ≤ N α ‖c‖₂`,
  `‖c‖₂ = ‖ξ·c‖_{L₂} ≤ ‖s‖_{L₂} ≤ D ‖s‖_{L₁}` (orthogonality and `distE`).
* `E' = Pushout S_E u`, `ι = inl` (isometric since `η ≤ 1`). `IsEtaExt ι η` is
  `Pushout.isEtaExt`; `HasG E' G` is `Pushout.hasG` with `g(L₁) ≤ √3` (`hasG_piLp_one`) and
  `hlift S_E` (`2 √3 K ≤ G`, `η (1 + K) ≤ 1/2`). The same for `F' = Pushout S_F v`.
* `b'` from `Pushout.exists_bilin` with `κ(s, y) = α ∑_ω s(ω) aF y ω` and
  `μ(t, x) = α ∑_ω t(ω) dE x ω`: `|κ(s, y)| ≤ α La ‖s‖ ‖y‖ ≤ ‖s‖ ‖y‖`; on `S_E`,
  `κ(s, y) = b(u s, y)` by `moment_aF` on `H` and `orth_aF` on `Q₁` (where `u = 0`);
  `κ(s, v t) = 0` by `aF_V`; symmetrically for `μ`.
* `p(ε) = 𝔼_{ω₁} inr(δ_{(ε, ω₁)})` and `q` likewise (`δ_ω` the unit point mass, norm `1`):
  `𝔼 εᵢ p(ε) = inr(ξᵢ / N) = inl(u ξᵢ / N) = α ι(Ueᵢ)`.
* Tensor bound: `β̃(f, g) = β(inr f, inr g)` vanishes on `Q₁ × ·` (`inr = inl ∘ u = 0` there) and
  on `· × P₁`, so `sum_bilin_single_eq` (trace in a basis adapted to `H ⊕ P₁ ⊕ Q₁`) gives
  `N ∑_ω β̃(δ_ω, δ_ω) = ∑ᵢ β̃(ξᵢ, ξᵢ) = N² α² ∑ᵢ β(ιUeᵢ, ι'Veᵢ)`, and the left side is
  `N² 𝔼_ω β(inr δ_ω, inr δ_ω)`, of absolute value `≤ N² ‖β‖`. -/
theorem simConclusion_of_simData {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : E →L[ℝ] F →L[ℝ] ℝ} (hb : ‖b‖ ≤ 1) {G α η K D La : ℝ} (hE : HasG E G) (hF : HasG F G)
    {n : ℕ} {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E} {V : EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0)
    {Ω₁ : Type} [Fintype Ω₁] [Nonempty Ω₁]
    {aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)} {dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)}
    {P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ)}
    (hd : SimData b U V aF dE P₁ Q₁ D La)
    (hlift : ∀ S : Submodule ℝ (PiLp 1 (fun _ : (Fin n → Bool) × Ω₁ => ℝ)),
      (∀ s ∈ S, l2Norm (WithLp.ofLp s) ≤ D * l1Norm (WithLp.ofLp s)) → LiftProperty S K)
    (hα : 0 < α) (hαD : α * D ≤ η) (hαLa : α * La ≤ 1) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hηK : η * (1 + K) ≤ 1 / 2) (hKG : 2 * Real.sqrt 3 * K ≤ G) (hG : Real.sqrt 3 ≤ G) :
    SimConclusion G α η b U V := by
  -- the annihilation `b(ran U, ran V) = 0` enters only through `hd` (`aF_V`, `dE_U`)
  have _ := hUV
  classical
  -- the coordinate signs `ξᵢ(ε, ω₁) = εᵢ` on `Ω = {±1}ⁿ × Ω₁`, orthogonal with `⟪ξᵢ, ξᵢ⟫ = N`
  let ξ : Fin n → (Fin n → Bool) × Ω₁ → ℝ := fun i ω => rad i ω.1
  have hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω =
      if i = j then (Fintype.card ((Fin n → Bool) × Ω₁) : ℝ) else 0 := by
    intro i j
    rw [Fintype.sum_prod_type]
    simp only [ξ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_rad_mul_rad, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    split_ifs <;> push_cast <;> ring
  have hξH : ∀ i, ξ i ∈ signSpan n Ω₁ := fun i => Submodule.subset_span ⟨i, rfl⟩
  -- the subspaces `S_E = H + Q₁`, `S_F = H + P₁` of `L₁(Ω)` and the attaching maps `u, v`
  let e := (WithLp.linearEquiv 1 ℝ ((Fin n → Bool) × Ω₁ → ℝ)).toLinearMap
  let SE : Submodule ℝ (PiLp 1 (fun _ : (Fin n → Bool) × Ω₁ => ℝ)) :=
    (signSpan n Ω₁ ⊔ Q₁).comap e
  let SF : Submodule ℝ (PiLp 1 (fun _ : (Fin n → Bool) × Ω₁ => ℝ)) :=
    (signSpan n Ω₁ ⊔ P₁).comap e
  have hSE : ∀ f, WithLp.toLp 1 f ∈ SE ↔ f ∈ signSpan n Ω₁ ⊔ Q₁ := fun f => Iff.rfl
  have hSF : ∀ f, WithLp.toLp 1 f ∈ SF ↔ f ∈ signSpan n Ω₁ ⊔ P₁ := fun f => Iff.rfl
  let u := PushAux.attach ξ α U
  let v := PushAux.attach ξ α V
  have hη1 : η ≤ 1 := by nlinarith
  have hu : ∀ s ∈ SE, ‖u s‖ ≤ η * ‖s‖ := fun s hs =>
    PushAux.norm_attach_le hξ hα.le hαD hU (hd.distE _ hs)
  have hv : ∀ t ∈ SF, ‖v t‖ ≤ η * ‖t‖ := fun t ht =>
    PushAux.norm_attach_le hξ hα.le hαD hV (hd.distF _ ht)
  have hu1 : ∀ s ∈ SE, ‖u s‖ ≤ ‖s‖ := fun s hs =>
    (hu s hs).trans (mul_le_of_le_one_left (norm_nonneg _) hη1)
  have hv1 : ∀ t ∈ SF, ‖v t‖ ≤ ‖t‖ := fun t ht =>
    (hv t ht).trans (mul_le_of_le_one_left (norm_nonneg _) hη1)
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg 3).trans hG
  -- `g ≤ G` for both pushouts (Lemma `stable`)
  have hGE : HasG (Pushout SE u) G := Pushout.hasG hE (hasG_piLp_one _)
    (hlift SE fun s hs => hd.distE _ hs) hu hη hK hηK (Real.sqrt_nonneg 3) hKG hG0
  have hGF : HasG (Pushout SF v) G := Pushout.hasG hF (hasG_piLp_one _)
    (hlift SF fun t ht => hd.distF _ ht) hv hη hK hηK (Real.sqrt_nonneg 3) hKG hG0
  -- the extended pairing `b̃((x, s), (y, t)) = b(x, y) + α ⟪s, a([y])⟫ + α ⟪t, d([x])⟫`
  obtain ⟨b', hb', hb'eq⟩ := Pushout.exists_bilin (SE := SE) (SF := SF) (u := u) (v := v) b hb
    (PushAux.pairing α aF) (PushAux.pairing α dE)
    (PushAux.abs_pairing_le hα.le hαLa hd.aF_le) (PushAux.abs_pairing_le hα.le hαLa hd.dE_le)
    (fun s hs y => PushAux.pairing_eq_of_mem hξ b hd.moment_aF hd.orth_aF hd.orth_Q α hs y)
    (fun t ht x => PushAux.pairing_eq_of_mem hξ b.flip hd.moment_dE hd.orth_dE hd.orth_P α ht x)
    (fun s t _ => PushAux.pairing_attach ξ α hd.aF_V s t)
    (fun t s _ => PushAux.pairing_attach ξ α hd.dE_U t s)
  -- `inr ξᵢ = α N ι(Ueᵢ)`
  have hxiE : ∀ i, Pushout.inr SE u (WithLp.toLp 1 (ξ i)) =
      (α * Fintype.card ((Fin n → Bool) × Ω₁)) • Pushout.inl SE u (U (uvec i)) := fun i =>
    PushAux.inr_xi hξ α U ((hSE _).2 (Submodule.mem_sup_left (hξH i)))
  have hxiF : ∀ i, Pushout.inr SF v (WithLp.toLp 1 (ξ i)) =
      (α * Fintype.card ((Fin n → Bool) × Ω₁)) • Pushout.inl SF v (V (uvec i)) := fun i =>
    PushAux.inr_xi hξ α V ((hSF _).2 (Submodule.mem_sup_left (hξH i)))
  have hN : (Fintype.card ((Fin n → Bool) × Ω₁) : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 Fintype.card_pos).ne'
  refine ⟨Pushout SE u, Pushout SF v, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Pushout.inlₗᵢ SE u hu1, Pushout.inlₗᵢ SF v hv1, b', hb', ?_, hGE,
    hGF, Pushout.isEtaExt SE u hu1 hu hη, Pushout.isEtaExt SF v hv1 hv hη, ?_, ?_, ?_⟩
  · -- `b'` extends `b`
    intro x y
    have := hb'eq x 0 y 0
    simp only [map_zero, add_zero, LinearMap.zero_apply] at this
    simpa using this
  · -- `p(ε) = 𝔼_{ω₁} inr(δ_{(ε, ω₁)})`
    refine ⟨fun ε => avg (fun ω₁ => Pushout.inr SE u (PiLp.single 1 (ε, ω₁) (1 : ℝ))),
      fun ε => PushAux.norm_avg_le_one _ fun ω₁ => (PushAux.norm_inr_le SE u _).trans (by simp),
      fun i => ?_⟩
    rw [PushAux.avg_rad_smul_avg (Pushout.inr SE u) i]
    change _ • Pushout.inr SE u (WithLp.toLp 1 (ξ i)) = _
    rw [hxiE, smul_smul, Pushout.inlₗᵢ_apply]
    congr 1
    field_simp
  · -- `q(ε) = 𝔼_{ω₁} inr(δ_{(ε, ω₁)})` in the second pushout
    refine ⟨fun ε => avg (fun ω₁ => Pushout.inr SF v (PiLp.single 1 (ε, ω₁) (1 : ℝ))),
      fun ε => PushAux.norm_avg_le_one _ fun ω₁ => (PushAux.norm_inr_le SF v _).trans (by simp),
      fun i => ?_⟩
    rw [PushAux.avg_rad_smul_avg (Pushout.inr SF v) i]
    change _ • Pushout.inr SF v (WithLp.toLp 1 (ξ i)) = _
    rw [hxiF, smul_smul, Pushout.inlₗᵢ_apply]
    congr 1
    field_simp
  · -- the tensor bound
    intro β
    exact PushAux.tensor_bound hξ hd.orth_P hd.orth_Q hd.orth_PQ hd.span
      (Pushout.inr SE u ∘ₗ (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap)
      (Pushout.inr SF v ∘ₗ (WithLp.linearEquiv 1 ℝ _).symm.toLinearMap)
      (fun ω => (PushAux.norm_inr_le SE u _).trans (by simp))
      (fun ω => (PushAux.norm_inr_le SF v _).trans (by simp))
      (fun q hq => PushAux.inr_eq_zero α U ((hSE q).2 (Submodule.mem_sup_right hq))
        fun i => hd.orth_Q _ (hξH i) q hq)
      (fun t ht => PushAux.inr_eq_zero α V ((hSF t).2 (Submodule.mem_sup_right ht))
        fun i => hd.orth_P _ (hξH i) t ht)
      hα (fun i => Pushout.inlₗᵢ SE u hu1 (U (uvec i)))
      (fun i => Pushout.inlₗᵢ SF v hv1 (V (uvec i))) hxiE hxiF β

end NormAttainment.Nuclear.Sim
