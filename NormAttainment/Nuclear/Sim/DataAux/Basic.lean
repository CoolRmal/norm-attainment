module

public import NormAttainment.Nuclear.Sim.Khintchine

/-!
# The data of Proposition `sim`: removing the signs, and replication

Helpers for `NormAttainment/Nuclear/Sim/Data.lean` (blueprint `blueprint/Nuclear.md`, §4.5),
which assembles `exists_simData` from `exists_moments` and `exists_split`. Throughout,
`Ω = {±1}ⁿ × Ω₁` carries the uniform law (`N = |Ω|`), `ξᵢ(ε, ω) = εᵢ` are the coordinate signs,
`H = signSpan n Ω₁` is their span, and orthogonality is for `⟨f, g⟩ = ∑_ω f(ω) g(ω)`.

## Orthogonality
`Orth A B` is symmetric (`orth_symm`) and passes to sups (`orth_sup_left`, write an element of
`A ⊔ A'` as a sum); for `A` the span of a family it suffices to test the members of the family
(`orth_span_range_left`, by induction on the span, `f ↦ ⟨f, g⟩` being linear).

## The projection onto `H`
* `⟨ξᵢ, ξⱼ⟩ = N δᵢⱼ` (`sum_rad_mul_rad_prod`): this is `sum_rad_mul_rad` on the cube, repeated
  `|Ω₁|` times.
* `coeffL i f = 𝔼[ξᵢ f]`, so `⟨ξᵢ, f⟩ = N 𝔼[ξᵢ f]` (`sum_rad_mul_eq`), and
  `projH f = ∑ᵢ 𝔼[ξᵢ f] ξᵢ ∈ H` (`projH_mem`).
* `⟨ξⱼ, projH f⟩ = ∑ᵢ 𝔼[ξᵢ f] N δᵢⱼ = N 𝔼[ξⱼ f] = ⟨ξⱼ, f⟩`, so `f - projH f ⊥ ξⱼ`
  (`sum_rad_mul_sub_projH`) and `H ⊥ range (a - projH ∘ a)` for every linear map `a` into
  `ℝ^Ω` (`orth_signSpan_range_sub_projH`).
* **Tensor identity.** If `𝔼 f g = ∑ᵢ 𝔼[ξᵢ f] 𝔼[ξᵢ g]` then `f - projH f ⊥ g - projH g`
  (`sum_sub_projH_mul_sub_projH`): `⟨f - projH f, projH g⟩ = 0` by the previous item, and
  `⟨f - projH f, g⟩ = N 𝔼 f g - ∑ᵢ 𝔼[ξᵢ f] ⟨ξᵢ, g⟩ = N 𝔼 f g - N ∑ᵢ 𝔼[ξᵢ f] 𝔼[ξᵢ g] = 0`.
* `H ⊔ range (a - projH ∘ a) ≤ H ⊔ range a` and `a x ∈ H ⊔ range (a - projH ∘ a)`, since
  `a x - (a - projH ∘ a) x = projH (a x) ∈ H`. Since `dim H ≤ n`,
  `dim (H ⊔ range (a - projH ∘ a) ⊔ range (d - projH ∘ d)) ≤ n + dim X + dim Y` for
  `a : X → ℝ^Ω`, `d : Y → ℝ^Ω`.

## Replication
`rep : (ε, (ω, r)) ↦ (ε, ω)` maps `{±1}ⁿ × (Ω₀ × Ω₂)` onto `{±1}ⁿ × Ω₀`, every fibre having
`|Ω₂|` points. Sums of pullbacks are multiplied by `|Ω₂|` (`sum_comp_rep`), so averages,
`l1Norm` and `l2Norm` are unchanged, and distortion bounds pass to the pulled-back subspace
(`hasDistortion_map_rep`); `signSpan` pulls back to `signSpan` (`map_rep_signSpan`), since
`ξᵢ ∘ rep = ξᵢ`.

## Assembly
`MomentData` bundles the conclusions of `exists_moments`, and `MomentData.replicate` transfers
them along `rep` (pullback is linear and commutes with `⊔` and `range`). Given them on
`{±1}ⁿ × Ω₁`, `exists_simData_of_split` applies the conclusion of `exists_split` to
`P₀ = range (aF - projH ∘ aF)` and `Q₀ = range (dE - projH ∘ dE)`: these are orthogonal to `H`
and to each other (tensor identity, with `𝔼[ξᵢ aF y] = b(Ueᵢ, y)`, `𝔼[ξᵢ dE x] = b(x, Veᵢ)`), and
`H ⊔ P₀ ≤ H ⊔ range aF`, `H ⊔ Q₀ ≤ H ⊔ range dE` carry the distortion bounds. Finally
`aF y ∈ H ⊔ P₀ ≤ H ⊔ P₁`, which is orthogonal to `Q₁` (`H ⊥ Q₁`, `P₁ ⊥ Q₁`), and likewise
`dE x ∈ H ⊔ Q₁ ⊥ P₁`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.DataAux

/-! ### Orthogonality -/

section Orth

variable {Ω : Type*} [Fintype Ω]

theorem orth_symm {A B : Submodule ℝ (Ω → ℝ)} (h : Orth A B) : Orth B A := fun f hf g hg =>
  (sum_congr rfl fun ω _ => mul_comm (f ω) (g ω)).trans (h g hg f hf)

theorem orth_sup_left {A A' B : Submodule ℝ (Ω → ℝ)} (h : Orth A B) (h' : Orth A' B) :
    Orth (A ⊔ A') B := by
  intro f hf g hg
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hf
  simp only [Pi.add_apply, add_mul, sum_add_distrib, h y hy g hg, h' z hz g hg, add_zero]

theorem orth_span_range_left {ι : Type*} {v : ι → Ω → ℝ} {B : Submodule ℝ (Ω → ℝ)}
    (h : ∀ i, ∀ g ∈ B, ∑ ω, v i ω * g ω = 0) : Orth (Submodule.span ℝ (Set.range v)) B := by
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i g hg
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hx, mul_zero]

end Orth

/-! ### The coordinate signs and the projection onto their span -/

theorem sum_eq_card_mul_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∑ ω, f ω = Fintype.card Ω * avg f := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, smul_eq_mul, mul_inv_cancel_left₀ hN]

section Signs

variable {n : ℕ} {Ω₁ : Type*} [Fintype Ω₁]

/-- `⟨ξᵢ, ξⱼ⟩ = N δᵢⱼ` on `{±1}ⁿ × Ω₁`. -/
theorem sum_rad_mul_rad_prod (i j : Fin n) :
    ∑ ω : (Fin n → Bool) × Ω₁, rad i ω.1 * rad j ω.1 =
      if i = j then (Fintype.card ((Fin n → Bool) × Ω₁) : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, sum_rad_mul_rad, Fintype.card_prod]
  split_ifs <;> simp [mul_comm]

/-- The coefficient `f ↦ 𝔼[ξᵢ f]` of the `i`-th coordinate sign. -/
def coeffL (i : Fin n) : ((Fin n → Bool) × Ω₁ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := avg (fun ω => rad i ω.1 * f ω)
  map_add' f g := by simp only [avg, Pi.add_apply, mul_add, sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun ω _ => by ring

theorem coeffL_apply (i : Fin n) (f : (Fin n → Bool) × Ω₁ → ℝ) :
    coeffL i f = avg (fun ω => rad i ω.1 * f ω) := rfl

/-- `⟨ξᵢ, f⟩ = N 𝔼[ξᵢ f]`. -/
theorem sum_rad_mul_eq [Nonempty Ω₁] (i : Fin n) (f : (Fin n → Bool) × Ω₁ → ℝ) :
    ∑ ω, rad i ω.1 * f ω = Fintype.card ((Fin n → Bool) × Ω₁) * coeffL i f :=
  sum_eq_card_mul_avg _

/-- The orthogonal projection `projH f = ∑ᵢ 𝔼[ξᵢ f] ξᵢ` onto `H = signSpan n Ω₁`. -/
def projH : ((Fin n → Bool) × Ω₁ → ℝ) →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ) where
  toFun f ω := ∑ i, coeffL i f * rad i ω.1
  map_add' f g := by
    funext ω
    simp only [map_add, add_mul, sum_add_distrib, Pi.add_apply]
  map_smul' c f := by
    funext ω
    simp only [map_smul, smul_eq_mul, mul_sum, mul_assoc, Pi.smul_apply, RingHom.id_apply]

theorem projH_apply (f : (Fin n → Bool) × Ω₁ → ℝ) (ω : (Fin n → Bool) × Ω₁) :
    projH f ω = ∑ i, coeffL i f * rad i ω.1 := rfl

theorem projH_mem (f : (Fin n → Bool) × Ω₁ → ℝ) : projH f ∈ signSpan n Ω₁ := by
  have h : projH f = ∑ i, coeffL i f • fun ω : (Fin n → Bool) × Ω₁ => rad i ω.1 := by
    funext ω
    simp only [projH_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `⟨ξⱼ, projH f⟩ = N 𝔼[ξⱼ f]`. -/
theorem sum_rad_mul_projH (j : Fin n) (f : (Fin n → Bool) × Ω₁ → ℝ) :
    ∑ ω, rad j ω.1 * projH f ω = Fintype.card ((Fin n → Bool) × Ω₁) * coeffL j f := by
  have h : ∀ i, ∑ ω : (Fin n → Bool) × Ω₁, rad j ω.1 * (coeffL i f * rad i ω.1) =
      coeffL i f * (if j = i then (Fintype.card ((Fin n → Bool) × Ω₁) : ℝ) else 0) := fun i => by
    rw [← sum_rad_mul_rad_prod, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  simp only [projH_apply, mul_sum]
  rw [sum_comm]
  simp only [h, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

/-- `f - projH f` is orthogonal to each coordinate sign. -/
theorem sum_rad_mul_sub_projH [Nonempty Ω₁] (j : Fin n) (f : (Fin n → Bool) × Ω₁ → ℝ) :
    ∑ ω, rad j ω.1 * (f ω - projH f ω) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_rad_mul_projH, sum_rad_mul_eq, sub_self]

/-- `H ⊥ range (a - projH ∘ a)`. -/
theorem orth_signSpan_range_sub_projH [Nonempty Ω₁] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a : X →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) :
    Orth (signSpan n Ω₁) (LinearMap.range (a - projH ∘ₗ a)) := by
  refine orth_span_range_left fun i g hg => ?_
  obtain ⟨x, rfl⟩ := hg
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply] using
    sum_rad_mul_sub_projH i (a x)

/-- **Tensor identity**: if `𝔼 f g = ∑ᵢ 𝔼[ξᵢ f] 𝔼[ξᵢ g]`, then the parts of `f` and `g`
orthogonal to `H` are orthogonal. -/
theorem sum_sub_projH_mul_sub_projH [Nonempty Ω₁] (f g : (Fin n → Bool) × Ω₁ → ℝ)
    (h : avg (fun ω => f ω * g ω) = ∑ i, coeffL i f * coeffL i g) :
    ∑ ω, (f ω - projH f ω) * (g ω - projH g ω) = 0 := by
  have h1 : ∑ ω, (f ω - projH f ω) * projH g ω = 0 := by
    simp only [projH_apply g, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    calc ∑ ω, (f ω - projH f ω) * (coeffL i g * rad i ω.1)
        = coeffL i g * ∑ ω, rad i ω.1 * (f ω - projH f ω) := by
          rw [mul_sum]
          exact sum_congr rfl fun ω _ => by ring
      _ = 0 := by rw [sum_rad_mul_sub_projH, mul_zero]
  have h2 : ∑ ω, projH f ω * g ω =
      ∑ i, coeffL i f * (Fintype.card ((Fin n → Bool) × Ω₁) * coeffL i g) := by
    simp only [projH_apply f, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_rad_mul_eq, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  have h3 : ∑ ω, f ω * g ω =
      Fintype.card ((Fin n → Bool) × Ω₁) * avg (fun ω => f ω * g ω) :=
    sum_eq_card_mul_avg _
  calc ∑ ω, (f ω - projH f ω) * (g ω - projH g ω)
      = ∑ ω, f ω * g ω - ∑ ω, projH f ω * g ω - ∑ ω, (f ω - projH f ω) * projH g ω := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun ω _ => by ring
    _ = 0 := by
        rw [h1, h2, h3, h, mul_sum, sub_zero, sub_eq_zero]
        exact sum_congr rfl fun i _ => by ring

/-- The tensor identity for ranges: `range (a - projH ∘ a) ⊥ range (d - projH ∘ d)`. -/
theorem orth_range_sub_projH [Nonempty Ω₁] {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : X →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ))
    (d : Y →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ))
    (h : ∀ x y, avg (fun ω => a x ω * d y ω) = ∑ i, coeffL i (a x) * coeffL i (d y)) :
    Orth (LinearMap.range (a - projH ∘ₗ a)) (LinearMap.range (d - projH ∘ₗ d)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply] using
    sum_sub_projH_mul_sub_projH (a x) (d y) (h x y)

theorem sup_range_sub_projH_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a : X →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) :
    signSpan n Ω₁ ⊔ LinearMap.range (a - projH ∘ₗ a) ≤ signSpan n Ω₁ ⊔ LinearMap.range a := by
  refine sup_le le_sup_left ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.sub_apply, LinearMap.comp_apply]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right (LinearMap.mem_range_self a x))
    (Submodule.mem_sup_left (projH_mem (a x)))

theorem mem_sup_range_sub_projH {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a : X →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) (x : X) :
    a x ∈ signSpan n Ω₁ ⊔ LinearMap.range (a - projH ∘ₗ a) := by
  have h : a x = projH (a x) + (a - projH ∘ₗ a) x := by
    rw [LinearMap.sub_apply, LinearMap.comp_apply]
    abel
  rw [h]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (projH_mem (a x)))
    (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))

omit [Fintype Ω₁] in
theorem finrank_signSpan_le : Module.finrank ℝ (signSpan n Ω₁) ≤ n :=
  (finrank_range_le_card (R := ℝ) fun (i : Fin n) (ω : (Fin n → Bool) × Ω₁) => rad i ω.1).trans_eq
    (Fintype.card_fin n)

theorem finrank_sup_range_sub_projH_le {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (a : X →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) (d : Y →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)) :
    Module.finrank ℝ ↥(signSpan n Ω₁ ⊔ LinearMap.range (a - projH ∘ₗ a) ⊔
      LinearMap.range (d - projH ∘ₗ d)) ≤ n + Module.finrank ℝ X + Module.finrank ℝ Y :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans <|
    add_le_add ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans <|
      add_le_add finrank_signSpan_le (LinearMap.finrank_range_le _))
      (LinearMap.finrank_range_le _)

end Signs

/-! ### Replication -/

/-- The projection `(ε, (ω, r)) ↦ (ε, ω)` forgetting the replica index `r`. -/
def rep (n : ℕ) (Ω₀ Ω₂ : Type*) (ω : (Fin n → Bool) × (Ω₀ × Ω₂)) : (Fin n → Bool) × Ω₀ :=
  (ω.1, ω.2.1)

section Replicate

variable {n : ℕ} {Ω₀ Ω₂ : Type*} [Fintype Ω₀] [Fintype Ω₂]

theorem sum_comp_rep (f : (Fin n → Bool) × Ω₀ → ℝ) :
    ∑ ω, f (rep n Ω₀ Ω₂ ω) = Fintype.card Ω₂ * ∑ ω, f ω := by
  simp only [rep, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, mul_sum]

theorem avg_comp_rep [Nonempty Ω₂] (f : (Fin n → Bool) × Ω₀ → ℝ) :
    avg (fun ω => f (rep n Ω₀ Ω₂ ω)) = avg f := by
  have h2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ a b c s : ℝ, c ≠ 0 → (a * (b * c))⁻¹ * (c * s) = (a * b)⁻¹ * s := by
    intro a b c s hc
    rw [← mul_assoc a b c, mul_inv, mul_assoc, inv_mul_cancel_left₀ hc]
  simp only [avg, smul_eq_mul]
  rw [sum_comp_rep]
  simp only [Fintype.card_prod, Nat.cast_mul]
  exact key _ _ _ _ h2

theorem l1Norm_comp_rep [Nonempty Ω₂] (f : (Fin n → Bool) × Ω₀ → ℝ) :
    l1Norm (fun ω => f (rep n Ω₀ Ω₂ ω)) = l1Norm f :=
  avg_comp_rep (Ω₂ := Ω₂) fun ω => |f ω|

theorem l2Norm_comp_rep [Nonempty Ω₂] (f : (Fin n → Bool) × Ω₀ → ℝ) :
    l2Norm (fun ω => f (rep n Ω₀ Ω₂ ω)) = l2Norm f :=
  congrArg Real.sqrt (avg_comp_rep (Ω₂ := Ω₂) fun ω => f ω ^ 2)

/-- Pulling back along `rep` preserves distortion bounds. -/
theorem hasDistortion_map_rep [Nonempty Ω₂] {S : Submodule ℝ ((Fin n → Bool) × Ω₀ → ℝ)}
    {D : ℝ} (h : HasDistortion S D) :
    HasDistortion (S.map (LinearMap.funLeft ℝ ℝ (rep n Ω₀ Ω₂))) D := by
  rintro _ ⟨f, hf, rfl⟩
  have e : LinearMap.funLeft ℝ ℝ (rep n Ω₀ Ω₂) f = fun ω => f (rep n Ω₀ Ω₂ ω) := rfl
  rw [e, l2Norm_comp_rep f, l1Norm_comp_rep f]
  exact h f hf

omit [Fintype Ω₀] [Fintype Ω₂] in
/-- `signSpan` pulls back to `signSpan` along `rep`. -/
theorem map_rep_signSpan :
    (signSpan n Ω₀).map (LinearMap.funLeft ℝ ℝ (rep n Ω₀ Ω₂)) = signSpan n (Ω₀ × Ω₂) := by
  rw [signSpan, Submodule.map_span, ← Set.range_comp]
  rfl

end Replicate

/-! ### Assembly -/

section Data

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} {b : E →L[ℝ] F →L[ℝ] ℝ} {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
  {V : EuclideanSpace ℝ (Fin n) →L[ℝ] F}

/-- The conclusions of `exists_moments` on `{±1}ⁿ × Ω₀`, with distortion `D` and bound `La`. -/
structure MomentData {Ω₀ : Type*} [Fintype Ω₀] (b : E →L[ℝ] F →L[ℝ] ℝ)
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F)
    (aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)) (dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ))
    (D La : ℝ) : Prop where
  aF_le : ∀ y ω, |aF y ω| ≤ La * ‖y‖
  dE_le : ∀ x ω, |dE x ω| ≤ La * ‖x‖
  aF_V : ∀ h, aF (V h) = 0
  dE_U : ∀ h, dE (U h) = 0
  moment_aF : ∀ i y, avg (fun ω => rad i ω.1 * aF y ω) = b (U (uvec i)) y
  moment_dE : ∀ i x, avg (fun ω => rad i ω.1 * dE x ω) = b x (V (uvec i))
  tensor : ∀ x y, avg (fun ω => dE x ω * aF y ω) = ∑ i, b x (V (uvec i)) * b (U (uvec i)) y
  distF : HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range aF) D
  distE : HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range dE) D

/-- The conclusions of `exists_moments` survive replication along `rep`. -/
theorem MomentData.replicate {Ω₀ Ω₂ : Type*} [Fintype Ω₀] [Fintype Ω₂] [Nonempty Ω₂]
    {aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)} {dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)}
    {D La : ℝ} (h : MomentData b U V aF dE D La) :
    MomentData b U V (LinearMap.funLeft ℝ ℝ (rep n Ω₀ Ω₂) ∘ₗ aF)
      (LinearMap.funLeft ℝ ℝ (rep n Ω₀ Ω₂) ∘ₗ dE) D La where
  aF_le y ω := h.aF_le y (rep n Ω₀ Ω₂ ω)
  dE_le x ω := h.dE_le x (rep n Ω₀ Ω₂ ω)
  aF_V k := by rw [LinearMap.comp_apply, h.aF_V, map_zero]
  dE_U k := by rw [LinearMap.comp_apply, h.dE_U, map_zero]
  moment_aF i y := (avg_comp_rep (Ω₂ := Ω₂) fun ω => rad i ω.1 * aF y ω).trans (h.moment_aF i y)
  moment_dE i x := (avg_comp_rep (Ω₂ := Ω₂) fun ω => rad i ω.1 * dE x ω).trans (h.moment_dE i x)
  tensor x y := (avg_comp_rep (Ω₂ := Ω₂) fun ω => dE x ω * aF y ω).trans (h.tensor x y)
  distF := by
    rw [LinearMap.range_comp, ← map_rep_signSpan, ← Submodule.map_sup]
    exact hasDistortion_map_rep h.distF
  distE := by
    rw [LinearMap.range_comp, ← map_rep_signSpan, ← Submodule.map_sup]
    exact hasDistortion_map_rep h.distE

/-- **`SimData` from the moment functions and Lemma `split`.** The hypothesis `hsplit` is the
conclusion of `exists_split` on `{±1}ⁿ × Ω₁` with `H = signSpan n Ω₁`, distortion `D` and
`k = n + dim F + dim E`; it is applied to `P₀ = range (aF - projH ∘ aF)` and
`Q₀ = range (dE - projH ∘ dE)`. -/
theorem exists_simData_of_split [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {Ω₁ : Type*}
    [Fintype Ω₁] [Nonempty Ω₁] {aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)}
    {dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₁ → ℝ)} {D La C₂ : ℝ} (h : MomentData b U V aF dE D La)
    (hsplit : ∀ P₀ Q₀ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ),
      Module.finrank ℝ ↥(signSpan n Ω₁ ⊔ P₀ ⊔ Q₀) ≤
        n + Module.finrank ℝ F + Module.finrank ℝ E →
      Orth (signSpan n Ω₁) P₀ → Orth (signSpan n Ω₁) Q₀ → Orth P₀ Q₀ →
      HasDistortion (signSpan n Ω₁ ⊔ P₀) D → HasDistortion (signSpan n Ω₁ ⊔ Q₀) D →
      ∃ P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ), P₀ ≤ P₁ ∧ Q₀ ≤ Q₁ ∧
        Orth (signSpan n Ω₁) P₁ ∧ Orth (signSpan n Ω₁) Q₁ ∧ Orth P₁ Q₁ ∧
        signSpan n Ω₁ ⊔ P₁ ⊔ Q₁ = ⊤ ∧ HasDistortion (signSpan n Ω₁ ⊔ P₁) (C₂ * D) ∧
        HasDistortion (signSpan n Ω₁ ⊔ Q₁) (C₂ * D)) :
    ∃ P₁ Q₁ : Submodule ℝ ((Fin n → Bool) × Ω₁ → ℝ),
      SimData b U V aF dE P₁ Q₁ (C₂ * D) La := by
  have htens : ∀ y x, avg (fun ω => aF y ω * dE x ω) =
      ∑ i, coeffL i (aF y) * coeffL i (dE x) := by
    intro y x
    have e : (fun ω => aF y ω * dE x ω) = fun ω => dE x ω * aF y ω :=
      funext fun ω => mul_comm _ _
    rw [e, h.tensor]
    exact sum_congr rfl fun i _ => by
      rw [coeffL_apply, coeffL_apply, h.moment_aF, h.moment_dE, mul_comm]
  obtain ⟨P₁, Q₁, hP, hQ, hHP, hHQ, hPQ, hspan, hdP, hdQ⟩ := hsplit _ _
    (finrank_sup_range_sub_projH_le aF dE) (orth_signSpan_range_sub_projH aF)
    (orth_signSpan_range_sub_projH dE) (orth_range_sub_projH aF dE htens)
    (fun f hf => h.distF f (sup_range_sub_projH_le aF hf))
    (fun f hf => h.distE f (sup_range_sub_projH_le dE hf))
  refine ⟨P₁, Q₁, ⟨h.aF_le, h.dE_le, h.aF_V, h.dE_U, h.moment_aF, h.moment_dE, ?_, ?_, hHP, hHQ,
    hPQ, hspan, hdQ, hdP⟩⟩
  · intro y s hs
    exact orth_sup_left hHQ hPQ (aF y) (sup_le_sup_left hP _ (mem_sup_range_sub_projH aF y)) s hs
  · intro x t ht
    exact orth_sup_left hHP (orth_symm hPQ) (dE x)
      (sup_le_sup_left hQ _ (mem_sup_range_sub_projH dE x)) t ht

end Data

end NormAttainment.Nuclear.Sim.DataAux
