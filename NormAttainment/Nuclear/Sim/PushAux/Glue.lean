module

public import NormAttainment.Nuclear.Sim.Pushout
public import NormAttainment.Nuclear.Sim.Trace
public import NormAttainment.Nuclear.Sim.PushAux.Coef

/-!
# The pieces of Proposition `sim` from its data (helpers for `Sim/Assembly.lean`)

Let `Ω` be a finite uniform space, `N = |Ω|`, and `ξ₁, …, ξₙ` functions on `Ω` with
`⟪ξᵢ, ξⱼ⟫ = N δᵢⱼ` (`⟪f, g⟫ = ∑_ω f(ω) g(ω)`). Functions on `Ω` are also seen in
`L₁(Ω) = PiLp 1 (fun _ : Ω => ℝ)` (norm `∑_ω |s(ω)| = N ‖s‖_{L₁}`).

* `attach ξ α U s = α U c(s)` with `c(s) = (⟪s, ξᵢ⟫)ᵢ`; `norm_attach_le`: on functions with
  `‖s‖_{L₂} ≤ D ‖s‖_{L₁}`, `‖α U c(s)‖ ≤ α N ‖s‖_{L₂} ≤ α N D ‖s‖_{L₁} = α D ‖s‖`
  (Bessel, `norm_coef_le`).
* `pairing α a s y = α ⟪s, a(y)⟫`: `abs_pairing_le` (`|a(y)(ω)| ≤ La ‖y‖` and `α La ≤ 1` give
  `|α ⟪s, a(y)⟫| ≤ ‖s‖ ‖y‖`), `pairing_eq_of_mem` (on `span ξ ⊔ Q` it equals `b(α U c(s), y)`:
  both sides are linear in `s`; at `s = ξᵢ` both are `α N b(Ueᵢ, y)` by the first moments, and
  on `Q` both vanish since `a(y) ⊥ Q` and `c = 0` on `Q`), `pairing_attach` (`a ∘ V = 0`).
* `inr_xi`, `inr_eq_zero`: in a pushout along `attach ξ α U`, `inr ξᵢ = inl (α N U eᵢ)`, and
  `inr q = inl 0 = 0` for `q ⊥ ξ` in the subspace.
* `avg_rad_smul_avg`: on `Ω = {±1}ⁿ × Ω₁`, `𝔼_ε εᵢ 𝔼_{ω₁} L(δ_{(ε, ω₁)}) = N⁻¹ L(ξᵢ)`.
* `tensor_bound`: with `j_E = 0` on `Q`, `j_F = 0` on `P`, `j_E ξᵢ = α N Xᵢ`, `j_F ξᵢ = α N Yᵢ`
  and `‖j_E δ_ω‖, ‖j_F δ_ω‖ ≤ 1`, the trace identity (`sum_bilin_single_eq`) gives
  `α² N² ∑ᵢ β(Xᵢ, Yᵢ) = N ∑_ω β(j_E δ_ω, j_F δ_ω)`, of modulus `≤ N² ‖β‖`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Nuclear.Sim.PushAux

section Attach

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The attaching map `s ↦ α U c(s)` from `L₁(Ω)` to `E`. -/
def attach (ξ : Fin n → Ω → ℝ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) :
    PiLp 1 (fun _ : Ω => ℝ) →ₗ[ℝ] E :=
  α • (U.toLinearMap ∘ₗ coef ξ ∘ₗ (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).toLinearMap)

theorem attach_apply (ξ : Fin n → Ω → ℝ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (s : PiLp 1 (fun _ : Ω => ℝ)) : attach ξ α U s = α • U (coef ξ (WithLp.ofLp s)) := rfl

/-- `‖α U c(s)‖ ≤ η ‖s‖` on functions with distortion `≤ D`, when `α D ≤ η`. -/
theorem norm_attach_le [Nonempty Ω] {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    {α D η : ℝ} (hα : 0 ≤ α) (hαD : α * D ≤ η) {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hU : ‖U‖ ≤ 1) {s : PiLp 1 (fun _ : Ω => ℝ)}
    (hs : l2Norm (WithLp.ofLp s) ≤ D * l1Norm (WithLp.ofLp s)) :
    ‖attach ξ α U s‖ ≤ η * ‖s‖ := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  rw [attach_apply, norm_smul, Real.norm_of_nonneg hα]
  calc α * ‖U (coef ξ (WithLp.ofLp s))‖ ≤ α * ‖coef ξ (WithLp.ofLp s)‖ := by
        gcongr
        exact (U.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
    _ ≤ α * (Fintype.card Ω * l2Norm (WithLp.ofLp s)) := by
        gcongr
        exact norm_coef_le hξ _
    _ ≤ α * (Fintype.card Ω * (D * l1Norm (WithLp.ofLp s))) := by gcongr
    _ = α * D * ‖s‖ := by
        rw [l1Norm_ofLp]
        field_simp
    _ ≤ η * ‖s‖ := by gcongr

end Attach

section Pairing

variable {Ω : Type*} [Fintype Ω] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pairing `(s, y) ↦ α ⟪s, a(y)⟫` of `L₁(Ω)` with `F`. -/
def pairing (α : ℝ) (a : F →ₗ[ℝ] (Ω → ℝ)) : PiLp 1 (fun _ : Ω => ℝ) →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun s y => α * ∑ ω, WithLp.ofLp s ω * a y ω)
    (fun s s' y => by
      simp only [WithLp.ofLp_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun c s y => by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring)
    (fun s y y' => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c s y => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring)

theorem pairing_apply (α : ℝ) (a : F →ₗ[ℝ] (Ω → ℝ)) (s : PiLp 1 (fun _ : Ω => ℝ)) (y : F) :
    pairing α a s y = α * ∑ ω, WithLp.ofLp s ω * a y ω := rfl

/-- `|α ⟪s, a(y)⟫| ≤ ‖s‖ ‖y‖` when `|a(y)(ω)| ≤ La ‖y‖` and `α La ≤ 1`. -/
theorem abs_pairing_le {α La : ℝ} (hα : 0 ≤ α) (hαLa : α * La ≤ 1) {a : F →ₗ[ℝ] (Ω → ℝ)}
    (ha : ∀ y ω, |a y ω| ≤ La * ‖y‖) (s : PiLp 1 (fun _ : Ω => ℝ)) (y : F) :
    |pairing α a s y| ≤ ‖s‖ * ‖y‖ := by
  rw [pairing_apply, abs_mul, abs_of_nonneg hα, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  have hS : 0 ≤ ∑ ω, |WithLp.ofLp s ω| := Finset.sum_nonneg fun ω _ => abs_nonneg _
  calc α * |∑ ω, WithLp.ofLp s ω * a y ω| ≤ α * ∑ ω, |WithLp.ofLp s ω| * (La * ‖y‖) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
        rw [abs_mul]
        gcongr
        exact ha y ω
    _ = (α * La) * ((∑ ω, |WithLp.ofLp s ω|) * ‖y‖) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ 1 * ((∑ ω, |WithLp.ofLp s ω|) * ‖y‖) := by gcongr
    _ = (∑ ω, |WithLp.ofLp s ω|) * ‖y‖ := one_mul _

/-- The pairing vanishes on the range of the attaching map when `a ∘ V = 0`. -/
theorem pairing_attach {n : ℕ} (ξ : Fin n → Ω → ℝ) (α : ℝ) {a : F →ₗ[ℝ] (Ω → ℝ)}
    {V : EuclideanSpace ℝ (Fin n) →L[ℝ] F} (haV : ∀ h, a (V h) = 0)
    (s t : PiLp 1 (fun _ : Ω => ℝ)) : pairing α a s (attach ξ α V t) = 0 := by
  rw [pairing_apply, attach_apply, map_smul, haV, smul_zero]
  simp

/-- On `span ξ ⊔ Q` the pairing is `b(α U c(s), y)`. -/
theorem pairing_eq_of_mem [Nonempty Ω] {n : ℕ} {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E →L[ℝ] F →L[ℝ] ℝ)
    {U : EuclideanSpace ℝ (Fin n) →L[ℝ] E} {a : F →ₗ[ℝ] (Ω → ℝ)} {Q : Submodule ℝ (Ω → ℝ)}
    (hmom : ∀ i y, avg (fun ω => ξ i ω * a y ω) = b (U (uvec i)) y)
    (horth : ∀ y, ∀ q ∈ Q, ∑ ω, a y ω * q ω = 0)
    (hQ : Orth (Submodule.span ℝ (Set.range ξ)) Q) (α : ℝ) {s : PiLp 1 (fun _ : Ω => ℝ)}
    (hs : WithLp.ofLp s ∈ Submodule.span ℝ (Set.range ξ) ⊔ Q) (y : F) :
    pairing α a s y = b (attach ξ α U s) y := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  -- both sides as linear functionals of `f = ofLp s`
  let L₁ : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    (pairing α a).flip y ∘ₗ (WithLp.linearEquiv 1 ℝ (Ω → ℝ)).symm.toLinearMap
  let L₂ : (Ω → ℝ) →ₗ[ℝ] ℝ := (b.flip y).toLinearMap ∘ₗ (α • (U.toLinearMap ∘ₗ coef ξ))
  have hL₁ : ∀ f, L₁ f = α * ∑ ω, f ω * a y ω := fun f => rfl
  have hL₂ : ∀ f, L₂ f = b (α • U (coef ξ f)) y := fun f => rfl
  have hle : Submodule.span ℝ (Set.range ξ) ⊔ Q ≤ LinearMap.eqLocus L₁ L₂ := by
    refine sup_le (Submodule.span_le.2 ?_) fun q hq => ?_
    · rintro _ ⟨i, rfl⟩
      change L₁ (ξ i) = L₂ (ξ i)
      have h1 : ∑ ω, ξ i ω * a y ω = Fintype.card Ω * b (U (uvec i)) y := by
        rw [← hmom i y, avg, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
      rw [hL₁, hL₂, coef_self hξ, h1]
      simp only [map_smul, smul_apply, smul_eq_mul]
    · change L₁ q = L₂ q
      have hc : coef ξ q = 0 := coef_eq_zero ξ fun i => hQ _ (Submodule.subset_span ⟨i, rfl⟩) q hq
      rw [hL₁, hL₂, hc, map_zero, smul_zero, map_zero, zero_apply,
        Finset.sum_congr rfl fun ω _ => mul_comm (q ω) (a y ω), horth y q hq, mul_zero]
  exact hle hs

end Pairing

section Pushout

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `inr` is contractive. -/
theorem norm_inr_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ B] (S : Submodule ℝ B) (u : B →ₗ[ℝ] E) (s : B) :
    ‖Pushout.inr S u s‖ ≤ ‖s‖ := by
  simpa using Pushout.norm_inl_add_inr_le S u 0 s

/-- `inr ξᵢ = α N inl (U eᵢ)` in a pushout along `attach ξ α U`. -/
theorem inr_xi {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    {S : Submodule ℝ (PiLp 1 (fun _ : Ω => ℝ))} (α : ℝ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    {i : Fin n} (hi : WithLp.toLp 1 (ξ i) ∈ S) :
    Pushout.inr S (attach ξ α U) (WithLp.toLp 1 (ξ i)) =
      (α * Fintype.card Ω) • Pushout.inl S (attach ξ α U) (U (uvec i)) := by
  rw [Pushout.inr_eq_inl_of_mem _ _ hi, attach_apply, coef_self hξ]
  simp only [map_smul, smul_smul]

/-- `inr q = 0` in a pushout along `attach ξ α U` when `q ∈ S` is orthogonal to every `ξᵢ`. -/
theorem inr_eq_zero {ξ : Fin n → Ω → ℝ} {S : Submodule ℝ (PiLp 1 (fun _ : Ω => ℝ))} (α : ℝ)
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) {q : Ω → ℝ} (hq : WithLp.toLp 1 q ∈ S)
    (hξq : ∀ i, ∑ ω, ξ i ω * q ω = 0) :
    Pushout.inr S (attach ξ α U) (WithLp.toLp 1 q) = 0 := by
  rw [Pushout.inr_eq_inl_of_mem _ _ hq, attach_apply, coef_eq_zero ξ hξq, map_zero, smul_zero,
    map_zero]

end Pushout

/-- The norm of an average of vectors of norm `≤ 1` is `≤ 1`. -/
theorem norm_avg_le_one {ι Z : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (w : ι → Z) (h : ∀ k, ‖w k‖ ≤ 1) : ‖avg w‖ ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ k, w k‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _k : ι, (1 : ℝ) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h k)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN.ne']

/-- First moments of the averaged point masses on `{±1}ⁿ × Ω₁`:
`𝔼_ε εᵢ 𝔼_{ω₁} L(δ_{(ε, ω₁)}) = N⁻¹ L(ξᵢ)`. -/
theorem avg_rad_smul_avg {n : ℕ} {Ω₁ : Type*} [Fintype Ω₁] [DecidableEq Ω₁] {Z : Type*}
    [AddCommGroup Z]
    [Module ℝ Z] (L : PiLp 1 (fun _ : (Fin n → Bool) × Ω₁ => ℝ) →ₗ[ℝ] Z) (i : Fin n) :
    avg (fun ε => rad i ε • avg (fun ω₁ => L (PiLp.single 1 (ε, ω₁) (1 : ℝ)))) =
      (Fintype.card ((Fin n → Bool) × Ω₁) : ℝ)⁻¹ •
        L (WithLp.toLp 1 (fun ω : (Fin n → Bool) × Ω₁ => rad i ω.1)) := by
  have hsum : WithLp.toLp 1 (fun ω : (Fin n → Bool) × Ω₁ => rad i ω.1) =
      ∑ ω : (Fin n → Bool) × Ω₁, rad i ω.1 • PiLp.single 1 ω (1 : ℝ) := by
    ext ω
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_sum]
  simp only [avg, map_smul, Finset.smul_sum, smul_smul, Fintype.card_prod, Fintype.sum_prod_type,
    Nat.cast_mul, mul_inv]
  exact Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ω₁ _ => by congr 1; ring

/-- **The tensor bound** from the trace identity: if `j_E = 0` on `Q`, `j_F = 0` on `P`,
`j_E ξᵢ = α N Xᵢ`, `j_F ξᵢ = α N Yᵢ` and the point masses go to the unit balls, then
`|∑ᵢ β(Xᵢ, Yᵢ)| ≤ α⁻² ‖β‖`. -/
theorem tensor_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {n : ℕ}
    {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then (Fintype.card Ω : ℝ) else 0)
    {P Q : Submodule ℝ (Ω → ℝ)} (hP : Orth (Submodule.span ℝ (Set.range ξ)) P)
    (hQ : Orth (Submodule.span ℝ (Set.range ξ)) Q) (hPQ : Orth P Q)
    (hspan : Submodule.span ℝ (Set.range ξ) ⊔ P ⊔ Q = ⊤)
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (jE : (Ω → ℝ) →ₗ[ℝ] E') (jF : (Ω → ℝ) →ₗ[ℝ] F')
    (hjE : ∀ ω, ‖jE (Pi.single ω 1)‖ ≤ 1) (hjF : ∀ ω, ‖jF (Pi.single ω 1)‖ ≤ 1)
    (hjQ : ∀ q ∈ Q, jE q = 0) (hjP : ∀ t ∈ P, jF t = 0) {α : ℝ} (hα : 0 < α)
    (X : Fin n → E') (Y : Fin n → F') (hX : ∀ i, jE (ξ i) = (α * Fintype.card Ω) • X i)
    (hY : ∀ i, jF (ξ i) = (α * Fintype.card Ω) • Y i) (β : E' →L[ℝ] F' →L[ℝ] ℝ) :
    |∑ i, β (X i) (Y i)| ≤ α⁻¹ ^ 2 * ‖β‖ := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let βt : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun f g => β (jE f) (jF g))
      (fun f f' g => by simp only [map_add, add_apply])
      (fun c f g => by simp only [map_smul, smul_apply, smul_eq_mul])
      (fun f g g' => by simp only [map_add])
      (fun c f g => by simp only [map_smul, smul_eq_mul])
  have hβt : ∀ f g, βt f g = β (jE f) (jF g) := fun _ _ => rfl
  have htr := sum_bilin_single_eq βt ξ hN.ne' hξ hP hQ hPQ hspan
    (fun s hs g => by rw [hβt, hjQ s hs, map_zero, zero_apply])
    (fun f t ht => by rw [hβt, hjP t ht, map_zero])
  have hi : ∀ i, βt (ξ i) (ξ i) = (α * N) ^ 2 * β (X i) (Y i) := by
    intro i
    rw [hβt, hX, hY]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hdiag : |∑ ω, βt (Pi.single ω 1) (Pi.single ω 1)| ≤ N * ‖β‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ ω, |βt (Pi.single ω 1) (Pi.single ω 1)| ≤ ∑ _ω : Ω, ‖β‖ := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [hβt, ← Real.norm_eq_abs]
          refine (β.le_opNorm₂ _ _).trans ?_
          calc ‖β‖ * ‖jE (Pi.single ω 1)‖ * ‖jF (Pi.single ω 1)‖ ≤ ‖β‖ * 1 * 1 := by
                gcongr
                exacts [hjE ω, hjF ω]
            _ = ‖β‖ := by ring
      _ = N * ‖β‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ i, β (X i) (Y i) =
      ((α * N) ^ 2)⁻¹ * (N * ∑ ω, βt (Pi.single ω 1) (Pi.single ω 1)) := by
    rw [htr, Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [hsum, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hN]
  calc ((α * N) ^ 2)⁻¹ * (N * |∑ ω, βt (Pi.single ω 1) (Pi.single ω 1)|)
      ≤ ((α * N) ^ 2)⁻¹ * (N * (N * ‖β‖)) := by gcongr
    _ = α⁻¹ ^ 2 * ‖β‖ := by
        field_simp

end NormAttainment.Nuclear.Sim.PushAux
