module

public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Sim.Reg
public import NormAttainment.Nuclear.Sim.Represent
public import NormAttainment.Nuclear.Sim.RegAux.Moments
public import NormAttainment.Nuclear.Sim.RegAux.Quotient

/-!
# The regularized moment functions (blueprint §4.5, first paragraph up to Lemma `split`)

`exists_moments` (leaf): functions `aF y = a([y])` and `dE x = d([x])` on `{±1}ⁿ × Ω₀` with the
right first moments, the tensor identity `𝔼 d([x]) a([y]) = ∑ᵢ b(x, Veᵢ) b(Ueᵢ, y)`, and
distortion `≤ Cm G²` on `H + a(P)` and on `H + d(Q)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **The moment functions** (blueprint §4.5, steps 1–4 of the proof of `exists_simData`).

*Proof.* `P = F / V ℓ₂ⁿ`, `Q = E / U ℓ₂ⁿ` (ranges are closed: finite-dimensional). The lower
bound `1/4` gives `LiftProperty (range V) (Cl √2)` by `exists_isLiftConst` (Euclidean norm
`|V h| = ‖h‖`, distortion `4`), so `g(P), g(Q) ≤ G₀ = Cl √2 G` by
`LiftProperty.hasG_quotient`. Let `A : ℓ₂ⁿ → P*`, `eᵢ ↦ b(Ueᵢ, ·)` and `B : ℓ₂ⁿ → Q*`,
`eᵢ ↦ b(·, Veᵢ)` (`‖A‖, ‖B‖ ≤ 1`).
1. `hasRep_dual`: `a_*`, `d_*` on the cube, bounded by `G₀`, with `𝔼 εᵢ a_* = Aeᵢ`,
   `𝔼 εᵢ d_* = Beᵢ`.
2. `exists_mixed` (`L₁ = L₂ = G₀`) and `exists_represent` with the finite family
   `-2⁻ⁿ a_*(ε) ⊗ d_*(ε)`: `m, l` on a finite uniform `Ω_m`, bounded by
   `(2(4G₀³ + G₀² + 1))^{1/2}`, with `𝔼 m ⊗ l = ∑ Aeᵢ ⊗ Beᵢ - 𝔼 a_* ⊗ d_*` against
   evaluations at points of `P`, `Q` (elements of `P**`, `Q**`).
3. On `{±1}ⁿ × (Ω_m × Bool)`: `a₀ = a_* + σ m`, `d₀ = d_* + σ l` (`σ` the sign of the bit).
4. `exists_reg` for `a₀` (in `P*`) and for `d₀` (in `Q*`), with independent factors `Ω₂`,
   `Ω₂'`; on `Ω₀ = Ω_m × Bool × Ω₂ × Ω₂'` put `a = a₀ + w`, `d = d₀ + w'`. The means of `w, w'`
   vanish, so the first moments and `𝔼 a ⊗ d = ∑ Aeᵢ ⊗ Beᵢ` survive, and the distortion bounds
   pull back along the projections (`l1Norm`, `l2Norm` are unchanged by a factor on which the
   function does not depend).
Then `aF y ω = a(ω)([y])`, `dE x ω = d(ω)([x])`, `Cm = 2 C₁ Cl²` and
`La = 2 (G₀ + (2(4G₀³ + G₀² + 1))^{1/2})`; `aF (V h) = 0` since `[V h] = 0`. -/
theorem exists_moments : ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ G : ℝ, 1 ≤ G → ∃ La : ℝ, 0 < La ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (b : E →L[ℝ] F →L[ℝ] ℝ), ‖b‖ ≤ 1 → HasG E G → HasG F G →
      ∀ (n : ℕ) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F),
        ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → (∀ h, ‖h‖ / 4 ≤ ‖U h‖) → (∀ h, ‖h‖ / 4 ≤ ‖V h‖) →
        (∀ i j, b (U (uvec i)) (V (uvec j)) = 0) →
        ∃ (Ω₀ : Type) (_ : Fintype Ω₀) (_ : Nonempty Ω₀)
          (aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)) (dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)),
          (∀ y ω, |aF y ω| ≤ La * ‖y‖) ∧ (∀ x ω, |dE x ω| ≤ La * ‖x‖) ∧
          (∀ h, aF (V h) = 0) ∧ (∀ h, dE (U h) = 0) ∧
          (∀ i y, avg (fun ω => rad i ω.1 * aF y ω) = b (U (uvec i)) y) ∧
          (∀ i x, avg (fun ω => rad i ω.1 * dE x ω) = b x (V (uvec i))) ∧
          (∀ x y, avg (fun ω => dE x ω * aF y ω) =
            ∑ i, b x (V (uvec i)) * b (U (uvec i)) y) ∧
          HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range aF) (Cm * G ^ 2) ∧
          HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range dE) (Cm * G ^ 2) := by
  obtain ⟨C₁, hC₁, hcore⟩ := RegAux.exists_core
  obtain ⟨Cl, hCl1, hCl⟩ := exists_isLiftConst
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs4 : Real.sqrt (Real.sqrt 4) ^ 2 = 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), h4]
  have hs1 : 1 ≤ Real.sqrt (Real.sqrt 4) := by
    rw [h4]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  refine ⟨2 * C₁ * Cl ^ 2, ?_, ?_⟩
  · have : 1 ≤ Cl ^ 2 := one_le_pow₀ hCl1
    nlinarith
  intro G hG
  -- `G₀ = Cl √2 G` bounds `g` of the quotients
  obtain ⟨G₀, hG₀_def⟩ : ∃ G₀ : ℝ, G₀ = Cl * Real.sqrt (Real.sqrt 4) * G := ⟨_, rfl⟩
  have hG₀1 : 1 ≤ G₀ := by
    rw [hG₀_def]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCl1 hs1) hG
  have hconst : C₁ * G₀ ^ 2 = 2 * C₁ * Cl ^ 2 * G ^ 2 := by
    rw [hG₀_def, mul_pow, mul_pow, hs4]
    ring
  refine ⟨2 * (G₀ + Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1))), by positivity, ?_⟩
  intro E F _ _ _ _ _ _ b hb hE hF n U V hU hV hU4 hV4 hUV
  have : IsClosed ((LinearMap.range V.toLinearMap : Submodule ℝ F) : Set F) :=
    Submodule.isClosed_of_finiteDimensional _
  have : IsClosed ((LinearMap.range U.toLinearMap : Submodule ℝ E) : Set E) :=
    Submodule.isClosed_of_finiteDimensional _
  have hG0 : 0 ≤ G := by linarith
  have hP := RegAux.hasG_quotient_range hCl hCl1 hG0 hF V hV hV4
  have hQ := RegAux.hasG_quotient_range hCl hCl1 hG0 hE U hU hU4
  rw [← hG₀_def] at hP hQ
  have hbUV := RegAux.bilin_eq_zero b U V hUV
  -- `A : ℓ₂ⁿ → P*`, `h ↦ b(U h, ·)` and `B : ℓ₂ⁿ → Q*`, `h ↦ b(·, V h)`
  obtain ⟨A, hA, hAb⟩ := RegAux.exists_descend (X := F ⧸ LinearMap.range V.toLinearMap)
    (LinearMap.range V.toLinearMap).mkQ (fun x δ hδ => Submodule.Quotient.norm_mk_lt x hδ)
    (b.comp U) ((ContinuousLinearMap.opNorm_comp_le b U).trans
      ((mul_le_mul hb hU (norm_nonneg U) zero_le_one).trans_eq (one_mul 1)))
    (fun h m hm => by
      obtain ⟨h', rfl⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 hm)
      exact hbUV h h')
  obtain ⟨B, hB, hBb⟩ := RegAux.exists_descend (X := E ⧸ LinearMap.range U.toLinearMap)
    (LinearMap.range U.toLinearMap).mkQ (fun x δ hδ => Submodule.Quotient.norm_mk_lt x hδ)
    (b.flip.comp V) ((ContinuousLinearMap.opNorm_comp_le b.flip V).trans
      (by
        rw [ContinuousLinearMap.opNorm_flip]
        exact (mul_le_mul hb hV (norm_nonneg V) zero_le_one).trans_eq (one_mul 1)))
    (fun h m hm => by
      obtain ⟨h', rfl⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 hm)
      exact hbUV h' h)
  -- steps 1–4 on the quotients
  obtain ⟨Ω₀, _, _, a, d, ha, hd, hmA, hmB, hten, hdisA, hdisB⟩ :=
    hcore G₀ hG₀1 (F ⧸ LinearMap.range V.toLinearMap) (E ⧸ LinearMap.range U.toLinearMap)
      hP hQ n A B hA hB
  rw [hconst] at hdisA hdisB
  -- `aF y = a([y])` and `dE x = d([x])`
  let aF : F →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ) :=
    { toFun := fun y ω => a ω ((LinearMap.range V.toLinearMap).mkQ y)
      map_add' := fun y₁ y₂ => by
        funext ω
        simp
      map_smul' := fun c y => by
        funext ω
        simp }
  let dE : E →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ) :=
    { toFun := fun x ω => d ω ((LinearMap.range U.toLinearMap).mkQ x)
      map_add' := fun x₁ x₂ => by
        funext ω
        simp
      map_smul' := fun c x => by
        funext ω
        simp }
  refine ⟨Ω₀, inferInstance, inferInstance, aF, dE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y ω
    show |a ω ((LinearMap.range V.toLinearMap).mkQ y)| ≤ _
    rw [← Real.norm_eq_abs]
    calc ‖a ω ((LinearMap.range V.toLinearMap).mkQ y)‖
        ≤ ‖a ω‖ * ‖(LinearMap.range V.toLinearMap).mkQ y‖ := (a ω).le_opNorm _
      _ ≤ 2 * (G₀ + Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1))) * ‖y‖ :=
          mul_le_mul (ha ω) (Submodule.Quotient.norm_mk_le _ y) (norm_nonneg _)
            (by positivity)
  · intro x ω
    show |d ω ((LinearMap.range U.toLinearMap).mkQ x)| ≤ _
    rw [← Real.norm_eq_abs]
    calc ‖d ω ((LinearMap.range U.toLinearMap).mkQ x)‖
        ≤ ‖d ω‖ * ‖(LinearMap.range U.toLinearMap).mkQ x‖ := (d ω).le_opNorm _
      _ ≤ 2 * (G₀ + Real.sqrt (2 * (4 * G₀ ^ 3 + G₀ ^ 2 + 1))) * ‖x‖ :=
          mul_le_mul (hd ω) (Submodule.Quotient.norm_mk_le _ x) (norm_nonneg _)
            (by positivity)
  · intro h
    funext ω
    show a ω ((LinearMap.range V.toLinearMap).mkQ (V h)) = 0
    rw [show (LinearMap.range V.toLinearMap).mkQ (V h) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ h)]
    exact map_zero _
  · intro h
    funext ω
    show d ω ((LinearMap.range U.toLinearMap).mkQ (U h)) = 0
    rw [show (LinearMap.range U.toLinearMap).mkQ (U h) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ h)]
    exact map_zero _
  · intro i y
    exact (hmA i ((LinearMap.range V.toLinearMap).mkQ y)).trans (hAb (uvec i) y)
  · intro i x
    exact (hmB i ((LinearMap.range U.toLinearMap).mkQ x)).trans (hBb (uvec i) x)
  · intro x y
    refine (hten ((LinearMap.range V.toLinearMap).mkQ y)
      ((LinearMap.range U.toLinearMap).mkQ x)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAb, hBb]
    rfl
  · exact RegAux.hasDistortion_of aF fun v y =>
      hdisA v ((LinearMap.range V.toLinearMap).mkQ y)
  · exact RegAux.hasDistortion_of dE fun v x =>
      hdisB v ((LinearMap.range U.toLinearMap).mkQ x)

end NormAttainment.Nuclear.Sim
