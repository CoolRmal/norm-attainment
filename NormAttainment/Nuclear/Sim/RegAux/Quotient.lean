module

public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Nuc.Euclid

/-!
# The quotients `P = F / V ℓ₂ⁿ` and their duals (helpers for `exists_moments`)

* `exists_descend`: let `π : B → X` be linear with the quotient-norm property (every `x` has
  preimages of norm `< ‖x‖ + δ`) and let `Φ : ℓ₂ⁿ → B*` with `‖Φ‖ ≤ 1` vanish on `ker π`.
  Then `A h (π m) = Φ h m` defines `A : ℓ₂ⁿ → X*` with `‖A‖ ≤ 1`: with a section `s` of `π`,
  `A h x = Φ h (s x)` is well defined and linear because `Φ h` vanishes on `ker π`, and
  `|Φ h m| ≤ ‖Φ h‖ ‖m‖ ≤ ‖Φ h‖ (‖x‖ + δ)` for preimages `m` of `x` gives `‖A h‖ ≤ ‖Φ h‖`.
  (It is stated for an abstract `X`, applied to `X = B ⧸ S` with `π = mkQ`.)
* `hasG_quotient_range`: if `V : ℓ₂ⁿ → B` has `‖V‖ ≤ 1` and `‖h‖/4 ≤ ‖V h‖`, then the range of
  `V` with the Euclidean norm `|V h| = ‖h‖` satisfies `‖s‖ ≤ |s| ≤ 4 ‖s‖`, so Lemma `lift`
  (`IsLiftConst`) and `LiftProperty.hasG_quotient` give `g(B / V ℓ₂ⁿ) ≤ Cl 4^{1/4} g(B)`.
* `bilin_eq_zero`: `b(U eᵢ, V eⱼ) = 0` for all `i, j` gives `b(U h, V h') = 0` (expand `h, h'`
  in the unit vectors).
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **Descending an operator into the dual of a quotient.** -/
theorem exists_descend {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (π : B →ₗ[ℝ] X) (hπ : ∀ (x : X) (δ : ℝ), 0 < δ → ∃ m, π m = x ∧ ‖m‖ < ‖x‖ + δ)
    (Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ B) (hΦ : ‖Φ‖ ≤ 1)
    (hker : ∀ h m, π m = 0 → Φ h m = 0) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ X, ‖A‖ ≤ 1 ∧
      ∀ h m, A h (π m) = Φ h m := by
  -- a section `s` of `π`
  obtain ⟨s, hπs⟩ : ∃ s : X → B, ∀ x, π (s x) = x := by
    have hsurj : Function.Surjective π := fun x => by
      obtain ⟨m, hm, -⟩ := hπ x 1 one_pos
      exact ⟨m, hm⟩
    exact ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
  -- `Φ h m` only depends on `π m`
  have hwd : ∀ h m m', π m = π m' → Φ h m = Φ h m' := by
    intro h m m' hmm'
    have h0 : π (m - m') = 0 := by rw [map_sub, hmm', sub_self]
    have h1 := hker h _ h0
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  have hbound : ∀ h x, ‖Φ h (s x)‖ ≤ ‖Φ h‖ * ‖x‖ := by
    intro h x
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < δ / (‖Φ h‖ + 1) := by positivity
    obtain ⟨m, hm, hmx⟩ := hπ x _ hδ'
    have hm' : Φ h (s x) = Φ h m := hwd h _ _ (by rw [hπs, hm])
    rw [hm']
    calc ‖Φ h m‖ ≤ ‖Φ h‖ * ‖m‖ := (Φ h).le_opNorm m
      _ ≤ ‖Φ h‖ * (‖x‖ + δ / (‖Φ h‖ + 1)) :=
          mul_le_mul_of_nonneg_left hmx.le (norm_nonneg _)
      _ = ‖Φ h‖ * ‖x‖ + ‖Φ h‖ / (‖Φ h‖ + 1) * δ := by ring
      _ ≤ ‖Φ h‖ * ‖x‖ + 1 * δ := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ‖Φ h‖ * ‖x‖ + δ := by ring
  -- the descended functionals `x ↦ Φ h (s x)`
  let ψ : EuclideanSpace ℝ (Fin n) → X →ₗ[ℝ] ℝ := fun h =>
    { toFun := fun x => Φ h (s x)
      map_add' := fun x y =>
        (hwd h _ _ (by rw [map_add, hπs, hπs, hπs])).trans (map_add (Φ h) (s x) (s y))
      map_smul' := fun c x =>
        (hwd h _ _ (by rw [map_smul, hπs, hπs])).trans (map_smul (Φ h) c (s x)) }
  let ψc : EuclideanSpace ℝ (Fin n) → StrongDual ℝ X := fun h =>
    (ψ h).mkContinuous ‖Φ h‖ (hbound h)
  have hψc : ∀ h x, ψc h x = Φ h (s x) := fun h x => rfl
  let A₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] StrongDual ℝ X :=
    { toFun := ψc
      map_add' := fun h₁ h₂ => by
        ext x
        simp only [hψc, map_add]
        rfl
      map_smul' := fun c h => by
        ext x
        simp only [hψc, map_smul]
        rfl }
  have hA₀ : ∀ h, ‖A₀ h‖ ≤ 1 * ‖h‖ := by
    intro h
    calc ‖A₀ h‖ = ‖ψc h‖ := rfl
      _ ≤ ‖Φ h‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
      _ ≤ ‖Φ‖ * ‖h‖ := Φ.le_opNorm h
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hΦ (norm_nonneg _)
  refine ⟨A₀.mkContinuous 1 hA₀, LinearMap.mkContinuous_norm_le _ zero_le_one _, ?_⟩
  intro h m
  exact hwd h _ _ (hπs _)

/-- **`g` of the quotient by the range of an almost isometric `V : ℓ₂ⁿ → B`** (Lemma `lift`
with distortion `4`). -/
theorem hasG_quotient_range {Cl : ℝ} (hCl : IsLiftConst Cl) (hCl1 : 1 ≤ Cl) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : ℝ} (hG : 0 ≤ G)
    (hF : HasG F G) {n : ℕ} (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (hV : ‖V‖ ≤ 1)
    (hV4 : ∀ h, ‖h‖ / 4 ≤ ‖V h‖)
    [IsClosed ((LinearMap.range V.toLinearMap : Submodule ℝ F) : Set F)] :
    HasG (F ⧸ LinearMap.range V.toLinearMap) (Cl * Real.sqrt (Real.sqrt 4) * G) := by
  have hinj : Function.Injective V.toLinearMap := by
    intro h₁ h₂ heq
    have h1 := hV4 (h₁ - h₂)
    have h2 : V (h₁ - h₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 heq
    rw [h2, norm_zero] at h1
    have h3 : ‖h₁ - h₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  let T : LinearMap.range V.toLinearMap →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjective V.toLinearMap hinj).symm.toLinearMap
  have hT : ∀ s : LinearMap.range V.toLinearMap, V (T s) = (s : F) := fun s =>
    LinearEquiv.ofInjective_symm_apply (f := V.toLinearMap) (h := hinj) s
  have hlift := hCl F (LinearMap.range V.toLinearMap) (EuclideanSpace ℝ (Fin n)) T 4
    (by norm_num)
    (fun s => by
      constructor
      · rw [← hT s]
        exact (V.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hV)
      · rw [← hT s]
        have := hV4 (T s)
        linarith)
  have hK : 0 ≤ Cl * Real.sqrt (Real.sqrt 4) := by positivity
  exact hlift.hasG_quotient hF hK hG

/-- `b(U eᵢ, V eⱼ) = 0` for all `i, j` gives `b(U h, V h') = 0`. -/
theorem bilin_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (b : E →L[ℝ] F →L[ℝ] ℝ)
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] F)
    (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0) (h h' : EuclideanSpace ℝ (Fin n)) :
    b (U h) (V h') = 0 := by
  rw [clm_apply_eq_sum U h, clm_apply_eq_sum V h']
  simp [hUV]

end NormAttainment.Nuclear.Sim.RegAux
