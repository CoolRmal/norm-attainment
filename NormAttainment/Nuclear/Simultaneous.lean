module

public import NormAttainment.Nuclear.Sim.Lift
public import NormAttainment.Nuclear.Sim.Data
public import NormAttainment.Nuclear.Sim.Assembly

/-!
# Proposition `sim`: the simultaneous extension

Blueprint `blueprint/Nuclear.md`, §4 (Sections 2–4 of the draft). The proof is split into the
files of `NormAttainment/Nuclear/Sim/`:

* `Sim/Data.lean` (`exists_simData`): the probabilistic part. Lemma `reg` (after Lemma `dom`)
  regularizes the joint law of `(ξ · v + a(x))`, and Lemma `split` produces
  `L₂ᴺ = H ⊕ P₁ ⊕ Q₁` with `L₂/L₁` distortion `≤ Cd G²` on `H + P₁` and `H + Q₁`.
* `Sim/Lift.lean` (`exists_isLiftConst`): Lemma `lift`, `K(D) = Cl D^{1/4}`.
* `Sim/Assembly.lean` (`simConclusion_of_simData`): the two pushouts along `S_E = H + Q₁` and
  `S_F = H + P₁`, Lemma `stable` (`g ≤ G`), the descent of the new pairing, and the tensor
  identity `𝔼 p ⊗ q = α² ∑ Ueᵢ ⊗ Veᵢ` from a basis adapted to `H ⊕ P₁ ⊕ Q₁`.

Here only the constants are chosen: `G = 12 Cl² √Cd` makes `2 √3 K(D) ≤ G` for
`D = Cd G²` (indeed `K(D)² = Cl² √Cd G`), then `η = 1/(2(1 + K(D)))` and
`α = min(η/D, 1/La)`. (The draft's values are `G = 2⁴⁰`, `η > 2⁻³⁷`, `α = 2⁻¹⁶⁰`.)
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

/-- **Proposition `sim`**, with explicit constants. -/
theorem exists_simProperty : ∃ G α η : ℝ, Real.sqrt 3 ≤ G ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ η ∧ η < 1 ∧
    SimProperty G α η := by
  obtain ⟨Cd, hCd, hdata⟩ := Sim.exists_simData
  obtain ⟨Cl, hCl, hlift⟩ := Sim.exists_isLiftConst
  have hsqCd : 1 ≤ Real.sqrt Cd := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hCd
  have hCl2 : 1 ≤ Cl ^ 2 := one_le_pow₀ hCl
  set G : ℝ := 12 * Cl ^ 2 * Real.sqrt Cd with hG
  have hG12 : 12 ≤ G := by
    have : 1 ≤ Cl ^ 2 * Real.sqrt Cd := one_le_mul_of_one_le_of_one_le hCl2 hsqCd
    linarith
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 ≤ G := by linarith
  obtain ⟨La, hLa, hdataG⟩ := hdata G hG1
  set D : ℝ := Cd * G ^ 2 with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hG1)
  have hD0 : 0 < D := by linarith
  set K : ℝ := Cl * Real.sqrt (Real.sqrt D) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  set η : ℝ := 1 / (2 * (1 + K)) with hη
  have hη0 : 0 < η := by positivity
  have hηK : η * (1 + K) = 1 / 2 := by
    rw [hη]
    field_simp
  have hη1 : η < 1 := by
    have : η * 1 ≤ η * (1 + K) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
    linarith
  set α : ℝ := min (η / D) (1 / La) with hα
  have hα0 : 0 < α := lt_min (div_pos hη0 hD0) (one_div_pos.mpr hLa)
  have hαD : α * D ≤ η := by
    have h : α ≤ η / D := min_le_left _ _
    calc α * D ≤ η / D * D := mul_le_mul_of_nonneg_right h hD0.le
      _ = η := div_mul_cancel₀ η hD0.ne'
  have hαLa : α * La ≤ 1 := by
    have h : α ≤ 1 / La := min_le_right _ _
    calc α * La ≤ 1 / La * La := mul_le_mul_of_nonneg_right h hLa.le
      _ = 1 := one_div_mul_cancel hLa.ne'
  have hα1 : α ≤ 1 := by
    have h : α ≤ η / D := min_le_left _ _
    have : η / D ≤ η := div_le_self hη0.le hD1
    linarith
  have hKG : 2 * Real.sqrt 3 * K ≤ G := by
    have hsqrtD : Real.sqrt D = Real.sqrt Cd * G := by
      rw [hD, Real.sqrt_mul (by linarith), Real.sqrt_sq hG0]
    have hK2 : K ^ 2 = Cl ^ 2 * (Real.sqrt Cd * G) := by
      rw [hK, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), hsqrtD]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (2 * Real.sqrt 3 * K) ^ 2 = G ^ 2 := by
      rw [mul_pow, mul_pow, h3, hK2, hG]
      ring
    have h0 : 0 ≤ 2 * Real.sqrt 3 * K := by positivity
    calc 2 * Real.sqrt 3 * K = Real.sqrt ((2 * Real.sqrt 3 * K) ^ 2) := (Real.sqrt_sq h0).symm
      _ = Real.sqrt (G ^ 2) := by rw [hsq]
      _ ≤ G := (Real.sqrt_sq hG0).le
  have hsqrt3 : Real.sqrt 3 ≤ G := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  refine ⟨G, α, η, hsqrt3, hα0, hα1, hη0.le, hη1, ?_⟩
  intro E F _ _ _ _ _ _ b hb hE hF n U V hU hV hU' hV' hUV
  obtain ⟨Ω₁, _, _, aF, dE, P₁, Q₁, hd⟩ := hdataG E F b hb hE hF n U V hU hV hU' hV' hUV
  exact Sim.simConclusion_of_simData hb hE hF hU hV hUV hd
    (fun S hS => hlift.liftProperty_piLp S hD1 hS) hα0 hαD hαLa hη0.le hK0 hηK.le hKG hsqrt3

end NormAttainment.Nuclear
