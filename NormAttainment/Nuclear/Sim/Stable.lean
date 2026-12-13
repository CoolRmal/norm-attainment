module

public import NormAttainment.Nuclear.Sim.Pushout
public import NormAttainment.Nuclear.Sim.PushAux.Avg

/-!
# Lemma `stable` (blueprint §3.3)

`Pushout.hasG` (leaf): `g(E') ≤ max(g(E), 2 g(B) K)` for a pushout along `u` with
`‖u|_S‖ ≤ η`, `η (1 + K) ≤ 1/2`, when lists of `B/S` lift with constant `K`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **Lemma `stable`** (blueprint §3.3; the draft uses `g(B) ≤ √3` for `B = L₁`).

*Proof.* Let `zᵢ = inl xᵢ + inr bᵢ` and `A : E' → ℓ₂ⁿ`. Lift `(bᵢ)` by `hS` to `lᵢ ∈ bᵢ + S`;
since `inr (lᵢ - bᵢ) = inl (u (lᵢ - bᵢ))`, `zᵢ = inl e'ᵢ + inr lᵢ` with
`e'ᵢ = xᵢ - u(lᵢ - bᵢ)`. For each `ε` choose `s(ε) ∈ S` with
`‖∑ εᵢ e'ᵢ - u s(ε)‖ + ‖∑ εᵢ lᵢ + s(ε)‖ ≤ ‖∑ εᵢ zᵢ‖ + δ` (quotient norm, `δ > 0` arbitrary).
With `a = 𝔼‖∑ εᵢ lᵢ + s‖` and `b₀ = 𝔼‖∑ εᵢ e'ᵢ - u s‖`, `a + b₀ ≤ Rad_{E'}(z) + δ`.
Since `dist(∑ εᵢ bᵢ, S) = dist(∑ εᵢ lᵢ, S) ≤ ‖∑ εᵢ lᵢ + s(ε)‖`, `Rad_B(l) ≤ K a`, hence
`𝔼‖s‖ ≤ (1 + K) a` and `Rad_E(e') ≤ b₀ + η (1 + K) a ≤ b₀ + a/2`. With `‖A ∘ inl‖`,
`‖A ∘ inr‖ ≤ ‖A‖`: `|∑ ⟨A zᵢ, eᵢ⟩| ≤ G ‖A‖ (b₀ + a/2) + GB ‖A‖ K a ≤ G ‖A‖ (a + b₀)`. -/
theorem Pushout.hasG {S : Submodule ℝ B} {u : B →ₗ[ℝ] E} {G GB K η : ℝ} (hE : HasG E G)
    (hB : HasG B GB) (hS : LiftProperty S K) (hu : ∀ s ∈ S, ‖u s‖ ≤ η * ‖s‖) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hηK : η * (1 + K) ≤ 1 / 2) (hGB : 0 ≤ GB) (hKG : 2 * GB * K ≤ G)
    (hG : 0 ≤ G) : HasG (Pushout S u) G := by
  intro n A z
  -- the contractive maps `inl`, `inr` composed with `A`
  let inlL : E →L[ℝ] Pushout S u := (Pushout.inl S u).mkContinuous 1 fun x => by
    simpa using Pushout.norm_inl_add_inr_le S u x 0
  let inrL : B →L[ℝ] Pushout S u := (Pushout.inr S u).mkContinuous 1 fun s => by
    simpa using Pushout.norm_inl_add_inr_le S u 0 s
  have hAl : ‖A.comp inlL‖ ≤ ‖A‖ := (A.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  have hAr : ‖A.comp inrL‖ ≤ ‖A‖ := (A.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  -- representatives `zᵢ = inl xᵢ + inr bᵢ`, lifts `lᵢ ∈ bᵢ + S`, and `zᵢ = inl e'ᵢ + inr lᵢ`
  choose x b hz using fun i => Pushout.exists_eq_inl_add_inr S u (z i)
  obtain ⟨l, hlS, hl⟩ := hS n b
  set e' : Fin n → E := fun i => x i - u (l i - b i) with he'
  have hz' : ∀ i, z i = Pushout.inl S u (e' i) + Pushout.inr S u (l i) := by
    intro i
    rw [hz i, he', map_sub, ← Pushout.inr_eq_inl_of_mem S u (hlS i), map_sub]
    abel
  have hsplit : ∑ i, A (z i) i = ∑ i, (A.comp inlL) (e' i) i + ∑ i, (A.comp inrL) (l i) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz' i, map_add]
    rfl
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  -- the estimate up to `δ`
  have key : ∀ δ > 0, |∑ i, A (z i) i| ≤ G * ‖A‖ * (radNorm z + δ) := by
    intro δ hδ
    choose X' Sv hrep hnear using fun ε : Fin n → Bool =>
      Pushout.exists_near S u (∑ i, rad i ε • z i) hδ
    have hsum : ∀ ε : Fin n → Bool, ∑ i, rad i ε • z i =
        Pushout.inl S u (∑ i, rad i ε • e' i) + Pushout.inr S u (∑ i, rad i ε • l i) := by
      intro ε
      simp only [hz', smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    have hrel : ∀ ε, Sv ε - ∑ i, rad i ε • l i ∈ S ∧
        X' ε = ∑ i, rad i ε • e' i - u (Sv ε - ∑ i, rad i ε • l i) := fun ε =>
      Pushout.eq_of_inl_add_inr_eq S u ((hsum ε).symm.trans (hrep ε))
    set a := avg (fun ε : Fin n → Bool => ‖Sv ε‖) with ha
    set b₀ := avg (fun ε : Fin n → Bool => ‖X' ε‖) with hb₀
    have hab : b₀ + a ≤ radNorm z + δ := by
      rw [hb₀, ha, ← PushAux.avg_add, radNorm, ← PushAux.avg_const (Ω := Fin n → Bool) δ,
        ← PushAux.avg_add]
      exact PushAux.avg_mono fun ε => (hnear ε).le
    have ha0 : 0 ≤ a := PushAux.avg_nonneg fun ε => norm_nonneg _
    -- `dist(∑ εᵢ bᵢ, S) ≤ ‖Sv ε‖`, hence `Rad_B(l) ≤ K a`
    have hdist : ∀ ε, Metric.infDist (∑ i, rad i ε • b i) (S : Set B) ≤ ‖Sv ε‖ := by
      intro ε
      have hmem : ∑ i, rad i ε • b i - Sv ε ∈ S := by
        have h2 : ∑ i, rad i ε • (l i - b i) ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hlS i)
        have : ∑ i, rad i ε • b i - Sv ε =
            -(Sv ε - ∑ i, rad i ε • l i) - ∑ i, rad i ε • (l i - b i) := by
          simp only [smul_sub, Finset.sum_sub_distrib]
          abel
        rw [this]
        exact S.sub_mem (S.neg_mem (hrel ε).1) h2
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      rw [dist_eq_norm, sub_sub_cancel]
    have hlK : radNorm l ≤ K * a :=
      hl.trans (mul_le_mul_of_nonneg_left (PushAux.avg_mono hdist) hK)
    -- `𝔼 ‖s‖ ≤ (1 + K) a` and `Rad_E(e') ≤ b₀ + a / 2`
    have hs : avg (fun ε => ‖Sv ε - ∑ i, rad i ε • l i‖) ≤ (1 + K) * a := by
      calc _ ≤ avg (fun ε => ‖Sv ε‖ + ‖∑ i, rad i ε • l i‖) :=
            PushAux.avg_mono fun ε => norm_sub_le _ _
        _ = a + radNorm l := PushAux.avg_add _ _
        _ ≤ (1 + K) * a := by linarith
    have he : radNorm e' ≤ b₀ + a / 2 := by
      calc radNorm e' ≤ avg (fun ε => ‖X' ε‖ + η * ‖Sv ε - ∑ i, rad i ε • l i‖) := by
            refine PushAux.avg_mono fun ε => ?_
            have : ∑ i, rad i ε • e' i = X' ε + u (Sv ε - ∑ i, rad i ε • l i) := by
              rw [(hrel ε).2]
              abel
            rw [this]
            exact (norm_add_le _ _).trans (add_le_add le_rfl (hu _ (hrel ε).1))
        _ = b₀ + η * avg (fun ε => ‖Sv ε - ∑ i, rad i ε • l i‖) := by
            rw [PushAux.avg_add, PushAux.avg_mul_left]
        _ ≤ b₀ + η * ((1 + K) * a) := by gcongr
        _ ≤ b₀ + a / 2 := by nlinarith
    have hGBK : GB * K ≤ G / 2 := by linarith
    calc |∑ i, A (z i) i|
        ≤ |∑ i, (A.comp inlL) (e' i) i| + |∑ i, (A.comp inrL) (l i) i| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ ≤ G * ‖A.comp inlL‖ * radNorm e' + GB * ‖A.comp inrL‖ * radNorm l :=
          add_le_add (hE n _ e') (hB n _ l)
      _ ≤ G * ‖A‖ * (b₀ + a / 2) + GB * ‖A‖ * (K * a) := by
          gcongr
          · exact PushAux.radNorm_nonneg _
          · exact PushAux.radNorm_nonneg _
      _ = G * ‖A‖ * (b₀ + a / 2) + GB * K * (‖A‖ * a) := by ring
      _ ≤ G * ‖A‖ * (b₀ + a / 2) + G / 2 * (‖A‖ * a) := by gcongr
      _ = G * ‖A‖ * (b₀ + a) := by ring
      _ ≤ G * ‖A‖ * (radNorm z + δ) := by gcongr
  -- let `δ → 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 ≤ G * ‖A‖ := mul_nonneg hG hA0
  have h := key (ε / (G * ‖A‖ + 1)) (by positivity)
  have h' : G * ‖A‖ * (ε / (G * ‖A‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end NormAttainment.Nuclear.Sim
