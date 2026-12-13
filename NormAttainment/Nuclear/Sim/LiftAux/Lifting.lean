module

public import NormAttainment.Nuclear.Sim.Kahane
public import NormAttainment.Nuclear.Sim.LiftAux.Multiplier

/-!
# Lemma `lift` (blueprint §3.2): the lifting estimate

`liftProperty_of_euclidean`: if `S ⊆ B` (`B` finite-dimensional) carries a Euclidean norm
`|s| = ‖T s‖` with `‖s‖ ≤ |s| ≤ D ‖s‖` and `D ≥ 1`, then `LiftProperty S (15 D^{1/4})`.

*Proof.* Let `r = D^{1/4}` and `t = 1/(2r)`, so `0 < 2t ≤ 1` and `(2t)⁴ D = 1`. Let
`σ(ε) = ∑ εᵢ zᵢ`. Since `S` is finite-dimensional, hence closed, and `B` is proper, there are
`s(ε) ∈ S` with `‖σ(ε) - s(ε)‖ = dist(σ(ε), S)`. Put `cᵢ = 𝔼[εᵢ s] ∈ S` (the first Walsh
coefficients of `s`, computed in `S`) and take the lifts `lᵢ = zᵢ - cᵢ`. Let

* `f = σ - s` (so `‖f(ε)‖ = dist(σ(ε), S)`),
* `g = ∑ εᵢ lᵢ`, the first-level function whose `L₁(B)` norm is `Rad_B(l)`,
* `k = ∑ εᵢ cᵢ - s`, an `S`-valued function with no first-level part, and `f = g + k`.

Let `Q = mult (qm t)` (file `Multiplier.lean`). It fixes `g`, so `g = Q f - Q k`. Moreover
`‖Q‖_{L₂(B)} ≤ 3/(2t) = 3r`, and, using the Euclidean norm on `S` and Parseval in `H`,
`l2 (Q k) ≤ l2 (T (Q k)) = l2 (Q (T k)) ≤ (2t)⁴/3 · l2 (T k) ≤ (2t)⁴ D/3 · l2 k = l2 k / 3`,
because `T k` has no first-level part and `|qm t j| ≤ (2t)⁴/3` for `j ≠ 1`. With
`l2 k = l2 (f - g) ≤ l2 f + l2 g` this gives `l2 g ≤ 3r l2 f + (l2 f + l2 g)/3`, i.e.
`l2 g ≤ (9r + 1)/2 · l2 f ≤ 5r l2 f`. Finally `Rad_B(l) = 𝔼 ‖g‖ ≤ l2 g`, and Kahane's inequality
in `B/S` (`sqrt_avg_norm_sq_le`, constant `3`) gives `l2 f ≤ 3 𝔼 dist(σ, S)`, since the quotient
norm of `∑ εᵢ [zᵢ]` is `dist(σ, S)`. Hence `Rad_B(l) ≤ 15 r 𝔼 dist(σ, S)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.LiftAux

/-- The quotient norm of a sign sum is the distance of the lifted sign sum to `S`. -/
theorem norm_sum_mkQ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (S : Submodule ℝ B)
    {n : ℕ} (z : Fin n → B) (ε : Fin n → Bool) :
    ‖∑ i, rad i ε • S.mkQ (z i)‖ = Metric.infDist (∑ i, rad i ε • z i) (S : Set B) := by
  have h : ∑ i, rad i ε • S.mkQ (z i) = S.mkQ (∑ i, rad i ε • z i) := by
    simp [map_sum, map_smul]
  rw [h]
  exact QuotientAddGroup.norm_mk (S := S.toAddSubgroup) _

/-- **Lemma `lift`** with `K(D) = 15 D^{1/4}`. -/
theorem liftProperty_of_euclidean {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (S : Submodule ℝ B) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : S →ₗ[ℝ] H) {D : ℝ} (hD : 1 ≤ D)
    (hT : ∀ s : S, ‖(s : B)‖ ≤ ‖T s‖ ∧ ‖T s‖ ≤ D * ‖(s : B)‖) :
    LiftProperty S (15 * Real.sqrt (Real.sqrt D)) := by
  intro n z
  -- the scale `t = D^{-1/4}/2`, through `r = D^{1/4} = √√D`
  set r : ℝ := Real.sqrt (Real.sqrt D)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hD)
  have hr0 : 0 < r := by linarith
  have hr4 : r ^ 4 = D := by
    have h1 : r ^ 2 = Real.sqrt D := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by linarith)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = D := by rw [h1, h2]
  set t : ℝ := 1 / (2 * r) with ht
  have ht0 : 0 < t := by positivity
  have h2t : 2 * t = 1 / r := by
    rw [ht]
    field_simp
  have ht1 : 2 * t ≤ 1 := by
    rw [h2t]
    exact (div_le_one hr0).mpr hr1
  have h2t4 : (2 * t) ^ 4 * D = 1 := by
    rw [h2t, div_pow, one_pow, ← hr4]
    field_simp
  have h3t : 3 / (2 * t) = 3 * r := by
    rw [h2t]
    field_simp
  -- points of `S` nearest to the sign sums
  have hSc : IsClosed (S : Set B) := S.isClosed_of_finiteDimensional
  have hmin : ∀ ε : Fin n → Bool, ∃ y ∈ (S : Set B),
      Metric.infDist (∑ i, rad i ε • z i) S = dist (∑ i, rad i ε • z i) y :=
    fun ε => hSc.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ _
  choose s hsS hs using hmin
  set sS : (Fin n → Bool) → S := fun ε => ⟨s ε, hsS ε⟩ with hsS_def
  set c : Fin n → S := fun i => walshCoeff sS {i}
  refine ⟨fun i => z i - (c i : B), fun i => ?_, ?_⟩
  · simp only [sub_sub_cancel_left]
    exact S.neg_mem (c i).2
  -- the functions of the proof
  set f : (Fin n → Bool) → B := fun ε => ∑ i, rad i ε • z i - s ε with hf
  set g : (Fin n → Bool) → B := fun ε => ∑ i, rad i ε • (z i - (c i : B)) with hg
  set k : (Fin n → Bool) → S := (fun ε => ∑ i, rad i ε • c i) - sS with hk
  have hfg : f = g + fun ε => S.subtype (k ε) := by
    funext ε
    simp only [hf, hg, hk, hsS_def, Pi.add_apply, Pi.sub_apply, Submodule.subtype_apply,
      Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  have hkc : ∀ i, walshCoeff k {i} = 0 := by
    intro i
    rw [hk, walshCoeff_sub, walshCoeff_levelOne_singleton]
    exact sub_self _
  -- `Q` fixes `g`
  have hQg : mult (qm t) g = g := mult_levelOne (qm_one ht0.ne') _
  have hQf : mult (qm t) f = g + mult (qm t) (fun ε => S.subtype (k ε)) := by
    rw [hfg, mult_add, hQg]
  -- `Q` is small on `k`
  have hTk : ∀ A : Finset (Fin n), walshCoeff (fun ε => T (k ε)) A ≠ 0 →
      |qm t A.card| ≤ (2 * t) ^ 4 / 3 := by
    intro A hA
    refine abs_qm_le ht0 ht1 fun h1 => hA ?_
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [walshCoeff_comp, hkc, map_zero]
  have hQk : l2 (mult (qm t) (fun ε => S.subtype (k ε))) ≤
      1 / 3 * l2 (fun ε => S.subtype (k ε)) := by
    rw [mult_comp]
    calc l2 (fun ε => S.subtype (mult (qm t) k ε)) ≤ l2 (fun ε => T (mult (qm t) k ε)) :=
          l2_le fun ε => (hT _).1
      _ = l2 (mult (qm t) (fun ε => T (k ε))) := by rw [mult_comp]
      _ ≤ (2 * t) ^ 4 / 3 * l2 (fun ε => T (k ε)) := l2_mult_le _ (by positivity) _ hTk
      _ ≤ (2 * t) ^ 4 / 3 * (D * l2 (fun ε => S.subtype (k ε))) :=
          mul_le_mul_of_nonneg_left (l2_le_mul (by linarith) fun ε => (hT _).2) (by positivity)
      _ = 1 / 3 * l2 (fun ε => S.subtype (k ε)) := by
          linear_combination (l2 (fun ε => S.subtype (k ε)) / 3) * h2t4
  -- `Q` is bounded
  have hQf' : l2 (mult (qm t) f) ≤ 3 * r * l2 f := by
    have h := l2_mult_qm_le ht0 ht1 f
    rwa [h3t] at h
  -- the `L₂` estimate for `g`
  have hg_eq : g = mult (qm t) f - mult (qm t) (fun ε => S.subtype (k ε)) := by
    rw [hQf, add_sub_cancel_right]
  have hk_eq : (fun ε => S.subtype (k ε)) = f - g := by
    rw [hfg, add_sub_cancel_left]
  have hgl2 : l2 g ≤ 5 * r * l2 f := by
    have h1 : l2 g ≤ 3 * r * l2 f + 1 / 3 * l2 (fun ε => S.subtype (k ε)) := by
      calc l2 g = l2 (mult (qm t) f - mult (qm t) (fun ε => S.subtype (k ε))) := by
            rw [← hg_eq]
        _ ≤ _ := l2_sub_le _ _
        _ ≤ _ := add_le_add hQf' hQk
    have h2 : l2 (fun ε => S.subtype (k ε)) ≤ l2 f + l2 g := by
      rw [hk_eq]
      exact l2_sub_le _ _
    have h3 : 0 ≤ (r - 1) * l2 f := mul_nonneg (by linarith) (l2_nonneg f)
    nlinarith
  -- Kahane's inequality in `B/S`
  have hfnorm : ∀ ε, ‖f ε‖ = Metric.infDist (∑ i, rad i ε • z i) S := by
    intro ε
    rw [hs ε, dist_eq_norm]
  have hKahane : l2 f ≤
      3 * avg (fun ε : Fin n → Bool => Metric.infDist (∑ i, rad i ε • z i) (S : Set B)) := by
    have hK := sqrt_avg_norm_sq_le (X := B ⧸ S) (fun i => S.mkQ (z i))
    simp only [radNorm, norm_sum_mkQ] at hK
    simpa only [l2, hfnorm] using hK
  calc radNorm (fun i => z i - (c i : B)) ≤ l2 g := avg_norm_le_l2 g
    _ ≤ 5 * r * l2 f := hgl2
    _ ≤ 5 * r * (3 * avg (fun ε : Fin n → Bool =>
          Metric.infDist (∑ i, rad i ε • z i) (S : Set B))) :=
        mul_le_mul_of_nonneg_left hKahane (by positivity)
    _ = 15 * r * avg (fun ε : Fin n → Bool =>
          Metric.infDist (∑ i, rad i ε • z i) (S : Set B)) := by ring

end NormAttainment.Nuclear.Sim.LiftAux
