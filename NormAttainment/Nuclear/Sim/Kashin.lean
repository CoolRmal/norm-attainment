module

public import NormAttainment.Nuclear.Sim.Kashin.OpNorm
public import NormAttainment.Nuclear.Sim.Kashin.Range
public import NormAttainment.Nuclear.Sim.Kashin.Kernel
public import NormAttainment.Nuclear.Sim.Kashin.KashinAux.Ortho

/-!
# A Kashin splitting relative to a subspace (the core of Lemma `split`, blueprint §4.4)

`exists_kashin` (leaf): for `N ≥ N₀(k)` and a subspace `W ⊆ ℝ^N` of dimension `≤ k`, the
orthogonal complement of `W` splits orthogonally into `L ⊕ L'` with
`dist_{L₁}(u, W) ≥ c ‖u‖_{L₂}` on both, for an absolute `c > 0`.

## Choice of route
The draft splits `W^⊥` into two Haar-random orthogonal halves; Mathlib has no Haar measure on
`O(N)`, and deterministic Kashin splittings with absolute constants are not known. We use a
Gaussian `N × m` matrix `Γ` (`m = ⌊N/4⌋`; product of `gaussianReal`, `Sim/Kashin/Gaussian.lean`)
and put `L' = W^⊥ ∩ ker Γᵀ` and `L = (W + L')^⊥`, which is the projection of `ran Γ` to
`W^⊥`. Only three probabilistic estimates are needed, each a union bound over volumetric nets
(`Sim/Kashin/Net.lean`), with no measurability of the bad events (outer measures):
* `exists_opNormLe`: `‖Γ‖ ≤ R √N` with probability `≥ 3/4` (Gaussian tail);
* `range_bad_le`: `dist_{L₁}(Γ y, W) ≥ c₁` for unit `y` (`Γ y` is standard Gaussian; small
  `ℓ₁` balls have Gaussian measure `≤ (C s)^N`);
* `kernel_bad_le`: no unit `u ∈ ker Γᵀ` is `L₁`-close to `W` (such `u` are near the
  low-entropy set `W + (sparse vectors)`; `Γᵀ u₀` has small-ball probability `(Cθ)ᵐ`).
Alternatives considered: Haar measure on `O(N)` or on the sphere via Gram–Schmidt or the polar
decomposition of a Gaussian matrix (needs equivariance and uniqueness of the law); random sign
matrices (only bounded-rate small-ball estimates); explicit constructions (none known with
absolute constants).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory

namespace NormAttainment.Nuclear.Sim

/-- **Kashin splitting relative to `W`** (normalized norms `l1Norm`, `l2Norm`).

*Proof.* Take `R` from `exists_opNormLe`, `c₁` from `range_bad_le R`, `c₂` from
`kernel_bad_le R (1/8)`, `N₀ ≥ 8` above the three thresholds, `m = ⌊N/4⌋` (so
`N/8 ≤ m ≤ N/4`) and `c = min(c₁/R, c₂)`. The three bad events have total probability `≤ 3/4`,
so some `Γ` avoids them. Put `L' = {u ⊥ W : Γᵀ u = 0}` and `L = (W + L')^⊥` (orthogonality for
`∑_ω f(ω) g(ω)`); then `W ⊕ L ⊕ L' = ℝ^Ω`. For `u ∈ L'` with `‖u‖_{L₂} = 1` (scaling) the kernel
event gives `‖u - w‖_{L₁} ≥ c₂`. Every `u ∈ L` is `Γ y - w_y` with `w_y ∈ W` (inside `W^⊥`,
`L'^⊥ ∩ W^⊥` is the projection of `ran Γ`), so for unit `y`:
`‖u - w‖_{L₁} = ‖Γ y - (w_y + w)‖_{L₁} ≥ c₁ ≥ (c₁/R) ‖Γ y‖_{L₂} ≥ (c₁/R) ‖u‖_{L₂}`. -/
theorem exists_kashin : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ N₀ : ℕ, ∀ (Ω : Type) [Fintype Ω],
    N₀ ≤ Fintype.card Ω → ∀ W : Submodule ℝ (Ω → ℝ), Module.finrank ℝ W ≤ k →
      ∃ L L' : Submodule ℝ (Ω → ℝ), Orth W L ∧ Orth W L' ∧ Orth L L' ∧ W ⊔ L ⊔ L' = ⊤ ∧
        (∀ u ∈ L, ∀ w ∈ W, c * l2Norm u ≤ l1Norm (u - w)) ∧
        (∀ u ∈ L', ∀ w ∈ W, c * l2Norm u ≤ l1Norm (u - w)) := by
  obtain ⟨R, hR, hOp⟩ := Kashin.exists_opNormLe
  obtain ⟨c₁, hc₁, hran⟩ := Kashin.range_bad_le hR
  obtain ⟨c₂, hc₂, hker⟩ := Kashin.kernel_bad_le hR (ρ := 1 / 8) (by norm_num)
  refine ⟨min (c₁ / R) c₂, lt_min (div_pos hc₁ hR) hc₂, fun k => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hran k
  obtain ⟨N₂, hN₂⟩ := hker k
  refine ⟨max (max N₁ N₂) 8, fun Ω _ hN W hW => ?_⟩
  set N := Fintype.card Ω with hNdef
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN8 : 8 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  have : Nonempty Ω := Fintype.card_pos_iff.1 hNpos
  set m := N / 4 with hmdef
  have hm4 : 4 * m ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hm8 : (1 / 8 : ℝ) * N ≤ m := by
    have h : N ≤ 8 * m := by omega
    have h' : (N : ℝ) ≤ 8 * m := by exact_mod_cast h
    linarith
  set E₁ : Set (Ω × Fin m → ℝ) := {Γ | Kashin.OpNormLe R Γ ∧ ∃ y : Fin m → ℝ, ∑ j, y j ^ 2 = 1 ∧
    ∃ w ∈ W, l1Norm (Kashin.gApply Γ y - w) < c₁} with hE₁
  set E₂ : Set (Ω × Fin m → ℝ) := {Γ | Kashin.OpNormLe R Γ ∧ ∃ u : Ω → ℝ, l2Norm u = 1 ∧
    Kashin.gApplyT Γ u = 0 ∧ ∃ w ∈ W, l1Norm (u - w) < c₂} with hE₂
  have h0 : Kashin.gaussMat Ω m {Γ | ¬ Kashin.OpNormLe R Γ} ≤ 1 / 4 := hOp Ω m hmN
  have h1 : Kashin.gaussMat Ω m E₁ ≤ 1 / 4 := hN₁ Ω hN1 m hm4 W hW
  have h2 : Kashin.gaussMat Ω m E₂ ≤ 1 / 4 := hN₂ Ω hN2 m hm8 W hW
  have : IsProbabilityMeasure (Kashin.gaussMat Ω m) := by
    unfold Kashin.gaussMat; infer_instance
  -- some `Γ` avoids the three bad events (they have total probability `≤ 3/4 < 1`)
  obtain ⟨Γ, hΓ0, hΓ1, hΓ2⟩ : ∃ Γ : Ω × Fin m → ℝ, Kashin.OpNormLe R Γ ∧ Γ ∉ E₁ ∧ Γ ∉ E₂ := by
    by_contra hcon
    have hsub : (Set.univ : Set (Ω × Fin m → ℝ)) ⊆ {Γ | ¬ Kashin.OpNormLe R Γ} ∪ E₁ ∪ E₂ := by
      intro Γ _
      by_cases hΓ : Kashin.OpNormLe R Γ
      · by_cases hΓ1 : Γ ∈ E₁
        · exact Or.inl (Or.inr hΓ1)
        · by_cases hΓ2 : Γ ∈ E₂
          · exact Or.inr hΓ2
          · exact absurd ⟨Γ, hΓ, hΓ1, hΓ2⟩ hcon
      · exact Or.inl (Or.inl hΓ)
    have h3 : (1 : ENNReal) ≤ 1 / 4 + 1 / 4 + 1 / 4 :=
      calc (1 : ENNReal) = Kashin.gaussMat Ω m Set.univ := measure_univ.symm
        _ ≤ Kashin.gaussMat Ω m ({Γ | ¬ Kashin.OpNormLe R Γ} ∪ E₁ ∪ E₂) := measure_mono hsub
        _ ≤ Kashin.gaussMat Ω m ({Γ | ¬ Kashin.OpNormLe R Γ} ∪ E₁) + Kashin.gaussMat Ω m E₂ := measure_union_le _ _
        _ ≤ Kashin.gaussMat Ω m {Γ | ¬ Kashin.OpNormLe R Γ} + Kashin.gaussMat Ω m E₁ + Kashin.gaussMat Ω m E₂ := by
            gcongr; exact measure_union_le _ _
        _ ≤ 1 / 4 + 1 / 4 + 1 / 4 := by gcongr
    have e : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [e, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
    norm_num at h3
  refine KashinAux.kashin_of_good hR hc₁ hc₂ hNpos W hΓ0 ?_ ?_
  · intro y hy w hw
    by_contra hlt
    exact hΓ1 ⟨hΓ0, y, hy, w, hw, lt_of_not_ge hlt⟩
  · intro u hu hΓu w hw
    by_contra hlt
    exact hΓ2 ⟨hΓ0, u, hu, hΓu, w, hw, lt_of_not_ge hlt⟩

end NormAttainment.Nuclear.Sim
