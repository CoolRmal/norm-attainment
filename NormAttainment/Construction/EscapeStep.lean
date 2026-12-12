module

public import NormAttainment.Construction.EscapeRem

/-!
# One step of the escape decomposition: the statement, and initial atoms

`StepApprox S u ε` is the conclusion of one step of the decomposition for a sequence of atoms `u`
(see the informal proof in `EscapeBasic`): `u_i` is, up to `ε` eventually, an element of `Y`
plus an escaping combination plus `c_* ∑_{l ∈ L} α_l u_l(i) + ∑_{c ∈ C} γ_c u_c(i)`, with fixed
coefficients and sequences of atoms `u_l`, `u_c` whose footprints lie in the footprint of `u_i`,
the `u_l(i)` with pairwise disjoint footprints. Here it is proved for sequences of initial atoms
(`exists_stepApprox_initial`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- An atom of `V` as an element of `V` (junk outside `V`). -/
def toV (a : Atom 𝕜) : ↥(V 𝕜 S) := by
  classical
  exact if h : a ∈ V 𝕜 S then ⟨a, h⟩ else ⟨coordAtom 𝕜 S 0, coordAtom_mem_V 0⟩

variable {S}

theorem toV_val {a : Atom 𝕜} (h : a ∈ V 𝕜 S) : (toV S a).1 = a := by
  classical
  unfold toV; simp only [h, ↓reduceDIte]

theorem atomEval_toV {a : Atom 𝕜} (h : a ∈ V 𝕜 S) : atomEval 𝕜 S (toV S a) = toDual 𝕜 S a.f := by
  rw [atomEval_eq_toDual, toV_val h]

variable (S)

/-- **One step of the decomposition** for the sequence of atoms `u`, with precision `ε`. -/
def StepApprox (u : ℕ → ↥(V 𝕜 S)) (ε : ℝ) : Prop :=
  ∃ y ∈ atomSpan S, ∃ E : ℕ → StrongDual 𝕜 (Space 𝕜 S), EscComb S E ∧
    ∃ (L : Finset ℕ) (C : Finset Triple) (α : ℕ → 𝕜) (γ : Triple → 𝕜)
      (ul : ℕ → ℕ → ↥(V 𝕜 S)) (uc : Triple → ℕ → ↥(V 𝕜 S)),
      ∑ l ∈ L, ‖α l‖ ^ qDual ≤ 1 ∧ ∑ c ∈ C, ‖γ c‖ ≤ remConst ∧
      ∀ᶠ i in atTop, (∀ l ∈ L, (ul l i).1.J ⊆ (u i).1.J) ∧
        (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ¬ (ul l i).1.J.Meets (ul l' i).1.J) ∧
        (∀ c ∈ C, (uc c i).1.J ⊆ (u i).1.J) ∧
        ‖atomEval 𝕜 S (u i) - y - E i - (((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • atomEval 𝕜 S (ul l i) +
          ∑ c ∈ C, γ c • atomEval 𝕜 S (uc c i))‖ ≤ ε

/-- A step without children: `u_i` is eventually within `ε` of `y + E_i`. -/
theorem stepApprox_of_approx {u : ℕ → ↥(V 𝕜 S)} {ε : ℝ} {y : StrongDual 𝕜 (Space 𝕜 S)}
    (hy : y ∈ atomSpan S) {E : ℕ → StrongDual 𝕜 (Space 𝕜 S)} (hE : EscComb S E)
    (h : ∀ᶠ i in atTop, ‖atomEval 𝕜 S (u i) - y - E i‖ ≤ ε) : StepApprox S u ε := by
  refine ⟨y, hy, E, hE, ∅, ∅, 0, 0, fun _ => u, fun _ => u, by simp, by simp [remConst_nonneg],
    h.mono fun i hi => ⟨by simp, by simp, by simp, ?_⟩⟩
  simpa using hi

/-- An atom whose assigned interval ends by `H` vanishes on the coordinates of levels after `H`. -/
theorem apply_eq_zero_of_hi_le {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) {H : ℕ} (hH : a.I.hi ≤ H) {j : ℕ}
    (hj : levelStart S.t₀ (H + 1) ≤ j) : a.f j = 0 := by
  refine (basic_of_mem_V S a ha).support_I fun hj' => ?_
  rw [LevelInterval.coords, Finset.mem_Ico] at hj'
  have := levelStart_mono S.t₀ (show a.I.hi + 1 ≤ H + 1 by omega)
  omega

/-- Initial atoms are zero or have an assigned interval of at most two levels. -/
theorem initial_f_eq_zero_or {a : Atom 𝕜} (ha : a ∈ initialAtoms 𝕜 S) :
    a.f = 0 ∨ a.I.hi ≤ a.I.lo + 1 := by
  rcases ha with ((⟨j, rfl⟩ | ⟨t, i, _, rfl⟩) | ⟨hf, _, _⟩)
  · exact Or.inr (Nat.le_succ _)
  · exact Or.inr le_rfl
  · exact Or.inl hf

/-- **One step for initial atoms**: a subsequence escapes, or converges in norm to an element of
`Y` (a bounded left endpoint bounds the support). -/
theorem exists_stepApprox_initial (u : ℕ → ↥(V 𝕜 S)) (hu : ∀ i, (u i).1 ∈ initialAtoms 𝕜 S)
    {ε : ℝ} (hε : 0 < ε) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StepApprox S (u ∘ ψ) ε := by
  obtain ⟨ψ₁, hψ₁, hB | hlim⟩ := exists_subseq_le_or_tendsto fun i => (u i).1.I.lo
  · obtain ⟨B, hB⟩ := hB
    have hsupp : ∀ i j, levelStart S.t₀ (B + 2) ≤ j → (u (ψ₁ i)).1.f j = 0 := by
      intro i j hj
      rcases initial_f_eq_zero_or S (hu (ψ₁ i)) with h | h
      · rw [h]; rfl
      · exact apply_eq_zero_of_hi_le S (u (ψ₁ i)).2 (show _ ≤ B + 1 by have := hB i; omega) hj
    obtain ⟨ψ₂, hψ₂, y, hy, hlim⟩ := exists_subseq_tendsto_atomEval hsupp
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, stepApprox_of_approx S hy EscComb.zero ?_⟩
    have := (Metric.tendsto_nhds.1 hlim) ε hε
    filter_upwards [this] with i hi
    rw [sub_zero, ← dist_eq_norm]
    exact hi.le
  · refine ⟨ψ₁, hψ₁, stepApprox_of_approx S (zero_mem _) (EscComb.atom hlim) ?_⟩
    exact Eventually.of_forall fun i => by simp [hε.le]

end Escape

end NormAttainment.Construction
