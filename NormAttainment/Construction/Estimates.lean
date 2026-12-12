module

public import NormAttainment.Construction.Tests

/-!
# Basic estimates for the norm of `X` (Sections 2.2, 2.4, 2.7 of the draft)

Statements, in terms of the definitions of this development, of

* (low:q): `‖(v_l(x))_l‖_q ≤ c_*^{-1} ‖x‖` for atoms with strictly successive footprints
  (`sum_rpow_atomEval_le`), and the same for the functionals of entries with strictly
  successive entry intervals (`sum_rpow_entry_le`);
* (low:full): the full-record atom `b_L ∑_m m^{-1/2} ∑_j θ_{mj} d_{mj}` (`exists_atom_full`);
* (low:four): the three `ℓ_4` bounds by `‖x‖` (`sum_blockSup_pow_four_le`,
  `sum_weakSup_pow_four_le`, `sum_rootSup_pow_four_le`);
* (low:upper): `‖∑_{i ≤ k} x_i‖ ≤ 20 k^{3/4}` for successive finite vectors in the unit ball
  (`norm_sum_successive_le`);
* the pruning lemma of Section 2.7: a norming atom with footprint far to the right
  (`exists_atom_footprint_after`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **(low:q)**: for atoms `v_l` with strictly successive footprints and `x ∈ X`,
`(∑_l |v_l(x)|^q)^{1/q} ≤ c_*^{-1} ‖x‖` (finite-dimensional duality, density of the allowed
coefficients in `F₀`, and the group operation with assigned interval starting at `t₀`). -/
theorem sum_rpow_atomEval_le {s : Finset ℕ} (v : ℕ → ↥(V 𝕜 S))
    (hv : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (v l).1.J.Precedes (v l').1.J) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖atomEval 𝕜 S (v l) y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  sorry

/-- **(low:q) for entries**: the same bound for the functionals `d_l` of valid entries with
strictly successive entry intervals ("by convexity, selecting one constituent from each entry
with an optional phase and allowing zero"). -/
theorem sum_rpow_entry_le {s : Finset ℕ} (e : ℕ → Entry 𝕜)
    (he : ∀ l ∈ s, (e l).Valid S (V 𝕜 S))
    (hs : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (e l).I.Precedes (e l').I) (y : Space 𝕜 S) :
    (∑ l ∈ s, ‖toDual 𝕜 S (e l).d y‖ ^ qExp) ^ (1 / qExp) ≤ cStar⁻¹ * ‖y‖ := by
  sorry

/-- **(low:full)**: for a full record `ρ` of root `L` valid over `V` and any signs, the
functional `b_L ∑_m m^{-1/2} ∑_{j < m} θ_{mj} d_{mj}` (over the blocks, `m` the label of the
block) is an atom: the strong rule with `r = m` and coefficients `α_m = b_L / s_L`, since
`L^{3/4} b_L / s_L = L^{-1/8} D_L^{1/8} < 1`. -/
theorem exists_atom_full {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S)) (θ : ℕ → ℕ → 𝕜)
    (hθ : ∀ k j, θ k j = 1 ∨ θ k j = -1) :
    ∃ a ∈ V 𝕜 S, a.f = ((bL ρ.root : ℝ) : 𝕜) • ∑ k ∈ Finset.range ρ.root,
      (((ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) •
        ∑ j ∈ Finset.range (ρ.label S k), θ k j • (ρ.entry k j).d := by
  sorry

/-- **(low:four)**, first bound: `‖(P_n^A(x))_{n ∈ A}‖_4 ≤ ‖x‖` for every test family
(coefficient duality). -/
theorem sum_blockSup_pow_four_le {F : TestFamily 𝕜} (hF : F.Valid S) (y : Space 𝕜 S) :
    ∑ n ∈ F.A, F.blockSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:four)**, second bound: `‖(P_n^0(x))_n‖_4 ≤ ‖x‖` (data chosen independently at
finitely many labels, weak rule). -/
theorem sum_weakSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ n ∈ N, weakSup S n y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:four)**, third bound: `‖(R_K(x))_K‖_4 ≤ ‖x‖` (independence of finitely many roots
and injectivity of the code). -/
theorem sum_rootSup_pow_four_le (N : Finset ℕ) (y : Space 𝕜 S) :
    ∑ K ∈ N, rootSup S K y ^ 4 ≤ ‖y‖ ^ 4 := by
  sorry

/-- **(low:upper)**: for finite vectors `x_1, …, x_k` in the unit ball with successive support
intervals, `‖∑_i x_i‖ ≤ 20 k^{3/4}`. -/
theorem norm_sum_successive_le {k : ℕ} (x : Fin k → ℕ →₀ 𝕜) (hx : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hs : SuccessiveSupports S x) :
    ‖ι 𝕜 S (∑ i, x i)‖ ≤ 20 * (k : ℝ) ^ (3 / 4 : ℝ) := by
  sorry

/-- **Pruning (Section 2.7)**: if the finite vector `y` is supported after level `l + 2`, some
atom with footprint after `l` evaluates on `y` with modulus at least `‖y‖ / 2` (delete the
retained entries, respectively children, starting at or before `l`; the loss is at most
`C_0 ‖y‖`, respectively `c_* ‖y‖`). -/
theorem exists_atom_footprint_after {y : ℕ →₀ 𝕜} {l : ℕ}
    (hy : ∀ j ∈ y.support, l + 2 < lev S.t₀ j) :
    ∃ a ∈ V 𝕜 S, l < a.J.lo ∧ ‖ι 𝕜 S y‖ / 2 ≤ ‖pair a.f y‖ := by
  sorry

end NormAttainment.Construction
