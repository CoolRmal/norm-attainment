module

public import NormAttainment.Nuclear.Sim.Khintchine
public import NormAttainment.Nuclear.Mixed

/-!
# Lemma `dom` (blueprint §4.2, draft Lemma `dom`)

* `sum_norm_le_of_hasG` (leaf): if `g(P) ≤ G` then `∑ ‖A xᵢ‖ ≤ 8 G²` for contractions
  `A : P → ℓ₂ᵐ` and lists with `sup_{‖p‖ ≤ 1} ∑ |p(xᵢ)| ≤ 1`.
* `exists_dom` (leaf): a random element `Z` of `B_{P*}` is dominated by a random element `Z'` on
  a finite uniform space: `‖Z(x)‖_{L₂} ≤ 32 G² 𝔼|Z'(x)|`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The bound `M ≤ 8G²`** in the proof of Lemma `dom`.

*Proof.* Let `M` be the supremum of `∑ᵢ ‖A xᵢ‖` over all such `A` (into `ℓ₂ᵐ`, any `m`) and
lists; it is finite (expand in a basis of `P`). Choose `hᵢ` in the unit ball of `ℓ₂ᵐ` norming
`A xᵢ`. `hasRep_dual` applied to `A* : ℓ₂ᵐ → P*` gives `a` on the `m`-cube with
`‖a(ε)‖ ≤ G` and `∑ ‖A xᵢ‖ = 𝔼 ∑ᵢ a(ε)(xᵢ) ⟨ε, hᵢ⟩`. Split at `|⟨ε, hᵢ⟩| ≤ L`: that part
contributes `≤ G L`. On `|⟨ε, hᵢ⟩| > L` the variable has `L₂` norm `≤ √3 / L` (fourth moment
`≤ 3`, `avg_sum_mul_rad_pow_four_le`), so by Cauchy–Schwarz the rest is
`≤ (√3/L) ∑ ‖a(·)(xᵢ)‖_{L₂} ≤ (√3/L) G M`, since `x ↦ a(·)(x)/G` is a contraction into the
finite Hilbert space `L₂(cube)`. Taking the supremum, `M ≤ G L + (√3/L) G M`; with `L = 4G`,
`M ≤ 8 G²`. -/
theorem sum_norm_le_of_hasG {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {m k : ℕ}
    (A : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (hA : ‖A‖ ≤ 1) (x : Fin k → P)
    (hx : ∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) :
    ∑ i, ‖A (x i)‖ ≤ 8 * G ^ 2 := by
  sorry

/-- **Lemma `dom`** (blueprint §4.2), for `Z` on a finite uniform space.

*Proof.* Apply `sum_norm_le_of_hasG` to `x ↦ Z(·)(x)`, a contraction into the finite Hilbert
space `L₂(Ω)`: `∑ ‖Z(xᵢ)‖_{L₂} ≤ 8 G² sup_{‖p‖ ≤ 1} ∑ |p(xᵢ)|`. Fix a finite `1/2`-norming set
`D₀` of the unit ball of `P*`; the supremum is at most twice the maximum over `D₀` (choose the
maximizing signs first). A separation argument in `ℝ^m` (finite lists of constraints; a
nonnegative normal is absorbed into the `xᵢ`) and compactness of the simplex give a probability
`(p_d)_{d ∈ D₀}` with `‖Z(x)‖_{L₂} ≤ 16 G² ∑_d p_d |d(x)|` for all `x`. Replace `p_d` by rational
`p'_d ≥ p_d/2` and replicate atoms to get `Z'` uniform on a finite space, with the constant
`32 G²`. -/
theorem exists_dom {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → StrongDual ℝ P) (hZ : ∀ ω, ‖Z ω‖ ≤ 1) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Z' : Ω' → StrongDual ℝ P),
      (∀ ω', ‖Z' ω'‖ ≤ 1) ∧
      ∀ x, l2Norm (fun ω => Z ω x) ≤ 32 * G ^ 2 * l1Norm (fun ω' => Z' ω' x) := by
  sorry

end NormAttainment.Nuclear.Sim
