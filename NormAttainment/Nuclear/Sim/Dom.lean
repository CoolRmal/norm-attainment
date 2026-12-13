module

public import NormAttainment.Nuclear.Sim.Khintchine
public import NormAttainment.Nuclear.Mixed
public import NormAttainment.Nuclear.Sim.DomAux.Minimax
public import NormAttainment.Nuclear.Sim.DomAux.Step

/-!
# Lemma `dom` (blueprint §4.2, draft Lemma `dom`)

* `sum_norm_le_of_hasG` (leaf): if `g(P) ≤ G` then `∑ ‖A xᵢ‖ ≤ 8 G²` for contractions
  `A : P → ℓ₂ᵐ` and lists with `sup_{‖p‖ ≤ 1} ∑ |p(xᵢ)| ≤ 1`.
* `exists_dom` (leaf): a random element `Z` of `B_{P*}` is dominated by a random element `Z'` on
  a finite uniform space: `‖Z(x)‖_{L₂} ≤ 32 G² 𝔼|Z'(x)|`.

The helpers live in `Sim/DomAux/`: `Basic.lean` (averages, Cauchy–Schwarz, the operator
`l2Map` into a finite Hilbert space, weak `ℓ₁` lists, finite `1/2`-norming families),
`Step.lean` (the bootstrap step `M ≤ G L + (√3 / L) G M`) and `Minimax.lean` (separation and
replication of atoms).

Deviation from the draft: the minimax step separates, in `ℝ^{D₀}`, the open negative orthant
from the convex hull of all constraint vectors `(16 G² |d(x)| - ‖Z(x)‖_{L₂})_{d ∈ D₀}`, which
needs neither the reduction to finite lists of constraints nor compactness of the simplex; and
`8 G²` comes from the pointwise bound `|s| ≤ L + s² / L` instead of splitting at `|s| = L`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The bound `M ≤ 8G²`** in the proof of Lemma `dom`.

*Proof.* Let `M` be the supremum of `∑ᵢ ‖A xᵢ‖` over all such `A` (into `ℓ₂ᵐ`, any `m`) and
lists; it is finite, since `∑ ‖xᵢ‖ ≤ 2 ∑_d ∑ᵢ |d(xᵢ)|` for a finite `1/2`-norming family
(`DomAux.exists_sum_norm_le`). Choose `hᵢ` in the unit ball of `ℓ₂ᵐ` norming `A xᵢ`.
`hasRep_dual` applied to `A* : ℓ₂ᵐ → P*` gives `a` on the `m`-cube with `‖a(ε)‖ ≤ G` and
`∑ ‖A xᵢ‖ = 𝔼 ∑ᵢ a(ε)(xᵢ) ⟨ε, hᵢ⟩`. Bound `a s ≤ L |a| + |a| s² / L`: the first part
contributes `≤ G L`, and since `𝔼 ⟨ε, hᵢ⟩⁴ ≤ 3` (`avg_sum_mul_rad_pow_four_le`),
Cauchy–Schwarz bounds the second by `(√3/L) ∑ ‖a(·)(xᵢ)‖_{L₂} ≤ (√3/L) G M`, as
`x ↦ a(·)(x)/G` is a contraction into the finite Hilbert space `L₂(cube)`
(`DomAux.sum_norm_le_step`). Taking the supremum, `M ≤ G L + (√3/L) G M`; with `L = 4G` and
`√3 ≤ 2`, `M ≤ 8 G²`. -/
theorem sum_norm_le_of_hasG {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {m k : ℕ}
    (A : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (hA : ‖A‖ ≤ 1) (x : Fin k → P)
    (hx : ∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) :
    ∑ i, ‖A (x i)‖ ≤ 8 * G ^ 2 := by
  set S : Set ℝ := {s | ∃ (m : ℕ) (A : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (k : ℕ) (x : Fin k → P),
    ‖A‖ ≤ 1 ∧ (∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ i, |p (x i)| ≤ 1) ∧ s = ∑ i, ‖A (x i)‖}
    with hS
  have hmem : ∑ i, ‖A (x i)‖ ∈ S := ⟨m, A, k, x, hA, hx, rfl⟩
  -- `M = sup S` is finite
  obtain ⟨C, hC⟩ := DomAux.exists_sum_norm_le (P := P)
  have hbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro s ⟨m', A', k', x', hA', hx', rfl⟩
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hC k' x' hx')
    calc ‖A' (x' i)‖ ≤ ‖A'‖ * ‖x' i‖ := A'.le_opNorm _
      _ ≤ 1 * ‖x' i‖ := mul_le_mul_of_nonneg_right hA' (norm_nonneg _)
      _ = ‖x' i‖ := one_mul _
  -- `M ≤ 4 G² + (√3 / 4) M`
  have hstep : ∀ s ∈ S, s ≤ 4 * G ^ 2 + Real.sqrt 3 / 4 * sSup S := by
    rintro s ⟨m', A', k', x', hA', hx', rfl⟩
    exact DomAux.sum_norm_le_step hG hP
      (fun m'' B k'' y hB hy => le_csSup hbdd ⟨m'', B, k'', y, hB, hy, rfl⟩) A' hA' x' hx'
  have hM := csSup_le ⟨_, hmem⟩ hstep
  have hle := le_csSup hbdd hmem
  have h0 : 0 ≤ ∑ i, ‖A (x i)‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  nlinarith [mul_le_mul_of_nonneg_right h3 (h0.trans hle)]

/-- **Lemma `dom`** (blueprint §4.2), for `Z` on a finite uniform space.

*Proof.* Apply `sum_norm_le_of_hasG` to `x ↦ Z(·)(x)`, a contraction into the finite Hilbert
space `L₂(Ω)` (`DomAux.l2Map`), rescaled (`DomAux.sum_le_of_weak`):
`∑ ‖Z(xᵢ)‖_{L₂} ≤ 8 G² sup_{‖p‖ ≤ 1} ∑ |p(xᵢ)|`. Fix a finite `1/2`-norming set `D₀` of the unit
ball of `P*` (`DomAux.exists_half_norming`); the supremum is at most twice the maximum over `D₀`
(choose the maximizing signs first, `DomAux.sum_abs_le_of_norming`). So every nonnegative
combination of the vectors `(16 G² |d(x)| - ‖Z(x)‖_{L₂})_{d ∈ D₀}` has a nonnegative coordinate
(the coefficients are absorbed into the `x`), and separation in `ℝ^{D₀}` (`DomAux.exists_weights`)
gives a probability `(p_d)_{d ∈ D₀}` with `‖Z(x)‖_{L₂} ≤ 16 G² ∑_d p_d |d(x)|` for all `x`.
Replace `p_d` by `⌈|D₀| p_d⌉ / N ≥ p_d / 2` (`N ≤ 2 |D₀|` the sum of the numerators) and replicate
atoms to get `Z'` uniform on a finite space (`DomAux.exists_replicate`), with the constant
`32 G²`. -/
theorem exists_dom {G : ℝ} (hG : 1 ≤ G) (hP : HasG P G) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → StrongDual ℝ P) (hZ : ∀ ω, ‖Z ω‖ ≤ 1) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Z' : Ω' → StrongDual ℝ P),
      (∀ ω', ‖Z' ω'‖ ≤ 1) ∧
      ∀ x, l2Norm (fun ω => Z ω x) ≤ 32 * G ^ 2 * l1Norm (fun ω' => Z' ω' x) := by
  classical
  -- `x ↦ Z(·)(x)` as a contraction into a finite Hilbert space
  set A := DomAux.l2Map Z with hAdef
  have hA : ‖A‖ ≤ 1 := DomAux.norm_l2Map_le zero_le_one hZ
  have hAx : ∀ x, ‖A x‖ = l2Norm (fun ω => Z ω x) := DomAux.norm_l2Map_apply Z
  have hG2 : 0 ≤ 8 * G ^ 2 := by positivity
  -- `∑ ‖Z(yⱼ)‖_{L₂} ≤ 8 G² c` for lists of weak `ℓ₁` norm `≤ c`
  have hweak : ∀ (β : Type) [Fintype β] (y : β → P) (c : ℝ), 0 ≤ c →
      (∀ p : StrongDual ℝ P, ‖p‖ ≤ 1 → ∑ j, |p (y j)| ≤ c) →
        ∑ j, ‖A (y j)‖ ≤ 8 * G ^ 2 * c := fun β _ y c hc hy =>
    DomAux.sum_le_of_weak (g := fun x => ‖A x‖)
      (fun t x ht => by rw [map_smul, norm_smul, Real.norm_of_nonneg ht]) hG2
      (fun k x hx => sum_norm_le_of_hasG hG hP A hA x hx) y hc hy
  -- a finite `1/2`-norming family
  obtain ⟨K, d, hd1, hd⟩ := DomAux.exists_half_norming (P := P)
  -- domination by the maximum over the family
  have hmax : ∀ (β : Type) [Fintype β] (y : β → P),
      ∃ k, ∑ j, ‖A (y j)‖ ≤ 16 * G ^ 2 * ∑ j, |d k (y j)| := by
    intro β _ y
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ
      (fun k => ∑ j, |d k (y j)|) Finset.univ_nonempty
    refine ⟨k₀, ?_⟩
    have h1 := hweak β y (2 * ∑ j, |d k₀ (y j)|) (by positivity) fun p hp =>
      DomAux.sum_abs_le_of_norming hd y (fun k => hk₀ k (Finset.mem_univ k)) hp
    linarith
  -- minimax: a probability `μ` on the family with `‖Z(x)‖_{L₂} ≤ 16 G² ∑ μ_k |d_k(x)|`
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := DomAux.exists_weights (α := P)
    (fun x k => 16 * G ^ 2 * |d k x| - ‖A x‖) (by
      intro β _ t a ht
      obtain ⟨k, hk⟩ := hmax β (fun j => t j • a j)
      refine ⟨k, ?_⟩
      have ht' : ∀ j, |t j| = t j := fun j => abs_of_nonneg (ht j)
      simp only [map_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, ht'] at hk
      have e : ∑ j, t j * (16 * G ^ 2 * |d k (a j)| - ‖A (a j)‖) =
          16 * G ^ 2 * ∑ j, t j * |d k (a j)| - ∑ j, t j * ‖A (a j)‖ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      linarith)
  -- rational probabilities, replicated atoms
  obtain ⟨Ω', hΩ'f, hΩ'n, Z', hZ'1, hZ'⟩ := DomAux.exists_replicate d hd1 μ hμ0 hμ1
  refine ⟨Ω', hΩ'f, hΩ'n, Z', hZ'1, fun x => ?_⟩
  have h1 := hμ x
  have e : ∑ k, μ k * (16 * G ^ 2 * |d k x| - ‖A x‖) =
      16 * G ^ 2 * ∑ k, μ k * |d k x| - ‖A x‖ := by
    rw [show ∑ k, μ k * (16 * G ^ 2 * |d k x| - ‖A x‖) =
        ∑ k, (16 * G ^ 2 * (μ k * |d k x|) - μ k * ‖A x‖) from
      Finset.sum_congr rfl fun k _ => by ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ1, one_mul]
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left (hZ' x) (by positivity : (0 : ℝ) ≤ 16 * G ^ 2)
  rw [← hAx]
  linarith

end NormAttainment.Nuclear.Sim
