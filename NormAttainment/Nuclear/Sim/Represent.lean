module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.RegAux.Represent

/-!
# Realizing a tensor as `𝔼 m ⊗ l` (blueprint §4.5, "realize it as `𝔼 m ⊗ l`")

`exists_represent` (leaf): in finite dimensions, a weakly summable series plus a finite family
`∑ⱼ zⱼ ⊗ wⱼ + ∑ₖ z'ₖ ⊗ w'ₖ` of total cost `≤ C` equals `𝔼 m ⊗ l` on a finite uniform space with
`‖m‖, ‖l‖ ≤ (2(C + 1))^{1/2}`, tested against products of functionals.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Uniform realization of a tensor of small cost.**

*Proof.* Choose `J` so large that `∑_{j > J} ‖zⱼ‖‖wⱼ‖ ≤ δ`, and expand the tail in bases
`(eₐ)` of `Z` and `(f_b)` of `W` with dual bases `(eₐ*)`, `(f_b*)`:
`∑_{j > J} f(zⱼ) h(wⱼ) = ∑_{a,b} Tₐ_b f(eₐ) h(f_b)` with
`Tₐ_b = ∑_{j > J} eₐ*(zⱼ) f_b*(wⱼ)`, `|Tₐ_b| ≤ ‖eₐ*‖ ‖f_b*‖ δ`. For `δ` small the total cost of
the finite family (head, basis terms, `z'`) is `c ≤ C + 1`. Normalize each term to
`‖xₖ‖ = ‖yₖ‖ = cₖ^{1/2}`, choose rational probabilities `p'ₖ ≥ cₖ / (2c)` summing to `1`, and
put `m = xₖ / p'ₖ^{1/2}`, `l = yₖ / p'ₖ^{1/2}` on a block of size proportional to `p'ₖ`. Then
`𝔼 m ⊗ l = ∑ₖ xₖ ⊗ yₖ` and `‖m‖, ‖l‖ ≤ (2c)^{1/2}`. -/
theorem exists_represent {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (z : ℕ → Z) (w : ℕ → W) (hsum : Summable (fun j => ‖z j‖ * ‖w j‖)) {K : ℕ}
    (z' : Fin K → Z) (w' : Fin K → W) {C : ℝ}
    (hC : ∑' j, ‖z j‖ * ‖w j‖ + ∑ k, ‖z' k‖ * ‖w' k‖ ≤ C) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (m : Ω → Z) (l : Ω → W),
      (∀ ω, ‖m ω‖ ≤ Real.sqrt (2 * (C + 1)) ∧ ‖l ω‖ ≤ Real.sqrt (2 * (C + 1))) ∧
      ∀ (f : StrongDual ℝ Z) (h : StrongDual ℝ W),
        avg (fun ω => f (m ω) * h (l ω)) =
          ∑' j, f (z j) * h (w j) + ∑ k, f (z' k) * h (w' k) := by
  obtain ⟨ι, _, x, y, hcost, hid⟩ := RegAux.exists_finite_family z w hsum
  have hC0 : 0 ≤ C := (add_nonneg (tsum_nonneg fun j => by positivity)
    (Finset.sum_nonneg fun k _ => by positivity)).trans hC
  obtain ⟨Ω, _, _, m, l, hml, havg⟩ :=
    RegAux.exists_avg_eq_sum (Sum.elim x z') (Sum.elim y w') (C := C + 1) (by linarith) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith)
  refine ⟨Ω, inferInstance, inferInstance, m, l, hml, fun f h => ?_⟩
  rw [havg, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hid]

end NormAttainment.Nuclear.Sim
