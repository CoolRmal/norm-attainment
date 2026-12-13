module

public import NormAttainment.Nuclear.Sim.Basic
public import NormAttainment.Nuclear.Sim.PushAux.Trace

/-!
# The tensor identity (blueprint §4.5, "Tensor identity")

`sum_bilin_single_eq` (leaf): for a bilinear form `β` on `ℝ^Ω` that vanishes on `Q × ·` and on
`· × P`, where `ℝ^Ω = span ξ ⊕ P ⊕ Q` orthogonally and `⟨ξᵢ, ξⱼ⟩ = c δᵢⱼ`,
`c ∑_ω β(δ_ω, δ_ω) = ∑ᵢ β(ξᵢ, ξᵢ)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Sim

/-- **Trace identity** behind `𝔼 p ⊗ q = α² ∑ Ueᵢ ⊗ Veᵢ` (blueprint §4.5).

*Proof.* `∑_ω β(δ_ω, δ_ω)` is the trace of `β` for the inner product `∑_ω f(ω) g(ω)`, which is
the same in every orthonormal basis (`β(f, f) = ∑_{k,l} ⟨f, h_k⟩⟨f, h_l⟩ β(h_k, h_l)` and
Parseval). Take the basis `ξᵢ/√c`, followed by orthonormal bases of `P` and of `Q`: the
`P`-terms vanish by `hβP`, the `Q`-terms by `hβQ`, leaving `∑ᵢ β(ξᵢ, ξᵢ)/c`. (When `n = 0`,
`c` is any nonzero number and both sides vanish.) -/
theorem sum_bilin_single_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (β : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ) (ξ : Fin n → Ω → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hξ : ∀ i j, ∑ ω, ξ i ω * ξ j ω = if i = j then c else 0) {P Q : Submodule ℝ (Ω → ℝ)}
    (hP : Orth (Submodule.span ℝ (Set.range ξ)) P) (hQ : Orth (Submodule.span ℝ (Set.range ξ)) Q)
    (hPQ : Orth P Q) (hspan : Submodule.span ℝ (Set.range ξ) ⊔ P ⊔ Q = ⊤)
    (hβQ : ∀ s ∈ Q, ∀ g, β s g = 0) (hβP : ∀ f, ∀ t ∈ P, β f t = 0) :
    c * ∑ ω, β (Pi.single ω 1) (Pi.single ω 1) = ∑ i, β (ξ i) (ξ i) := by
  set H := Submodule.span ℝ (Set.range ξ) with hH
  -- decompose every point mass along `H ⊕ P ⊕ Q`
  have hdec : ∀ ω : Ω, ∃ x ∈ H, ∃ y ∈ P, ∃ z ∈ Q, x + y + z = Pi.single ω 1 := by
    intro ω
    have hmem : (Pi.single ω 1 : Ω → ℝ) ∈ H ⊔ P ⊔ Q := hspan ▸ Submodule.mem_top
    obtain ⟨xy, hxy, z, hz, hsum⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hxy
    exact ⟨x, hx, y, hy, z, hz, hsum⟩
  choose h hh p hp q hq hdec using hdec
  -- the three components are symmetric kernels
  have hhs : ∀ ω a, h ω a = h a ω := PushAux.kernel_symm hP hQ hh hp hq hdec
  have hps : ∀ ω a, p ω a = p a ω := PushAux.kernel_symm (PushAux.orth_symm hP) hPQ hp hh hq
    fun ω => by rw [← hdec ω]; abel
  have hqs : ∀ ω a, q ω a = q a ω :=
    PushAux.kernel_symm (PushAux.orth_symm hQ) (PushAux.orth_symm hPQ) hq hh hp
      fun ω => by rw [← hdec ω]; abel
  -- the diagonal sum only sees the `H`-components
  have hdiag : ∑ ω, β (Pi.single ω 1) (Pi.single ω 1) = ∑ ω, β (h ω) (h ω) := by
    have e1 : ∀ ω, β (Pi.single ω 1) (Pi.single ω 1) =
        β (h ω) (h ω) + β (h ω) (q ω) + β (p ω) (h ω) + β (p ω) (q ω) := by
      intro ω
      rw [← hdec ω]
      simp only [map_add, LinearMap.add_apply, hβQ _ (hq ω), hβP _ _ (hp ω)]
      ring
    rw [Finset.sum_congr rfl fun ω _ => e1 ω]
    simp only [Finset.sum_add_distrib]
    rw [PushAux.sum_bilin_eq_zero hQ β hh hq hhs hqs,
      PushAux.sum_bilin_eq_zero (PushAux.orth_symm hP) β hp hh hps hhs,
      PushAux.sum_bilin_eq_zero hPQ β hp hq hps hqs]
    ring
  -- the coefficients of the `H`-components: `h ω = ∑ᵢ (ξᵢ(ω) / c) ξᵢ`
  choose a ha using fun ω => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hh ω)
  have hca : ∀ ω j, c * a ω j = ξ j ω := by
    intro ω j
    have h1 : ∑ x, h ω x * ξ j x = c * a ω j := by
      rw [← ha ω]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hξ, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have h2 : ∑ x, h ω x * ξ j x = ξ j ω := by
      have hξj : ξ j ∈ H := Submodule.subset_span ⟨j, rfl⟩
      have e := PushAux.sum_single_mul (ξ j) ω
      rw [← hdec ω] at e
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at e
      rw [PushAux.orth_symm hP _ (hp ω) _ hξj, PushAux.orth_symm hQ _ (hq ω) _ hξj] at e
      linarith
    rw [← h1, h2]
  have hgram : ∀ i j, c * ∑ ω, a ω i * a ω j = if i = j then 1 else 0 := by
    intro i j
    have : ∀ ω, a ω i * a ω j = c⁻¹ * c⁻¹ * (ξ i ω * ξ j ω) := fun ω => by
      rw [← hca ω i, ← hca ω j]
      field_simp
    simp only [this, ← Finset.mul_sum, hξ]
    split_ifs
    · field_simp
    · simp
  -- the `H`-part of the trace
  calc c * ∑ ω, β (Pi.single ω 1) (Pi.single ω 1) = c * ∑ ω, β (h ω) (h ω) := by rw [hdiag]
    _ = c * ∑ ω, ∑ i, ∑ j, a ω i * a ω j * β (ξ i) (ξ j) := by
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← ha ω]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (c * ∑ ω, a ω i * a ω j) * β (ξ i) (ξ j) := by
        rw [Finset.mul_sum]
        calc ∑ ω, c * ∑ i, ∑ j, a ω i * a ω j * β (ξ i) (ξ j)
            = ∑ ω, ∑ i, ∑ j, c * (a ω i * a ω j) * β (ξ i) (ξ j) := by
              simp only [Finset.mul_sum, mul_assoc]
          _ = ∑ i, ∑ ω, ∑ j, c * (a ω i * a ω j) * β (ξ i) (ξ j) := Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ ω, c * (a ω i * a ω j) * β (ξ i) (ξ j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, β (ξ i) (ξ i) := by simp [hgram]

end NormAttainment.Nuclear.Sim
