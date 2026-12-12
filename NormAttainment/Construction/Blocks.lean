module

public import NormAttainment.Construction.Estimates

/-!
# Selection, one block, and the signed sums (Sections 2.4 and 2.5 of the draft)

Statements of

* (low:select): `exists_select`;
* Lemma (low:one), the estimate (low:block) on one block: `norm_pair_block_le`;
* the induction (low:ind) for the signed sums of one record: `norm_pair_signedSum_le`.

The signed sum of a record `ρ` of root `L`, with subsets `H_m` of the blocks and signs, is
`u = ∑_m b_L m^{-1/2} ∑_{j ∈ H_m} ± x_{mj}` (`signedSum`); its density is
`R = (∑_m h_m / m)^{1/q}` (`signedDensity`, since `R_m^q = h_m / m`).
-/

@[expose] public section

noncomputable section

open Filter

namespace NormAttainment.Construction

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **(low:select)**: every sequence in the unit ball of `X` has a subsequence (`φ`) with the
following property. There are cuts `P(m) > τ_m + t₀ + m^{10}` (`m` a block label) such that
from any tail of the subsequence one can choose `m` terms in order satisfying the conclusion
`SelectCondition` of (low:select). -/
theorem exists_select (x : ℕ → Space 𝕜 S) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℕ → ℕ, ∀ m, IsBlockLabel S.t₀ m →
      tauN m + S.t₀ + m ^ 10 < P m ∧
      ∀ i₀ : ℕ, ∃ ψ : Fin m → ℕ, StrictMono ψ ∧ (∀ i, i₀ ≤ ψ i) ∧
        SelectCondition S m (P m) (fun i => x (φ (ψ i))) := by
  sorry

/-- **Lemma (low:one)**: if `x_1, …, x_m` in the unit ball have successive finite support
intervals and satisfy (low:select) with the cut `P > τ_m + t₀ + m^{10}`, then for every
`H ⊆ {1, …, m}` of size `h`, all signs and every atom `v` with `min I_v > P`,
`|v(m^{-1/2} ∑_{i ∈ H} ± x_i)| ≤ min {d_m (h/m)^{p_m}, 6 √(h/m)}` (low:block). -/
theorem norm_pair_block_le {m P : ℕ} (hm : IsBlockLabel S.t₀ m)
    (hP : tauN m + S.t₀ + m ^ 10 < P) (x : Fin m → ℕ →₀ 𝕜) (hx : ∀ i, ‖ι 𝕜 S (x i)‖ ≤ 1)
    (hs : SuccessiveSupports S x) (hsel : SelectCondition S m P fun i => ι 𝕜 S (x i))
    (H : Finset (Fin m)) (θ : Fin m → 𝕜) (hθ : ∀ i, θ i = 1 ∨ θ i = -1) {a : Atom 𝕜}
    (ha : a ∈ V 𝕜 S) (haI : P < a.I.lo) :
    ‖pair a.f ((((m : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) • ∑ i ∈ H, θ i • x i)‖ ≤
      min (dN m * ((H.card : ℝ) / m) ^ pN m) (6 * Real.sqrt ((H.card : ℝ) / m)) := by
  sorry

/-- The signed sum `u = ∑_m b_L m^{-1/2} ∑_{j ∈ H_m} θ_{mj} x_{mj}` of a record (`m` the label
of the block). -/
def signedSum (ρ : Record 𝕜) (H : ℕ → Finset ℕ) (θ : ℕ → ℕ → 𝕜) : ℕ →₀ 𝕜 :=
  ∑ k ∈ Finset.range ρ.root, (((bL ρ.root * (ρ.label S k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ)) : 𝕜) •
    ∑ j ∈ H k, θ k j • (ρ.entry k j).x

/-- The density `R = (∑_m R_m^q)^{1/q}`, `R_m = (h_m / m)^{1/q}`, of a signed sum. -/
def signedDensity (ρ : Record 𝕜) (H : ℕ → Finset ℕ) : ℝ :=
  (∑ k ∈ Finset.range ρ.root, ((H k).card : ℝ) / ρ.label S k) ^ (1 / qExp)

/-- **The induction (low:ind)**: fix a record `ρ` of root `L` valid over `V` whose vectors are
in the unit ball, satisfy (low:select) in each block (with the cuts `P` of `exists_select`) and
have entry intervals starting after `P(m)` in the block of label `m`. Then for all subsets
`H_m` and signs, every atom satisfies `|v(u)| ≤ B_0 R`, and `|v(u)| ≤ A_0 R` if
`min I_v > τ_L` or at most one block is used, where `A_0 = 100 b_L s_L` and
`B_0 = D_L^{1/25} A_0`. In particular `‖u‖ ≤ 1`. -/
theorem norm_pair_signedSum_le (P : ℕ → ℕ) (hP : ∀ m, tauN m + S.t₀ + m ^ 10 < P m)
    {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (hx : ∀ k < ρ.root, ∀ j < ρ.label S k, ‖ι 𝕜 S (ρ.entry k j).x‖ ≤ 1)
    (hsel : ∀ k < ρ.root, SelectCondition S (ρ.label S k) (P (ρ.label S k))
      fun j => ι 𝕜 S (ρ.entry k j).x)
    (hcut : ∀ k < ρ.root, ∀ j < ρ.label S k, P (ρ.label S k) < (ρ.entry k j).I.lo)
    (H : ℕ → Finset ℕ) (hH : ∀ k, H k ⊆ Finset.range (ρ.label S k)) (θ : ℕ → ℕ → 𝕜)
    (hθ : ∀ k j, θ k j = 1 ∨ θ k j = -1) {a : Atom 𝕜} (ha : a ∈ V 𝕜 S) :
    ‖pair a.f (signedSum S ρ H θ)‖ ≤
        DN ρ.root ^ (1 / 25 : ℝ) * (100 * bL ρ.root * sL ρ.root) * signedDensity S ρ H ∧
      (tauN ρ.root < a.I.lo ∨ ((Finset.range ρ.root).filter fun k => (H k).Nonempty).card ≤ 1 →
        ‖pair a.f (signedSum S ρ H θ)‖ ≤ 100 * bL ρ.root * sL ρ.root * signedDensity S ρ H) := by
  sorry

/-- The signed sums of (low:ind) lie in the unit ball: `B_0 L^{1/q} < 1` for root labels. -/
theorem norm_signedSum_le_one (P : ℕ → ℕ) (hP : ∀ m, tauN m + S.t₀ + m ^ 10 < P m)
    {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (hx : ∀ k < ρ.root, ∀ j < ρ.label S k, ‖ι 𝕜 S (ρ.entry k j).x‖ ≤ 1)
    (hsel : ∀ k < ρ.root, SelectCondition S (ρ.label S k) (P (ρ.label S k))
      fun j => ι 𝕜 S (ρ.entry k j).x)
    (hcut : ∀ k < ρ.root, ∀ j < ρ.label S k, P (ρ.label S k) < (ρ.entry k j).I.lo)
    (H : ℕ → Finset ℕ) (hH : ∀ k, H k ⊆ Finset.range (ρ.label S k)) (θ : ℕ → ℕ → 𝕜)
    (hθ : ∀ k j, θ k j = 1 ∨ θ k j = -1) :
    ‖ι 𝕜 S (signedSum S ρ H θ)‖ ≤ 1 := by
  sorry

end NormAttainment.Construction
