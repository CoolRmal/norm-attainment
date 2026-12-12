module

public import NormAttainment.Construction.Induction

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
        SelectCondition S m (P m) (fun i => x (φ (ψ i))) :=
  exists_select_of_norm_le_one S x hx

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
  obtain ⟨K, hK, hKs⟩ := hs
  exact norm_pair_block_le_of_succFamily hm hP
    ⟨fun i _ => hx i, fun i _ => hK i, fun i _ i' _ h => hKs i i' h⟩ hsel
    (fun i _ => by rcases hθ i with h | h <;> simp [h]) ha haI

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
  classical
  have hpr : Primal S P ρ θ :=
    { valid := hρ
      cutP := hP
      norm_x := hx
      sel := hsel
      cut := hcut
      norm_θ := fun k j => by rcases hθ k j with h | h <;> simp [h] }
  -- the primal entries used by the signed sum
  set s : Finset (ℕ × ℕ) := (Finset.range ρ.root).biUnion fun k => (H k).image (Prod.mk k)
    with hsdef
  have hmem : ∀ p, p ∈ s ↔ p.1 ∈ Finset.range ρ.root ∧ p.2 ∈ H p.1 := by
    intro p
    simp only [hsdef, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, j, hj, rfl⟩
      exact ⟨hk, hj⟩
    · rintro ⟨hk, hj⟩
      exact ⟨p.1, hk, p.2, hj, rfl⟩
  have hs : InRecord S ρ s := fun p hp => by
    obtain ⟨hk, hj⟩ := (hmem p).1 hp
    exact ⟨Finset.mem_range.1 hk, Finset.mem_range.1 (hH p.1 hj)⟩
  have heval : pair a.f (signedSum S ρ H θ) = evalOn S ρ θ a.f s := by
    unfold evalOn signedSum
    rw [Finset.sum_finset_product s (Finset.range ρ.root) H hmem, pair_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pair_smul_right, pair_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pair_smul_right, sgnCoef, mul_assoc]
  have hdens : signedDensity S ρ H = dens S ρ s := by
    unfold signedDensity dens mass
    rw [Finset.sum_finset_product s (Finset.range ρ.root) H hmem]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsingle : ((Finset.range ρ.root).filter fun k => (H k).Nonempty).card ≤ 1 →
      SingleBlock s := by
    intro h p hp p' hp'
    obtain ⟨hk, hj⟩ := (hmem p).1 hp
    obtain ⟨hk', hj'⟩ := (hmem p').1 hp'
    exact Finset.card_le_one.1 h p.1 (Finset.mem_filter.2 ⟨hk, p.2, hj⟩) p'.1
      (Finset.mem_filter.2 ⟨hk', p'.2, hj'⟩)
  have hI := hpr.indBound ha s hs
  rw [heval, hdens]
  exact ⟨hI.1, fun hcase => hI.2 (hcase.imp id hsingle)⟩

/-- `B_0 R ≤ 1` for the signed sums of (low:ind): `R ≤ L^{1/q}` (each `h_m ≤ m`), and
`B_0 L^{1/q} ≤ 100 L^{-921/10000} ≤ 1` since `D_L ≤ L^{1/100}` and `L ≥ D_L ≥ 10^{100}`. -/
theorem B0_mul_signedDensity_le_one {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (H : ℕ → Finset ℕ) (hH : ∀ k, H k ⊆ Finset.range (ρ.label S k)) :
    DN ρ.root ^ (1 / 25 : ℝ) * (100 * bL ρ.root * sL ρ.root) * signedDensity S ρ H ≤ 1 := by
  set L := ρ.root
  have hL : IsLabel S.t₀ L := hρ.isRoot.isLabel
  set x : ℝ := (L : ℝ) with hxdef
  have hx1 : (1 : ℝ) ≤ x := by
    rw [hxdef]; exact_mod_cast (le_trans (by norm_num) hL.two_le : 1 ≤ L)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hDL : DN L ≤ x ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hL.epsN_lt.le
  have hbig : (10 : ℝ) ^ (100 : ℝ) ≤ x := by
    have h1 : (10 : ℝ) ^ (100 : ℝ) ≤ DN L := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hL.DN_ge
    have h2 : x ^ (1 / 100 : ℝ) ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 100 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x)
    exact h1.trans (hDL.trans h2)
  -- the factors
  have h1 : DN L ^ (1 / 25 : ℝ) ≤ x ^ (1 / 2500 : ℝ) :=
    (Real.rpow_le_rpow (DN_pos L).le hDL (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hx0.le]; norm_num)
  have h2 : bL L ≤ x ^ (-(1 / 2) : ℝ) * x ^ (1 / 800 : ℝ) :=
    mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (DN_pos L).le hDL (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hx0.le]; norm_num)) (Real.rpow_nonneg hx0.le _)
  have h3 : sL L = x ^ (3 / 8 : ℝ) := rfl
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range L, ((H k).card : ℝ) / ρ.label S k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h4 : signedDensity S ρ H ≤ x ^ (1 / 32 : ℝ) := by
    have hle : ∑ k ∈ Finset.range L, ((H k).card : ℝ) / ρ.label S k ≤ x := by
      calc ∑ k ∈ Finset.range L, ((H k).card : ℝ) / ρ.label S k
          ≤ ∑ k ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
            div_le_one_of_le₀ (by
              have := Finset.card_le_card (hH k)
              rw [Finset.card_range] at this
              exact_mod_cast this) (Nat.cast_nonneg _)
        _ = x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Real.rpow_le_rpow hsum0 hle (by norm_num [qExp])
  have hR0 : 0 ≤ signedDensity S ρ H := Real.rpow_nonneg hsum0 _
  have hB0 : 0 ≤ 100 * bL L * sL L := mul_nonneg (mul_nonneg (by norm_num) (bL_nonneg L))
    (sL_nonneg L)
  calc DN L ^ (1 / 25 : ℝ) * (100 * bL L * sL L) * signedDensity S ρ H
      ≤ x ^ (1 / 2500 : ℝ) * (100 * (x ^ (-(1 / 2) : ℝ) * x ^ (1 / 800 : ℝ)) * x ^ (3 / 8 : ℝ)) *
          x ^ (1 / 32 : ℝ) := by
        refine mul_le_mul (mul_le_mul h1 ?_ hB0 (Real.rpow_nonneg hx0.le _)) h4 hR0
          (by positivity)
        rw [h3]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
          (Real.rpow_nonneg hx0.le _)
    _ = 100 * x ^ (-(921 / 10000) : ℝ) := by
        have e : ∀ a b : ℝ, x ^ (a + b) = x ^ a * x ^ b := fun a b => Real.rpow_add hx0 a b
        rw [show (-(921 / 10000) : ℝ) = 1 / 2500 + -(1 / 2) + 1 / 800 + 3 / 8 + 1 / 32 by
          norm_num, e, e, e, e]
        ring
    _ ≤ 1 := by
        have h100 : (100 : ℝ) ≤ x ^ (921 / 10000 : ℝ) :=
          calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (10 : ℝ) ^ ((100 : ℝ) * (921 / 10000)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((10 : ℝ) ^ (100 : ℝ)) ^ (921 / 10000 : ℝ) := Real.rpow_mul (by norm_num) _ _
            _ ≤ x ^ (921 / 10000 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hbig (by norm_num)
        rw [Real.rpow_neg hx0.le]
        have hpos : 0 < x ^ (921 / 10000 : ℝ) := Real.rpow_pos_of_pos hx0 _
        rw [← div_eq_mul_inv, div_le_one hpos]
        exact h100

/-- The signed sums of (low:ind) lie in the unit ball: `B_0 L^{1/q} < 1` for root labels. -/
theorem norm_signedSum_le_one (P : ℕ → ℕ) (hP : ∀ m, tauN m + S.t₀ + m ^ 10 < P m)
    {ρ : Record 𝕜} (hρ : ρ.Valid S (V 𝕜 S))
    (hx : ∀ k < ρ.root, ∀ j < ρ.label S k, ‖ι 𝕜 S (ρ.entry k j).x‖ ≤ 1)
    (hsel : ∀ k < ρ.root, SelectCondition S (ρ.label S k) (P (ρ.label S k))
      fun j => ι 𝕜 S (ρ.entry k j).x)
    (hcut : ∀ k < ρ.root, ∀ j < ρ.label S k, P (ρ.label S k) < (ρ.entry k j).I.lo)
    (H : ℕ → Finset ℕ) (hH : ∀ k, H k ⊆ Finset.range (ρ.label S k)) (θ : ℕ → ℕ → 𝕜)
    (hθ : ∀ k j, θ k j = 1 ∨ θ k j = -1) :
    ‖ι 𝕜 S (signedSum S ρ H θ)‖ ≤ 1 :=
  norm_ι_le zero_le_one fun _ ha =>
    (norm_pair_signedSum_le S P hP hρ hx hsel hcut H hH θ hθ ha).1.trans
      (B0_mul_signedDensity_le_one S hρ H hH)

end NormAttainment.Construction
