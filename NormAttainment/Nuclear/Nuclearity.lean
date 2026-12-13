module

public import NormAttainment.Nuclear.Mixed
public import NormAttainment.Nuclear.Nuc.Blocks

/-!
# Nuclear expansions on successive Hilbert blocks

Blueprint `blueprint/Nuclear.md`, §7.2. For `S = B A` through `ℓ²`: the Schur property makes
`‖B (I - Pₙ)‖ → 0`; blocks `Dⱼ` with `∑ ‖B|_{Dⱼ}‖ ≤ 2 ‖B‖`; on each block Lemma `mixed`
(`Nuclear/Mixed.lean`) for `U = B|_{Dⱼ}` and `V = A*|_{Dⱼ}` gives a finite representation of
`B P_{Dⱼ} A` (take `β(z, φ) = f(z) φ(x)`, then separate points); enumerate all terms.

## Proof of `exists_nuclear_of_factor`

Put `K = L₁ L₂`. `exists_blocks` (`Nuc/Blocks.lean`, from the Schur property through
`tail_small`) gives `0 = n₀ ≤ n₁ ≤ ⋯ → ∞` such that `‖B g‖ ≤ 2⁻ʲ ‖B‖ ‖g‖` whenever `g`
vanishes on `[0, n_j)`. For the block `D_j = [n_j, n_{j+1})` let `U_j = blockU` (`eᵢ ↦ B e_{n_j+i}`,
`‖U_j‖ ≤ 2⁻ʲ ‖B‖`) and `V_j = blockV` (`eᵢ ↦ (x ↦ (A x)_{n_j+i})`, `‖V_j‖ ≤ ‖A‖`). Lemma `mixed`
(`exists_mixed` with `Z = X`, `W = X*`) gives `z^j_k ∈ X`, `w^j_k ∈ X*` with
`∑_k ‖z^j_k‖ ‖w^j_k‖ ≤ 4 K^{3/2} 2⁻ʲ ‖A‖ ‖B‖` and, testing with `f ∈ X*` and `h = ev_x`,
`∑_k f(z^j_k) w^j_k(x) = ∑ᵢ f(B e_{n_j+i}) (A x)_{n_j+i} = f(B P_{D_j} A x)`. The series
`∑_k w^j_k(x) z^j_k` converges absolutely, and functionals separate points, so it sums to
`B P_{D_j} A x`. All terms together form an absolutely summable family on `ℕ × ℕ` of cost
`≤ 4 K^{3/2} ‖A‖ ‖B‖ ∑_j 2⁻ʲ = 8 K^{3/2} ‖A‖ ‖B‖`; its row sums are `B P_{D_j} A x`, whose
partial sums `B (∑_{k < n_J} (A x)_k e_k)` tend to `B A x`. Flatten along `Nat.pairEquiv`.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace NormAttainment.Nuclear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Nuclearity** of operators factoring through `ℓ²` on a Schur space with (rep) for `X` and
`X*`. -/
theorem exists_nuclear_of_factor [CompleteSpace X] (hS : HasSchur ℝ X) {L₁ L₂ : ℝ}
    (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂) (hX : HasRep X L₁) (hD : HasRep (StrongDual ℝ X) L₂)
    (A : X →L[ℝ] lp (fun _ : ℕ => ℝ) 2) (B : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] X) :
    ∃ (f : ℕ → StrongDual ℝ X) (y : ℕ → X), IsNuclearRep f y (B.comp A) ∧
      ∑' j, ‖f j‖ * ‖y j‖ ≤ 8 * (L₁ * L₂) * Real.sqrt (L₁ * L₂) * ‖A‖ * ‖B‖ := by
  have hK1 : 1 ≤ L₁ * L₂ := one_le_mul_of_one_le_of_one_le h1 h2
  have hc0 : 0 ≤ 4 * (L₁ * L₂) * √(L₁ * L₂) := by
    have : 0 ≤ L₁ * L₂ := by linarith
    positivity
  obtain ⟨n, hn0, hnj, hmono, htail⟩ := exists_blocks hS B
  choose z w hzs hzc hzid using fun j => exists_mixed h1 h2 hX hD
    (blockU B (n j) (n (j + 1) - n j)) (blockV A (n j) (n (j + 1) - n j))
  -- costs of the blocks
  let C : ℕ × ℕ → ℝ := fun p => ‖z p.1 p.2‖ * ‖w p.1 p.2‖
  have hC0 : 0 ≤ C := fun p => by positivity
  have hcostj : ∀ j, ∑' k, C (j, k) ≤ 4 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ * (1 / 2) ^ j := by
    intro j
    calc ∑' k, C (j, k)
        ≤ 4 * (L₁ * L₂) * √(L₁ * L₂) * ‖blockU B (n j) (n (j + 1) - n j)‖ *
            ‖blockV A (n j) (n (j + 1) - n j)‖ := hzc j
      _ ≤ 4 * (L₁ * L₂) * √(L₁ * L₂) * ((1 / 2) ^ j * ‖B‖) * ‖A‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (norm_blockU_le B _ _ (by positivity) (htail j)) hc0)
            (norm_blockV_le A _ _) (norm_nonneg (blockV A (n j) (n (j + 1) - n j)))
            (mul_nonneg hc0 (by positivity))
      _ = 4 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ * (1 / 2) ^ j := by ring
  have hgeo : Summable fun j : ℕ =>
      4 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ * (1 / 2 : ℝ) ^ j :=
    summable_geometric_two.mul_left _
  have hCrow : Summable fun j => ∑' k, C (j, k) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun k => hC0 (j, k)) hcostj hgeo
  have hCs : Summable C := (summable_prod_of_nonneg hC0).2 ⟨fun j => hzs j, hCrow⟩
  have hCt : ∑' p, C p ≤ 8 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ := by
    rw [hCs.tsum_prod]
    calc ∑' j, ∑' k, C (j, k)
        ≤ ∑' j : ℕ, 4 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ * (1 / 2 : ℝ) ^ j :=
          hCrow.tsum_le_tsum hcostj hgeo
      _ = 4 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ * 2 := by
          rw [tsum_mul_left, tsum_geometric_two]
      _ = 8 * (L₁ * L₂) * √(L₁ * L₂) * ‖A‖ * ‖B‖ := by ring
  -- each block sums to `B P_{D_j} A x`
  have hbound : ∀ (x : X) (j k : ℕ), ‖(w j k) x • z j k‖ ≤ ‖x‖ * (‖z j k‖ * ‖w j k‖) := by
    intro x j k
    calc ‖(w j k) x • z j k‖ = ‖(w j k) x‖ * ‖z j k‖ := norm_smul _ _
      _ ≤ (‖w j k‖ * ‖x‖) * ‖z j k‖ :=
          mul_le_mul_of_nonneg_right ((w j k).le_opNorm x) (norm_nonneg _)
      _ = ‖x‖ * (‖z j k‖ * ‖w j k‖) := by ring
  have hrow : ∀ (x : X) (j : ℕ),
      HasSum (fun k => (w j k) x • z j k) (B (blockProj (n j) (n (j + 1)) (A x))) := by
    intro x j
    have hsum : Summable fun k => (w j k) x • z j k :=
      Summable.of_norm_bounded ((hzs j).mul_left ‖x‖) (hbound x j)
    have hid : ∀ f : StrongDual ℝ X, HasSum (fun k => f (z j k) * (w j k) x)
        (f (B (blockProj (n j) (n (j + 1)) (A x)))) := by
      intro f
      have := hzid j f (NormedSpace.inclusionInDoubleDual ℝ X x)
      simp only [NormedSpace.dual_def] at this
      rwa [sum_blockU_blockV, Nat.add_sub_of_le (hmono j)] at this
    convert hsum.hasSum using 1
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun f => ?_
    rw [f.map_tsum hsum]
    refine (hid f).tsum_eq.symm.trans (tsum_congr fun k => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  -- enumerate all terms
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun N => w (e N).1 (e N).2, fun N => z (e N).1 (e N).2, And.intro ?_ fun x => ?_, ?_⟩
  · exact ((e.summable_iff (f := C)).2 hCs).congr fun N => mul_comm _ _
  · let G : ℕ × ℕ → X := fun p => (w p.1 p.2) x • z p.1 p.2
    have hG : Summable G :=
      Summable.of_norm_bounded (hCs.mul_left ‖x‖) fun p => hbound x p.1 p.2
    have hfib := hG.hasSum.prod_fiberwise fun j => hrow x j
    have hlim : Tendsto (fun J => ∑ j ∈ range J, B (blockProj (n j) (n (j + 1)) (A x))) atTop
        (𝓝 (B (A x))) := by
      have heq : ∀ J, ∑ j ∈ range J, B (blockProj (n j) (n (j + 1)) (A x)) =
          B (∑ k ∈ range (n J), lp.single 2 k ((A x : ℕ → ℝ) k)) := fun J => by
        rw [← map_sum, sum_blockProj n hn0 hmono]
      simp_rw [heq]
      have hn : Tendsto n atTop atTop := tendsto_atTop_mono hnj tendsto_id
      exact (B.continuous.tendsto _).comp
        (((lp.hasSum_single (by norm_num) (A x)).tendsto_sum_nat).comp hn)
    have htot : ∑' p, G p = B (A x) := tendsto_nhds_unique hfib.tendsto_sum_nat hlim
    have hGs : HasSum G (B (A x)) := by
      rw [← htot]
      exact hG.hasSum
    exact (e.hasSum_iff (f := G)).2 hGs
  · calc ∑' N, ‖w (e N).1 (e N).2‖ * ‖z (e N).1 (e N).2‖ = ∑' p, C p := by
          rw [← e.tsum_eq C]
          exact tsum_congr fun N => mul_comm _ _
      _ ≤ _ := hCt

end NormAttainment.Nuclear
