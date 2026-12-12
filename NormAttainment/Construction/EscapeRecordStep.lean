module

public import NormAttainment.Construction.EscapeRecord

/-!
# One step of the decomposition for record atoms

For a sequence of record atoms `u_i`, after extraction (masses as for group atoms, with exponent
`4/3`; then each of the finitely many head constituents `t ∈ headTriples N` is *classified*):

* the head constituents whose atoms escape go into the escaping part;
* those whose evaluations converge go into the finite-dimensional limit `y ∈ Y`;
* the remaining ones (bounded left endpoints, right endpoints tending to infinity) are the
  remainder children; for large `i` their intervals all contain one level `B`, so their total
  coefficient is at most `C₀` (`sum_norm_rCoef_le_of_meets`), and so is the sum of the limits;
* the middle has norm at most `δ^{3/4} ≤ ε/2`, the early tail at most `L_i^{-20} → 0`, and the
  late tail is one escaping atom.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- A sequence of constituents (coefficients `c_i`, atoms `a_i`) is *classified* if the
coefficients converge and the atoms escape, or their evaluations converge in `Y`, or their left
endpoints are bounded while their right endpoints tend to infinity. -/
def Classified (c : ℕ → 𝕜) (a : ℕ → ↥(V 𝕜 S)) : Prop :=
  (∃ cl : 𝕜, Tendsto c atTop (𝓝 cl)) ∧
    (Escaping S a ∨ (∃ y ∈ atomSpan S, Tendsto (fun i => atomEval 𝕜 S (a i)) atTop (𝓝 y)) ∨
      ∃ B : ℕ, (∀ i, (a i).1.I.lo ≤ B) ∧ Tendsto (fun i => (a i).1.I.hi) atTop atTop)

variable {S}

theorem Classified.comp {c : ℕ → 𝕜} {a : ℕ → ↥(V 𝕜 S)} (h : Classified S c a) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : Classified S (c ∘ ψ) (a ∘ ψ) := by
  obtain ⟨⟨cl, hcl⟩, h | ⟨y, hy, hlim⟩ | ⟨B, hB, hhi⟩⟩ := h
  · exact ⟨⟨cl, hcl.comp hψ.tendsto_atTop⟩, Or.inl (h.comp hψ.tendsto_atTop)⟩
  · exact ⟨⟨cl, hcl.comp hψ.tendsto_atTop⟩, Or.inr (Or.inl ⟨y, hy, hlim.comp hψ.tendsto_atTop⟩)⟩
  · exact ⟨⟨cl, hcl.comp hψ.tendsto_atTop⟩,
      Or.inr (Or.inr ⟨B, fun i => hB (ψ i), hhi.comp hψ.tendsto_atTop⟩)⟩

variable (S)

/-- Every bounded sequence of constituents has a classified subsequence. -/
theorem exists_subseq_classified (c : ℕ → 𝕜) (hc : ∀ i, ‖c i‖ ≤ 1) (a : ℕ → ↥(V 𝕜 S)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Classified S (c ∘ ψ) (a ∘ ψ) := by
  obtain ⟨cl, -, ψ₁, hψ₁, hcl⟩ := (isCompact_closedBall (0 : 𝕜) 1).tendsto_subseq
    (x := c) fun i => by rw [Metric.mem_closedBall, dist_zero_right]; exact hc i
  obtain ⟨ψ₂, hψ₂, hlo | hlo⟩ := exists_subseq_le_or_tendsto fun i => (a (ψ₁ i)).1.I.lo
  · obtain ⟨B, hB⟩ := hlo
    obtain ⟨ψ₃, hψ₃, hhi | hhi⟩ := exists_subseq_le_or_tendsto fun i => (a (ψ₁ (ψ₂ i))).1.I.hi
    · obtain ⟨H, hH⟩ := hhi
      obtain ⟨ψ₄, hψ₄, y, hy, hlim⟩ := exists_subseq_tendsto_atomEval
        (a := fun i => a (ψ₁ (ψ₂ (ψ₃ i)))) (N := levelStart S.t₀ (H + 1))
        fun i j hj => apply_eq_zero_of_hi_le S (a (ψ₁ (ψ₂ (ψ₃ i)))).2 (hH i) hj
      exact ⟨ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄, hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄)),
        ⟨cl, hcl.comp (hψ₂.comp (hψ₃.comp hψ₄)).tendsto_atTop⟩, Or.inr (Or.inl ⟨y, hy, hlim⟩)⟩
    · exact ⟨ψ₁ ∘ ψ₂ ∘ ψ₃, hψ₁.comp (hψ₂.comp hψ₃),
        ⟨cl, hcl.comp (hψ₂.comp hψ₃).tendsto_atTop⟩,
        Or.inr (Or.inr ⟨B, fun i => hB (ψ₃ i), hhi⟩)⟩
  · exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ⟨cl, hcl.comp hψ₂.tendsto_atTop⟩, Or.inl hlo⟩

/-- **One step for record atoms, along a good subsequence**: middle masses at most `δ` between
the head cut `N` and the labels `L_i = label (σ i)`, `σ_i → ∞`, and classified head
constituents. -/
theorem stepApprox_record_core (u : ℕ → ↥(V 𝕜 S)) (D : ℕ → RecordAtomData 𝕜)
    (hD : ∀ i, (D i).Valid S (V 𝕜 S)) (hf : ∀ i, (u i).1.f = (D i).f)
    (hadm : ∀ i, (D i).Admissible S (u i).1.I (u i).1.J) {N : ℕ} {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) {ε δ : ℝ} (hε : 0 < ε) (hδε : δ ^ (3 / 4 : ℝ) ≤ ε / 2)
    (hmass : ∀ i, ∑ n ∈ rMid (D i) N (label S.t₀ (σ i)), ‖(D i).α n‖ ^ (4 / 3 : ℝ) ≤ δ)
    (hcls : ∀ t ∈ headTriples N, Classified S (fun i => rCoef (D i) t)
      (fun i => rAtom S (D i) (u i).1.J t)) :
    StepApprox S u ε := by
  classical
  have hJ : ∀ i, S.t₀ ≤ (u i).1.J.lo := fun i => le_trans (hadm i).t₀_le (hadm i).J_sub.1
  set T := headTriples N with hT
  -- the three classes of head constituents
  obtain ⟨Tesc, Tfd, Tun, hesc_mem, hfd_mem, hun_mem, hsplit⟩ : ∃ Tesc Tfd Tun : Finset Triple,
      (∀ t ∈ Tesc, t ∈ T ∧ Escaping S fun i => rAtom S (D i) (u i).1.J t) ∧
      (∀ t ∈ Tfd, t ∈ T ∧ ∃ y ∈ atomSpan S,
        Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y)) ∧
      (∀ t ∈ Tun, t ∈ T ∧ (¬ Escaping S fun i => rAtom S (D i) (u i).1.J t) ∧
        ¬ ∃ y ∈ atomSpan S,
          Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y)) ∧
      ∀ F : Triple → StrongDual 𝕜 (Space 𝕜 S),
        ∑ t ∈ T, F t = ∑ t ∈ Tesc, F t + ∑ t ∈ Tfd, F t + ∑ t ∈ Tun, F t := by
    refine ⟨T.filter fun t => Escaping S fun i => rAtom S (D i) (u i).1.J t,
      (T.filter fun t => ¬ Escaping S fun i => rAtom S (D i) (u i).1.J t).filter fun t =>
        ∃ y ∈ atomSpan S,
          Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y),
      (T.filter fun t => ¬ Escaping S fun i => rAtom S (D i) (u i).1.J t).filter fun t =>
        ¬ ∃ y ∈ atomSpan S,
          Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y),
      fun t ht => Finset.mem_filter.1 ht, fun t ht => ?_, fun t ht => ?_, fun F => ?_⟩
    · obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      exact ⟨(Finset.mem_filter.1 ht1).1, ht2⟩
    · obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      exact ⟨(Finset.mem_filter.1 ht1).1, (Finset.mem_filter.1 ht1).2, ht2⟩
    · rw [← Finset.sum_filter_add_sum_filter_not T
        (fun t => Escaping S fun i => rAtom S (D i) (u i).1.J t), add_assoc,
        ← Finset.sum_filter_add_sum_filter_not
          (T.filter fun t => ¬ Escaping S fun i => rAtom S (D i) (u i).1.J t)
          (fun t => ∃ y ∈ atomSpan S,
            Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y))]
  -- limits of the coefficients, of the finite-dimensional parts, bounds of the unresolved ones
  have hcl : ∀ t, ∃ cl : 𝕜, t ∈ T → Tendsto (fun i => rCoef (D i) t) atTop (𝓝 cl) := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨cl, hcl⟩ := (hcls t ht).1
      exact ⟨cl, fun _ => hcl⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose cl hcl using hcl
  have hyl : ∀ t, ∃ y : StrongDual 𝕜 (Space 𝕜 S), t ∈ Tfd → y ∈ atomSpan S ∧
      Tendsto (fun i => atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) atTop (𝓝 y) := fun t => by
    by_cases ht : t ∈ Tfd
    · obtain ⟨y, hy, hlim⟩ := (hfd_mem t ht).2
      exact ⟨y, fun _ => ⟨hy, hlim⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose yl hyl using hyl
  have hBt : ∀ t, ∃ B : ℕ, t ∈ Tun → (∀ i, (rAtom S (D i) (u i).1.J t).1.I.lo ≤ B) ∧
      Tendsto (fun i => (rAtom S (D i) (u i).1.J t).1.I.hi) atTop atTop := fun t => by
    by_cases ht : t ∈ Tun
    · obtain ⟨htT, hnesc, hnfd⟩ := hun_mem t ht
      rcases (hcls t htT).2 with h | h | h
      · exact absurd h hnesc
      · exact absurd h hnfd
      · obtain ⟨B, hB⟩ := h
        exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Bt hBt using hBt
  -- the decomposition of the atoms
  choose w hw Mid Er hMid hEr hid using fun i =>
    record_decomp S (hD i) (hadm i) N (isLabel_label S.t₀ (σ i))
  have hwesc : Escaping S w :=
    tendsto_atTop_mono (fun i => (le_tauN_label S.t₀ (σ i)).trans_eq (hw i).symm) hσ
  refine ⟨∑ t ∈ Tfd, cl t • yl t,
    Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (hyl t ht).1,
    fun i => atomEval 𝕜 S (w i) + ∑ t ∈ Tesc, cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t),
    (EscComb.atom hwesc).add (EscComb.sum Tesc
      (E := fun t i => cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t))
      fun t ht => (EscComb.atom (hesc_mem t ht).2).const_smul (cl t)),
    ∅, Tun, 0, cl, fun _ => u, fun t i => rAtom S (D i) (u i).1.J t, by simp, ?_, ?_⟩
  · -- the unresolved coefficients
    have hev : ∀ᶠ i in atTop, ∀ t ∈ Tun, Tun.sup Bt ≤ (rAtom S (D i) (u i).1.J t).1.I.hi :=
      (Filter.eventually_all_finset Tun).2 fun t ht =>
        ((hBt t ht).2).eventually_ge_atTop (Tun.sup Bt)
    have hlim : Tendsto (fun i => ∑ t ∈ Tun, ‖rCoef (D i) t‖) atTop
        (𝓝 (∑ t ∈ Tun, ‖cl t‖)) :=
      tendsto_finsetSum _ fun t ht => (hcl t (hun_mem t ht).1).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [hev] with i hi
    refine sum_norm_rCoef_le_of_meets (hD i) (J := (u i).1.J) Tun (Tun.sup Bt) fun t ht _ => ?_
    rw [← rAtom_val (hD i) (hJ i) t]
    exact ⟨((hBt t ht).1 i).trans (Finset.le_sup ht), hi t ht⟩
  · -- the eventual estimates
    have hsmall : Tendsto (fun i => ∑ t ∈ T, ‖rCoef (D i) t - cl t‖ +
        ∑ t ∈ Tfd, ‖cl t‖ * ‖atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t‖ +
        ((label S.t₀ (σ i) : ℕ) : ℝ) ^ (-(20 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i => ∑ t ∈ T, ‖rCoef (D i) t - cl t‖) atTop (𝓝 0) := by
        have := tendsto_finsetSum T fun t ht => ((hcl t ht).sub_const (cl t)).norm
        simpa using this
      have h2 : Tendsto (fun i => ∑ t ∈ Tfd,
          ‖cl t‖ * ‖atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t‖) atTop (𝓝 0) := by
        have := tendsto_finsetSum Tfd fun t ht =>
          (((hyl t ht).2.sub_const (yl t)).norm.const_mul ‖cl t‖)
        simpa using this
      have h3 : Tendsto (fun i => ((label S.t₀ (σ i) : ℕ) : ℝ) ^ (-(20 : ℝ))) atTop (𝓝 0) := by
        have hL : Tendsto (fun i => ((label S.t₀ (σ i) : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (fun i => (label_strictMono S.t₀).id_le (σ i)) hσ)
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20)).comp hL
      simpa using (h1.add h2).add h3
    filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hε))] with i hi
    refine ⟨by simp, by simp, fun t _ => rAtom_J_sub (hD i) (hadm i) t, ?_⟩
    simp only [Finset.sum_empty, smul_zero, zero_add]
    have hu : atomEval 𝕜 S (u i) = ∑ t ∈ T, rCoef (D i) t •
        atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) + Mid i + Er i + atomEval 𝕜 S (w i) := by
      rw [atomEval_eq_toDual, hf i, hid i, toDual_head_eq (hD i) (hJ i) N]
    have hs := hsplit fun t => cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)
    have hdiff : ∑ t ∈ T, rCoef (D i) t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) -
        ∑ t ∈ T, cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) =
        ∑ t ∈ T, (rCoef (D i) t - cl t) • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => (dual_sub_smul S _ _ _).symm
    have hfd : ∑ t ∈ Tfd, cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) -
        ∑ t ∈ Tfd, cl t • yl t =
        ∑ t ∈ Tfd, cl t • (atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => (smul_sub _ _ _).symm
    have key : atomEval 𝕜 S (u i) - ∑ t ∈ Tfd, cl t • yl t -
        (atomEval 𝕜 S (w i) + ∑ t ∈ Tesc, cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)) -
        ∑ t ∈ Tun, cl t • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) =
        ∑ t ∈ T, (rCoef (D i) t - cl t) • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) +
          ∑ t ∈ Tfd, cl t • (atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t) + Mid i + Er i := by
      rw [← hdiff, ← hfd, hu, hs]
      abel
    have hA : ‖∑ t ∈ T, (rCoef (D i) t - cl t) • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)‖ ≤
        ∑ t ∈ T, ‖rCoef (D i) t - cl t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_atomEval_le _))
    have hB : ‖∑ t ∈ Tfd, cl t • (atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t)‖ ≤
        ∑ t ∈ Tfd, ‖cl t‖ * ‖atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => norm_smul _ _))
    have hM : ‖Mid i‖ ≤ ε / 2 :=
      (hMid i).trans ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) (hmass i) (by norm_num)).trans hδε)
    rw [key]
    calc _ ≤ ‖∑ t ∈ T, (rCoef (D i) t - cl t) • atomEval 𝕜 S (rAtom S (D i) (u i).1.J t)‖ +
          ‖∑ t ∈ Tfd, cl t • (atomEval 𝕜 S (rAtom S (D i) (u i).1.J t) - yl t)‖ +
          ‖Mid i‖ + ‖Er i‖ :=
          (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)
      _ ≤ ε := by linarith [hEr i]

/-- **One step for record atoms.** -/
theorem exists_stepApprox_record (u : ℕ → ↥(V 𝕜 S))
    (hu : ∀ i, (u i).1 ∈ recordAtoms S (V 𝕜 S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StepApprox S (u ∘ ψ) ε := by
  classical
  choose D hD hf hadm using hu
  set δ := (ε / 2) ^ (4 / 3 : ℝ) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) _
  have hδε : δ ^ (3 / 4 : ℝ) ≤ ε / 2 := by
    rw [hδdef, ← Real.rpow_mul (half_pos hε).le]
    norm_num
  -- small middle masses
  set μ : ℕ → ℕ → ℝ := fun i m =>
    ∑ n ∈ (D i).A with n ≤ label S.t₀ m, ‖(D i).α n‖ ^ (4 / 3 : ℝ) with hμ
  have hμ0 : ∀ i m, 0 ≤ μ i m := fun i m =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hμ1 : ∀ i m, μ i m ≤ 1 := fun i m =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _) (hD i).α_norm
  obtain ⟨ψ₁, hψ₁, m₀, σ, hσ, hσm, hmass⟩ := exists_subseq_mass hμ0 hμ1 hδ
  have hmid : ∀ i, ∑ n ∈ rMid (D (ψ₁ i)) (label S.t₀ m₀) (label S.t₀ (σ i)),
      ‖(D (ψ₁ i)).α n‖ ^ (4 / 3 : ℝ) ≤ δ := by
    intro i
    have hle : label S.t₀ m₀ ≤ label S.t₀ (σ i) := (label_strictMono S.t₀).monotone (hσm i)
    have hsplit : μ (ψ₁ i) (σ i) = μ (ψ₁ i) m₀ + ∑ n ∈ rMid (D (ψ₁ i)) (label S.t₀ m₀)
        (label S.t₀ (σ i)), ‖(D (ψ₁ i)).α n‖ ^ (4 / 3 : ℝ) := by
      simp only [hμ, rMid]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((D (ψ₁ i)).A.filter fun n => n ≤ label S.t₀ (σ i)) (fun n => n ≤ label S.t₀ m₀),
        Finset.filter_filter, Finset.filter_filter, Finset.filter_filter]
      congr 1
      · exact Finset.sum_congr (Finset.filter_congr fun n _ =>
          ⟨fun h => h.2, fun h => ⟨h.trans hle, h⟩⟩) fun _ _ => rfl
      · exact Finset.sum_congr (Finset.filter_congr fun n _ =>
          ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩) fun _ _ => rfl
    have := hmass i
    linarith
  -- classified head constituents
  obtain ⟨ψ₂, hψ₂, hcls⟩ := exists_extraction_finset (headTriples (label S.t₀ m₀))
    (fun t φ => Classified S (fun i => rCoef (D (ψ₁ (φ i))) t)
      (fun i => rAtom S (D (ψ₁ (φ i))) (u (ψ₁ (φ i))).1.J t))
    (fun t _ φ ψ hψ h => h.comp hψ)
    (fun t _ φ => exists_subseq_classified S (fun i => rCoef (D (ψ₁ (φ i))) t)
      (fun i => norm_rCoef_le_one (hD _) t) fun i => rAtom S (D (ψ₁ (φ i))) (u (ψ₁ (φ i))).1.J t)
    id
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  exact stepApprox_record_core S (u ∘ ψ₁ ∘ ψ₂) (fun i => D (ψ₁ (ψ₂ i))) (fun i => hD _)
    (fun i => hf _) (fun i => hadm _) (σ := fun i => σ (ψ₂ i)) (hσ.comp hψ₂.tendsto_atTop) hε hδε
    (fun i => hmid (ψ₂ i)) fun t ht => hcls t ht

end Escape

end NormAttainment.Construction
