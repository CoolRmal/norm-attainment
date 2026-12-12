module

public import NormAttainment.Construction.EscapeRecordStep

/-!
# The escape decomposition (Lemma low:escape, second part)

* `exists_step`: one step for an arbitrary sequence of atoms (a subsequence of one type, then
  `exists_stepApprox_initial`, `exists_stepApprox_record` or `exists_stepApprox_group`);
* `exists_approx`: iterating `k` times (children treated by a simultaneous extraction), a
  subsequence of any sequence of atoms is eventually within `ε` of `y + E_i + R_i` with `y ∈ Y`,
  `E` an escaping combination and `R_i` a remainder of rank `k`, of norm at most
  `c_*⁻¹ (c_* + C₀)^k` (`Rem.norm_le`);
* `exists_escape_decomposition'`: a diagonal subsequence serves all ranks.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Construction

namespace Escape

variable {𝕜 : Type*} [RCLike 𝕜] (S : Setup)

/-- **One step** of the decomposition, for an arbitrary sequence of atoms. -/
theorem exists_step (u : ℕ → ↥(V 𝕜 S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ StepApprox S (u ∘ ψ) ε := by
  obtain ⟨ψ₁, hψ₁, h | h | h⟩ := exists_subseq_type S u
  · obtain ⟨ψ₂, hψ₂, h2⟩ := exists_stepApprox_initial S (u ∘ ψ₁) h hε
    exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, h2⟩
  · obtain ⟨ψ₂, hψ₂, h2⟩ := exists_stepApprox_record S (u ∘ ψ₁) h hε
    exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, h2⟩
  · obtain ⟨ψ₂, hψ₂, h2⟩ := exists_stepApprox_group S (u ∘ ψ₁) h hε
    exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, h2⟩

/-- `Approx k u ε`: eventually `‖u_i - y - E_i - R_i‖ ≤ ε` with `y ∈ Y`, `E` an escaping
combination and `R_i` remainders of rank `k` inside the footprint of `u_i`. -/
def Approx (k : ℕ) (u : ℕ → ↥(V 𝕜 S)) (ε : ℝ) : Prop :=
  ∃ y ∈ atomSpan S, ∃ E R : ℕ → StrongDual 𝕜 (Space 𝕜 S), EscComb S E ∧
    (∀ᶠ i in atTop, Rem S k (R i) (u i).1.J) ∧
    ∀ᶠ i in atTop, ‖atomEval 𝕜 S (u i) - y - E i - R i‖ ≤ ε

variable {S}

theorem Approx.comp {k : ℕ} {u : ℕ → ↥(V 𝕜 S)} {ε : ℝ} (h : Approx S k u ε) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : Approx S k (u ∘ χ) ε := by
  obtain ⟨y, hy, E, R, hE, hR, hn⟩ := h
  exact ⟨y, hy, E ∘ χ, R ∘ χ, hE.comp hχ, hχ.eventually hR, hχ.eventually hn⟩

theorem norm_le_one_of_sum_rpow_le_one {ι : Type*} {s : Finset ι} {α : ι → 𝕜}
    (h : ∑ l ∈ s, ‖α l‖ ^ qDual ≤ 1) {l : ι} (hl : l ∈ s) : ‖α l‖ ≤ 1 := by
  have h1 : ‖α l‖ ^ qDual ≤ 1 :=
    (Finset.single_le_sum (f := fun l => ‖α l‖ ^ qDual)
      (fun l _ => Real.rpow_nonneg (norm_nonneg _) _) hl).trans h
  by_contra hc
  push Not at hc
  exact absurd h1 (not_le.2 (Real.one_lt_rpow hc qDual_pos))

variable (S)

/-- **The iteration**: rank `k` remainders after `k` steps. -/
theorem exists_approx (k : ℕ) : ∀ (u : ℕ → ↥(V 𝕜 S)) {ε : ℝ}, 0 < ε →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Approx S k (u ∘ ψ) ε := by
  classical
  induction k with
  | zero =>
    intro u ε hε
    refine ⟨id, strictMono_id, 0, zero_mem _, fun _ => 0, fun i => atomEval 𝕜 S (u i),
      EscComb.zero, Eventually.of_forall fun i => ⟨u i, LevelInterval.subset_refl _, rfl⟩,
      Eventually.of_forall fun i => ?_⟩
    simp [hε.le]
  | succ k ih =>
    intro u ε hε
    -- one step
    obtain ⟨ψ₀, hψ₀, y₀, hy₀, E₀, hE₀, L, C, α, γ, ul, uc, hα, hγ, hstep⟩ :=
      exists_step S u (half_pos hε)
    set n : ℝ := (L.card : ℝ) + C.card with hn
    have hn0 : 0 ≤ n := by positivity
    set ε' : ℝ := ε / (2 * (n + 1)) with hε'
    have hε'pos : 0 < ε' := by positivity
    have hnε' : n * ε' ≤ ε / 2 := by
      calc n * ε' ≤ (n + 1) * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'pos.le
        _ = ε / 2 := by rw [hε']; field_simp
    -- the children, along a common subsequence
    obtain ⟨ψ₁, hψ₁, hL⟩ := exists_extraction_finset L
      (fun l φ => Approx S k (fun i => ul l (φ i)) ε')
      (fun l _ φ ψ hψ h => h.comp hψ.tendsto_atTop)
      (fun l _ φ => ih (fun i => ul l (φ i)) hε'pos) id
    obtain ⟨ψ₂, hψ₂, hC⟩ := exists_extraction_finset C
      (fun c φ => Approx S k (fun i => uc c (φ i)) ε')
      (fun c _ φ ψ hψ h => h.comp hψ.tendsto_atTop)
      (fun c _ φ => ih (fun i => uc c (φ i)) hε'pos) ψ₁
    have hLc : ∀ l, ∃ (yl : StrongDual 𝕜 (Space 𝕜 S)) (El Rl : ℕ → StrongDual 𝕜 (Space 𝕜 S)),
        l ∈ L → yl ∈ atomSpan S ∧ EscComb S El ∧
          (∀ᶠ i in atTop, Rem S k (Rl i) (ul l (ψ₁ (ψ₂ i))).1.J) ∧
          ∀ᶠ i in atTop, ‖atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl - El i - Rl i‖ ≤ ε' := by
      intro l
      by_cases hl : l ∈ L
      · obtain ⟨y, hy, E, R, hE, hR, hnorm⟩ := (hL l hl).comp hψ₂.tendsto_atTop
        exact ⟨y, E, R, fun _ => ⟨hy, hE, hR, hnorm⟩⟩
      · exact ⟨0, 0, 0, fun h => absurd h hl⟩
    choose yl El Rl hLc using hLc
    have hCc : ∀ c, ∃ (yc : StrongDual 𝕜 (Space 𝕜 S)) (Ec Rc : ℕ → StrongDual 𝕜 (Space 𝕜 S)),
        c ∈ C → yc ∈ atomSpan S ∧ EscComb S Ec ∧
          (∀ᶠ i in atTop, Rem S k (Rc i) (uc c (ψ₁ (ψ₂ i))).1.J) ∧
          ∀ᶠ i in atTop, ‖atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc - Ec i - Rc i‖ ≤ ε' := by
      intro c
      by_cases hc : c ∈ C
      · obtain ⟨y, hy, E, R, hE, hR, hnorm⟩ := hC c hc
        exact ⟨y, E, R, fun _ => ⟨hy, hE, hR, hnorm⟩⟩
      · exact ⟨0, 0, 0, fun h => absurd h hc⟩
    choose yc Ec Rc hCc using hCc
    have hχ : Tendsto (ψ₁ ∘ ψ₂) atTop atTop := (hψ₁.comp hψ₂).tendsto_atTop
    have hstep' := hχ.eventually hstep
    refine ⟨ψ₀ ∘ (ψ₁ ∘ ψ₂), hψ₀.comp (hψ₁.comp hψ₂),
      y₀ + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • yl l + ∑ c ∈ C, γ c • yc c,
      add_mem (add_mem hy₀ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl =>
        Submodule.smul_mem _ _ (hLc l hl).1))) (Submodule.sum_mem _ fun c hc =>
          Submodule.smul_mem _ _ (hCc c hc).1),
      fun i => E₀ (ψ₁ (ψ₂ i)) + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • El l i +
        ∑ c ∈ C, γ c • Ec c i,
      fun i => ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • Rl l i + ∑ c ∈ C, γ c • Rc c i,
      ((hE₀.comp hχ).add ((EscComb.sum L (E := fun l i => α l • El l i) fun l hl =>
        (hLc l hl).2.1.const_smul (α l)).const_smul ((cStar : ℝ) : 𝕜))).add
        (EscComb.sum C (E := fun c i => γ c • Ec c i) fun c hc =>
          (hCc c hc).2.1.const_smul (γ c)), ?_, ?_⟩
    · -- the remainders
      have hRL : ∀ᶠ i in atTop, ∀ l ∈ L, Rem S k (Rl l i) (ul l (ψ₁ (ψ₂ i))).1.J :=
        (eventually_all_finset L).2 fun l hl => (hLc l hl).2.2.1
      have hRC : ∀ᶠ i in atTop, ∀ c ∈ C, Rem S k (Rc c i) (uc c (ψ₁ (ψ₂ i))).1.J :=
        (eventually_all_finset C).2 fun c hc => (hCc c hc).2.2.1
      filter_upwards [hstep', hRL, hRC] with i hs hl hc
      obtain ⟨hsubL, hdisj, hsubC, -⟩ := hs
      simp only [Rem]
      exact ⟨L, C, α, γ, fun l => Rl l i, fun c => Rc c i, fun l => (ul l (ψ₁ (ψ₂ i))).1.J,
        fun c => (uc c (ψ₁ (ψ₂ i))).1.J, fun l hl' => ⟨hl l hl', hsubL l hl'⟩, hdisj, hα,
        fun c hc' => ⟨hc c hc', hsubC c hc'⟩, hγ, rfl⟩
    · -- the estimate
      have hNL : ∀ᶠ i in atTop, ∀ l ∈ L,
          ‖atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl l - El l i - Rl l i‖ ≤ ε' :=
        (eventually_all_finset L).2 fun l hl => (hLc l hl).2.2.2
      have hNC : ∀ᶠ i in atTop, ∀ c ∈ C,
          ‖atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc c - Ec c i - Rc c i‖ ≤ ε' :=
        (eventually_all_finset C).2 fun c hc => (hCc c hc).2.2.2
      filter_upwards [hstep', hNL, hNC] with i hs hl hc
      obtain ⟨-, -, -, hfirst⟩ := hs
      have key : atomEval 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) -
          (y₀ + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • yl l + ∑ c ∈ C, γ c • yc c) -
          (E₀ (ψ₁ (ψ₂ i)) + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • El l i +
            ∑ c ∈ C, γ c • Ec c i) -
          (((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • Rl l i + ∑ c ∈ C, γ c • Rc c i) =
          (atomEval 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) - y₀ - E₀ (ψ₁ (ψ₂ i)) -
            (((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) +
              ∑ c ∈ C, γ c • atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))))) +
          ((cStar : ℝ) : 𝕜) • ∑ l ∈ L,
            α l • (atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl l - El l i - Rl l i) +
          ∑ c ∈ C, γ c • (atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc c - Ec c i - Rc c i) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        abel
      have hLb : ‖((cStar : ℝ) : 𝕜) • ∑ l ∈ L,
          α l • (atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl l - El l i - Rl l i)‖ ≤ L.card * ε' := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos cStar_pos]
        refine (mul_le_of_le_one_left (norm_nonneg _) cStar_lt_one.le).trans
          ((norm_sum_le _ _).trans ?_)
        calc ∑ l ∈ L, ‖α l • (atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl l - El l i - Rl l i)‖
            ≤ ∑ l ∈ L, ε' := Finset.sum_le_sum fun l hl' => by
              rw [norm_smul]
              exact (mul_le_mul (norm_le_one_of_sum_rpow_le_one hα hl') (hl l hl')
                (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = L.card * ε' := by rw [Finset.sum_const, nsmul_eq_mul]
      have hCb : ‖∑ c ∈ C,
          γ c • (atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc c - Ec c i - Rc c i)‖ ≤ C.card * ε' := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ c ∈ C, ‖γ c • (atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc c - Ec c i - Rc c i)‖
            ≤ ∑ c ∈ C, ε' := Finset.sum_le_sum fun c hc' => by
              rw [norm_smul]
              have hγc : ‖γ c‖ ≤ 1 :=
                ((Finset.single_le_sum (f := fun c => ‖γ c‖) (fun _ _ => norm_nonneg _)
                  hc').trans hγ).trans remConst_le_one
              exact (mul_le_mul hγc (hc c hc') (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = C.card * ε' := by rw [Finset.sum_const, nsmul_eq_mul]
      show ‖atomEval 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) -
          (y₀ + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • yl l + ∑ c ∈ C, γ c • yc c) -
          (E₀ (ψ₁ (ψ₂ i)) + ((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • El l i +
            ∑ c ∈ C, γ c • Ec c i) -
          (((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • Rl l i + ∑ c ∈ C, γ c • Rc c i)‖ ≤ ε
      rw [key]
      calc _ ≤ ‖atomEval 𝕜 S (u (ψ₀ (ψ₁ (ψ₂ i)))) - y₀ - E₀ (ψ₁ (ψ₂ i)) -
            (((cStar : ℝ) : 𝕜) • ∑ l ∈ L, α l • atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) +
              ∑ c ∈ C, γ c • atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))))‖ +
          ‖((cStar : ℝ) : 𝕜) • ∑ l ∈ L,
            α l • (atomEval 𝕜 S (ul l (ψ₁ (ψ₂ i))) - yl l - El l i - Rl l i)‖ +
          ‖∑ c ∈ C, γ c • (atomEval 𝕜 S (uc c (ψ₁ (ψ₂ i))) - yc c - Ec c i - Rc c i)‖ :=
            norm_add₃_le
        _ ≤ ε / 2 + L.card * ε' + C.card * ε' := add_le_add (add_le_add hfirst hLb) hCb
        _ ≤ ε := by
            have : (L.card : ℝ) * ε' + C.card * ε' = n * ε' := by rw [hn]; ring
            linarith

/-- **(low:escape)**, second part: every sequence of atoms has a subsequence `v_i` such that for
each `η > 0` there are `y ∈ Y`, finitely many fixed scalars `a_k` and escaping sequences `v_{ki}`
with `‖v_i - y - ∑_k a_k v_{ki}‖ ≤ η` for large `i`. -/
theorem exists_escape_decomposition' (v : ℕ → ↥(V 𝕜 S)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > 0, ∃ y ∈ atomSpan S, ∃ (K : ℕ) (a : Fin K → 𝕜)
      (w : Fin K → ℕ → ↥(V 𝕜 S)), (∀ k, Escaping S (w k)) ∧
      ∀ᶠ i in atTop, ‖atomEval 𝕜 S (v (φ i)) - y - ∑ k, a k • atomEval 𝕜 S (w k i)‖ ≤ η := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun m φ => ∃ y ∈ atomSpan S,
    ∃ E : ℕ → StrongDual 𝕜 (Space 𝕜 S), EscComb S E ∧
      ∀ᶠ i in atTop, ‖atomEval 𝕜 S (v (φ i)) - y - E i‖ ≤ 1 / ((m : ℝ) + 1)
  have hext : ∀ m (φ : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ) := by
    intro m φ
    have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    obtain ⟨k, hk⟩ : ∃ k : ℕ, cStar⁻¹ * (cStar + remConst) ^ k ≤ 1 / (2 * ((m : ℝ) + 1)) := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos hpos cStar_pos)
        cStar_add_remConst_lt_one
      refine ⟨k, ?_⟩
      rw [inv_mul_le_iff₀ cStar_pos]
      exact hk.le.trans_eq (mul_comm _ _)
    obtain ⟨ψ, hψ, y, hy, E, R, hE, hR, hnorm⟩ := exists_approx S k (v ∘ φ) hpos
    refine ⟨ψ, hψ, y, hy, E, hE, ?_⟩
    filter_upwards [hR, hnorm] with i hRi hni
    show ‖atomEval 𝕜 S (v (φ (ψ i))) - y - E i‖ ≤ 1 / ((m : ℝ) + 1)
    calc ‖atomEval 𝕜 S (v (φ (ψ i))) - y - E i‖
        = ‖(atomEval 𝕜 S (v (φ (ψ i))) - y - E i - R i) + R i‖ := by rw [sub_add_cancel]
      _ ≤ ‖atomEval 𝕜 S (v (φ (ψ i))) - y - E i - R i‖ + ‖R i‖ := norm_add_le _ _
      _ ≤ 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) :=
          add_le_add hni ((Rem.norm_le S hRi).trans hk)
      _ = 1 / ((m : ℝ) + 1) := by
          rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
  have hher : ∀ m (φ χ : ℕ → ℕ), P m φ → Tendsto χ atTop atTop → P m (φ ∘ χ) := by
    rintro m φ χ ⟨y, hy, E, hE, hnorm⟩ hχ
    exact ⟨y, hy, E ∘ χ, hE.comp hχ, hχ.eventually hnorm⟩
  have hev : ∀ m (φ φ' : ℕ → ℕ), P m φ → (∀ᶠ i in atTop, φ' i = φ i) → P m φ' := by
    rintro m φ φ' ⟨y, hy, E, hE, hnorm⟩ he
    refine ⟨y, hy, E, hE, ?_⟩
    filter_upwards [hnorm, he] with i hi hei
    rw [hei]
    exact hi
  obtain ⟨φ, hφ, hP⟩ := exists_diagonal hext hher hev
  refine ⟨φ, hφ, fun η hη => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  obtain ⟨y, hy, E, ⟨K, a, w, hw, hEw⟩, hnorm⟩ := hP m
  refine ⟨y, hy, K, a, w, hw, ?_⟩
  filter_upwards [hnorm] with i hi
  rw [← hEw i]
  exact hi.trans hm.le

end Escape

end NormAttainment.Construction
