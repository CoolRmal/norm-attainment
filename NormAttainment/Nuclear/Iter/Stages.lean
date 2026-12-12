module

public import NormAttainment.Nuclear.Iter.EtaExt

/-!
# The finite stages of the iteration

Blueprint `blueprint/Nuclear.md`, §5.3. The stages are bundled: a `Stage G` consists of two
finite-dimensional real normed spaces `E, F : Type` with a contractive pairing and `g ≤ G` on both
sides, which is exactly the input of `RoundProperty`. A `Round M L η S m` records the output of round
`m` applied to the stage `S`: the next stage, the isometric embeddings `ι, ι'`, the free map `J`, and
all the properties listed in `RoundProperty`. `RoundProperty` gives `Nonempty (Round M L η S m)`
(`Round.nonempty`), so the stages are defined by recursion with `Classical.choice`:
`stage 0 = Stage.zero` and `stage (m + 1) = (round m).next`, where `round m` is the chosen output
of round `m` on `stage m`.

**Deviation from the draft.** The draft starts with two one-dimensional spaces and `b(s, t) = s t`
(`g(ℝ) ≤ √3 ≤ G`). We start with the zero spaces instead: `g ≤ G` is trivial there, and nothing in
`IsConstruction` needs a nonzero first stage (the free summands of the rounds `m ≥ 1` provide the
nonzero vectors). Hence the hypotheses `√3 ≤ G` and `0 ≤ η` of
`exists_construction_of_roundProperty` are not used.

`nonneg_M` shows that `RoundProperty` forces `M ≥ 0`: the free vector `J₁ e₀` of round `1` lies in
`E₂` and has norm `1`, round `2` norms it, so the pairing of stage `3` is nonzero, and the
certificate of round `2` for the empty arrays (`n = 0`) gives `0 ≤ M ‖b₃‖`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Iter

/-- A finite stage of the iteration: two finite-dimensional real normed spaces with a contractive
pairing and `g ≤ G` on both sides. -/
structure Stage (G : ℝ) where
  /-- The first space. -/
  E : Type
  /-- The second space. -/
  F : Type
  [instNormedAddCommGroupE : NormedAddCommGroup E]
  [instNormedSpaceE : NormedSpace ℝ E]
  [instFiniteDimensionalE : FiniteDimensional ℝ E]
  [instNormedAddCommGroupF : NormedAddCommGroup F]
  [instNormedSpaceF : NormedSpace ℝ F]
  [instFiniteDimensionalF : FiniteDimensional ℝ F]
  /-- The pairing. -/
  b : E →L[ℝ] F →L[ℝ] ℝ
  norm_b_le : ‖b‖ ≤ 1
  hasG : HasG E G
  hasG_flip : HasG F G

attribute [instance] Stage.instNormedAddCommGroupE Stage.instNormedSpaceE
  Stage.instFiniteDimensionalE Stage.instNormedAddCommGroupF Stage.instNormedSpaceF
  Stage.instFiniteDimensionalF

variable {G M L η : ℝ}

/-- The starting stage: the zero spaces with the zero pairing. -/
def Stage.zero (G : ℝ) : Stage G where
  E := EuclideanSpace ℝ (Fin 0)
  F := EuclideanSpace ℝ (Fin 0)
  b := 0
  norm_b_le := by simp
  hasG := hasG_of_subsingleton G
  hasG_flip := hasG_of_subsingleton G

/-- The output of round `m` applied to the stage `S`: the next stage and the data and properties of
`RoundProperty`. -/
structure Round (M L η : ℝ) (S : Stage G) (m : ℕ) where
  /-- The next stage. -/
  next : Stage G
  /-- The embedding of the first spaces. -/
  ι : S.E →ₗᵢ[ℝ] next.E
  /-- The embedding of the second spaces. -/
  ι' : S.F →ₗᵢ[ℝ] next.F
  /-- The free map of round `m`. -/
  J : EuclideanSpace ℝ (Fin m) →L[ℝ] next.E
  b_comp : ∀ x y, next.b (ι x) (ι' y) = S.b x y
  isEtaExt : IsEtaExt ι η
  norming : ∀ x, ∃ y, ‖y‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ m) * ‖x‖ ≤ next.b (ι x) y
  norming_flip : ∀ y, ∃ x, ‖x‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ m) * ‖y‖ ≤ next.b x (ι' y)
  J_bound : ∀ h, ‖h‖ / Real.sqrt 3 ≤ ‖J h‖ ∧ ‖J h‖ ≤ ‖h‖
  J_sum : ∀ x h, ‖ι x + J h‖ = ‖x‖ + ‖J h‖
  J_unit : ∀ hm : 0 < m, ‖J (uvec ⟨0, hm⟩)‖ = 1
  request : ∀ n, n ≤ m → ∀ (U : EuclideanSpace ℝ (Fin n) →L[ℝ] S.E)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] S.F), ‖U‖ ≤ 1 → ‖V‖ ≤ 1 →
    (∀ i j, S.b (U (uvec i)) (V (uvec j)) = 0) →
    ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] S.E) (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] S.F),
      ‖U₀‖ ≤ 1 ∧ ‖V₀‖ ≤ 1 ∧ (∀ i j, S.b (U₀ (uvec i)) (V₀ (uvec j)) = 0) ∧
      ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ m ∧
      (∀ β : next.E →L[ℝ] next.F →L[ℝ] ℝ,
        |∑ i, β (ι (U₀ (uvec i))) (ι' (V₀ (uvec i)))| ≤ M * ‖β‖) ∧
      ∃ p : (Fin n → Bool) → next.E, (∀ ε, ‖p ε‖ ≤ L) ∧
        ∀ i, ι (U₀ (uvec i)) = avg (fun ε => rad i ε • p ε)

/-- `RoundProperty` provides the output of every round. -/
theorem Round.nonempty (h : RoundProperty G M L η) (S : Stage G) (m : ℕ) :
    Nonempty (Round M L η S m) := by
  obtain ⟨E', F', _, _, _, _, _, _, ι, ι', b', J, hb', hbb, hE', hF', heta, hn, hn', hJ1, hJ2,
    hJ3, hreq⟩ := h S.E S.F S.b S.norm_b_le S.hasG S.hasG_flip m
  exact ⟨{ next := { E := E', F := F', b := b', norm_b_le := hb', hasG := hE', hasG_flip := hF' }
           ι := ι, ι' := ι', J := J, b_comp := hbb, isEtaExt := heta, norming := hn,
           norming_flip := hn', J_bound := hJ1, J_sum := hJ2, J_unit := hJ3,
           request := hreq }⟩

variable (h : RoundProperty G M L η)

/-- The stages of the iteration: `stage h m` is the pair of spaces at the start of round `m`. -/
def stage : ℕ → Stage G
  | 0 => Stage.zero G
  | m + 1 => (Classical.choice (Round.nonempty h (stage m) m)).next

/-- The output of round `m`. -/
def round (m : ℕ) : Round M L η (stage h m) m :=
  Classical.choice (Round.nonempty h (stage h m) m)

theorem stage_succ (m : ℕ) : stage h (m + 1) = (round h m).next := rfl

/-- The embedding of the first spaces in round `k`. -/
def ιE (k : ℕ) : (stage h k).E →ₗᵢ[ℝ] (stage h (k + 1)).E := (round h k).ι

/-- The embedding of the second spaces in round `k`. -/
def ιF (k : ℕ) : (stage h k).F →ₗᵢ[ℝ] (stage h (k + 1)).F := (round h k).ι'

/-- The free map of round `k`. -/
def Jr (k : ℕ) : EuclideanSpace ℝ (Fin k) →L[ℝ] (stage h (k + 1)).E := (round h k).J

/-! The properties of round `k`, stated with `stage h (k + 1)` in place of `(round h k).next`. -/

theorem b_ιE_ιF (k : ℕ) (x : (stage h k).E) (y : (stage h k).F) :
    (stage h (k + 1)).b (ιE h k x) (ιF h k y) = (stage h k).b x y :=
  (round h k).b_comp x y

theorem isEtaExt_ιE (k : ℕ) : IsEtaExt (ιE h k) η := (round h k).isEtaExt

theorem round_norming (k : ℕ) (x : (stage h k).E) : ∃ y : (stage h (k + 1)).F,
    ‖y‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ k) * ‖x‖ ≤ (stage h (k + 1)).b (ιE h k x) y :=
  (round h k).norming x

theorem round_norming_flip (k : ℕ) (y : (stage h k).F) : ∃ x : (stage h (k + 1)).E,
    ‖x‖ ≤ 1 ∧ (1 - (2 : ℝ)⁻¹ ^ k) * ‖y‖ ≤ (stage h (k + 1)).b x (ιF h k y) :=
  (round h k).norming_flip y

theorem Jr_bound (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖v‖ / Real.sqrt 3 ≤ ‖Jr h k v‖ ∧ ‖Jr h k v‖ ≤ ‖v‖ :=
  (round h k).J_bound v

theorem Jr_sum (k : ℕ) (x : (stage h k).E) (v : EuclideanSpace ℝ (Fin k)) :
    ‖ιE h k x + Jr h k v‖ = ‖x‖ + ‖Jr h k v‖ :=
  (round h k).J_sum x v

theorem Jr_unit (k : ℕ) (hk : 0 < k) : ‖Jr h k (uvec ⟨0, hk⟩)‖ = 1 :=
  (round h k).J_unit hk

theorem round_request (k n : ℕ) (hn : n ≤ k) (U : EuclideanSpace ℝ (Fin n) →L[ℝ] (stage h k).E)
    (V : EuclideanSpace ℝ (Fin n) →L[ℝ] (stage h k).F) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hUV : ∀ i j, (stage h k).b (U (uvec i)) (V (uvec j)) = 0) :
    ∃ (U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] (stage h k).E)
      (V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] (stage h k).F),
      ‖U₀‖ ≤ 1 ∧ ‖V₀‖ ≤ 1 ∧ (∀ i j, (stage h k).b (U₀ (uvec i)) (V₀ (uvec j)) = 0) ∧
      ‖U - U₀‖ ≤ (2 : ℝ)⁻¹ ^ k ∧ ‖V - V₀‖ ≤ (2 : ℝ)⁻¹ ^ k ∧
      (∀ β : (stage h (k + 1)).E →L[ℝ] (stage h (k + 1)).F →L[ℝ] ℝ,
        |∑ i, β (ιE h k (U₀ (uvec i))) (ιF h k (V₀ (uvec i)))| ≤ M * ‖β‖) ∧
      ∃ p : (Fin n → Bool) → (stage h (k + 1)).E, (∀ ε, ‖p ε‖ ≤ L) ∧
        ∀ i, ιE h k (U₀ (uvec i)) = avg (fun ε => rad i ε • p ε) :=
  (round h k).request n hn U V hU hV hUV

include h in
/-- `RoundProperty` forces `M ≥ 0`. -/
theorem nonneg_M : 0 ≤ M := by
  set x : (stage h 2).E := (round h 1).J (uvec ⟨0, one_pos⟩) with hx_def
  have hx : ‖x‖ = 1 := (round h 1).J_unit one_pos
  obtain ⟨y, hy, hxy⟩ := (round h 2).norming x
  obtain ⟨_, _, _, _, _, _, _, hβ, _⟩ := (round h 2).request 0 (Nat.zero_le _) 0 0
    (by simp) (by simp) (fun i => i.elim0)
  have h1 := hβ (round h 2).next.b
  simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero] at h1
  have h2 : (round h 2).next.b ((round h 2).ι x) y ≤ ‖(round h 2).next.b‖ := by
    have := ((round h 2).next.b ((round h 2).ι x)).le_opNorm y
    have h3 := ((round h 2).next.b).le_opNorm ((round h 2).ι x)
    rw [LinearIsometry.norm_map, hx, mul_one] at h3
    calc (round h 2).next.b ((round h 2).ι x) y
        ≤ ‖(round h 2).next.b ((round h 2).ι x) y‖ := Real.le_norm_self _
      _ ≤ ‖(round h 2).next.b ((round h 2).ι x)‖ * ‖y‖ := this
      _ ≤ ‖(round h 2).next.b‖ * 1 :=
        mul_le_mul h3 hy (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖(round h 2).next.b‖ := mul_one _
  rw [hx, mul_one] at hxy
  have h4 : 0 < ‖(round h 2).next.b‖ := by
    have : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ 2 := by norm_num
    linarith
  nlinarith

end NormAttainment.Nuclear.Iter
