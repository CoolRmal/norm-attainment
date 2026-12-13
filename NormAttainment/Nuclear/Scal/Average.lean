module

public import NormAttainment.Nuclear.Defs

/-!
# Column norms and signed permutation averages (Proposition `scalar`)

Blueprint `blueprint/Nuclear.md`, §6.2. Finite-dimensional tools for `exists_scalar`.

* `ell v = (∑ᵢ ‖vᵢ‖²)^{1/2}`, the draft's `ℓ`, is the norm of the family `v` in `ℓ₂(ι; V)`.
  It is a norm, monotone in the column norms, invariant under permutations of the columns, and
  `ℓ(B - avg f) ≤ C` whenever `ℓ(B - f ω) ≤ C` for all `ω` (convexity).
* `conj A σ ε = R⁻¹ A R` for the signed permutation `R eⱼ = sgn(εⱼ) e_{σ j}`; its entries are
  `sgn(εᵢ) A_{σ i, σ j} sgn(εⱼ)`.
* `avg_conj`: the average of `conj A σ ε` over all permutations `σ` and signs `ε` is
  `(tr A / card ι) I`. Averaging over the signs kills the off-diagonal entries (flip the sign
  at `i`); on the diagonal `σ ↦ σ i` is equidistributed (compose with the swap of `i` and `j`),
  so the average of `A_{σ i, σ i}` is `tr A / card ι`.
* `rightMul u Z`, the family `(∑ᵢ Zᵢⱼ uᵢ)ⱼ` (the draft's `U Z`), is linear in `Z`, and
  `rightMul u (c I) = c u`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Scal

/-! ### The column norm `ℓ` -/

section Ell

variable {ι : Type*} [Fintype ι] {V : Type*} [SeminormedAddCommGroup V]

/-- The column norm `ℓ(v) = (∑ᵢ ‖vᵢ‖²)^{1/2}`: the norm of `v` in `ℓ₂(ι; V)`. -/
def ell (v : ι → V) : ℝ := ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => V)‖

theorem ell_eq (v : ι → V) : ell v = √(∑ i, ‖v i‖ ^ 2) := by
  rw [ell, PiLp.norm_eq_of_L2]

theorem ell_sq (v : ι → V) : ell v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [ell_eq, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]

theorem ell_nonneg (v : ι → V) : 0 ≤ ell v := norm_nonneg _

theorem ell_zero : ell (0 : ι → V) = 0 := by simp [ell]

theorem ell_add_le (v w : ι → V) : ell (v + w) ≤ ell v + ell w := by
  simp only [ell, WithLp.toLp_add]
  exact norm_add_le _ _

theorem ell_sub_le (v w : ι → V) : ell (v - w) ≤ ell v + ell w := by
  simp only [ell, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem ell_sub_le_add (u v w : ι → V) : ell (u - w) ≤ ell (u - v) + ell (v - w) := by
  simpa using ell_add_le (u - v) (v - w)

theorem ell_sum_le {Ω : Type*} (s : Finset Ω) (f : Ω → ι → V) :
    ell (∑ ω ∈ s, f ω) ≤ ∑ ω ∈ s, ell (f ω) := by
  simp only [ell, WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem ell_le_ell {W : Type*} [SeminormedAddCommGroup W] {v : ι → V} {w : ι → W}
    (h : ∀ i, ‖v i‖ ≤ ‖w i‖) : ell v ≤ ell w := by
  rw [ell_eq, ell_eq]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem ell_norm (v : ι → V) : ell (fun i => ‖v i‖) = ell v := by
  simp [ell_eq]

theorem ell_comp_equiv (v : ι → V) (e : ι ≃ ι) : ell (fun i => v (e i)) = ell v := by
  rw [ell_eq, ell_eq]
  congr 1
  exact Equiv.sum_comp e (fun i => ‖v i‖ ^ 2)

theorem ell_le_sum (v : ι → V) : ell v ≤ ∑ i, ‖v i‖ := by
  classical
  calc ell v = ell (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single v]
    _ ≤ ∑ i, ell (Pi.single (M := fun _ : ι => V) i (v i)) := ell_sum_le _ _
    _ = ∑ i, ‖v i‖ := sum_congr rfl fun i _ => by
        rw [ell, PiLp.toLp_single, PiLp.norm_single]

theorem norm_le_ell (v : ι → V) (i : ι) : ‖v i‖ ≤ ell v := by
  rw [ell_eq]
  refine Real.le_sqrt_of_sq_le ?_
  exact single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

end Ell

section EllNormed

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ell_smul (c : ℝ) (v : ι → V) : ell (c • v) = |c| * ell v := by
  simp only [ell, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- A linear map commutes with uniform averages. -/
theorem map_avg {Ω E F : Type*} [Fintype Ω] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (f : Ω → E) : L (avg f) = avg fun ω => L (f ω) := by
  simp [avg, map_smul, map_sum]

/-- Convexity of `ℓ`: a common bound for `ℓ(B - f ω)` bounds `ℓ(B - avg f)`. -/
theorem ell_sub_avg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (B : ι → V) (f : Ω → ι → V)
    {C : ℝ} (h : ∀ ω, ell (B - f ω) ≤ C) : ell (B - avg f) ≤ C := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hB : B - avg f = (Fintype.card Ω : ℝ)⁻¹ • ∑ ω, (B - f ω) := by
    rw [avg, sum_sub_distrib, sum_const, card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hB, ell_smul, abs_of_pos (inv_pos.2 hc)]
  calc (Fintype.card Ω : ℝ)⁻¹ * ell (∑ ω, (B - f ω))
      ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, ell (B - f ω) :=
        mul_le_mul_of_nonneg_left (ell_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, C :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => h ω) (by positivity)
    _ = C := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end EllNormed

/-! ### Signs -/

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-! ### Signed permutation averages -/

/-- The conjugate `R⁻¹ A R` of `A` by the signed permutation `R eⱼ = sgn(εⱼ) e_{σ j}`. -/
def conj {ι : Type*} (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (ε : ι → Bool) : Matrix ι ι ℝ :=
  Matrix.of fun i j => sgn (ε i) * A (σ i) (σ j) * sgn (ε j)

theorem conj_apply {ι : Type*} (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (ε : ι → Bool) (i j : ι) :
    conj A σ ε i j = sgn (ε i) * A (σ i) (σ j) * sgn (ε j) := rfl

section Conj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averaging over the signs kills the products `sgn(εᵢ) sgn(εⱼ)` with `i ≠ j`. -/
theorem sum_sgn_mul_sgn {i j : ι} (hij : i ≠ j) :
    ∑ ε : ι → Bool, sgn (ε i) * sgn (ε j) = 0 := by
  set flip : (ι → Bool) → (ι → Bool) := fun ε => Function.update ε i (!ε i) with hflip
  have hinv : Function.Involutive flip := by
    intro ε
    funext k
    by_cases hk : k = i
    · subst hk; simp [hflip]
    · simp [hflip, Function.update_of_ne hk]
  have h := Fintype.sum_equiv (hinv.toPerm flip) (fun ε => sgn (ε i) * sgn (ε j))
    (fun ε => -(sgn (ε i) * sgn (ε j))) (fun ε => by
      simp only [Function.Involutive.coe_toPerm, hflip, Function.update_self,
        Function.update_of_ne (Ne.symm hij), sgn_not]
      ring)
  rw [sum_neg_distrib] at h
  linarith

/-- The image `σ i` of a fixed point under a uniform permutation is uniform. -/
theorem card_mul_sum_perm (f : ι → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * ∑ σ : Equiv.Perm ι, f (σ i) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ k, f k := by
  have hswap : ∀ j, ∑ σ : Equiv.Perm ι, f (σ i) = ∑ σ : Equiv.Perm ι, f (σ j) := by
    intro j
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j i)) _ _ fun σ => ?_
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  calc (Fintype.card ι : ℝ) * ∑ σ : Equiv.Perm ι, f (σ i)
      = ∑ j : ι, ∑ σ : Equiv.Perm ι, f (σ j) := by
        rw [← sum_congr rfl fun j _ => hswap j, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm ι, ∑ j, f (σ j) := sum_comm
    _ = ∑ _σ : Equiv.Perm ι, ∑ k, f k := sum_congr rfl fun σ _ => Equiv.sum_comp σ f
    _ = (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ k, f k := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The signed permutation average** of the conjugates of `A` is `(tr A / card ι) I`. -/
theorem avg_conj (A : Matrix ι ι ℝ) :
    avg (fun p : Equiv.Perm ι × (ι → Bool) => conj A p.1 p.2) =
      (A.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ) := by
  ext i j
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  have hI : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  simp only [avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type, conj_apply]
  by_cases hij : i = j
  · subst hij
    have hin : ∀ σ : Equiv.Perm ι, ∑ ε : ι → Bool, sgn (ε i) * A (σ i) (σ i) * sgn (ε i) =
        (Fintype.card (ι → Bool) : ℝ) * A (σ i) (σ i) := by
      intro σ
      rw [sum_congr rfl fun ε _ => (show sgn (ε i) * A (σ i) (σ i) * sgn (ε i) = A (σ i) (σ i) by
        linear_combination (A (σ i) (σ i)) * sgn_mul_self (ε i)), sum_const, card_univ,
        nsmul_eq_mul]
    rw [sum_congr rfl fun σ _ => hin σ, ← mul_sum, Matrix.one_apply_eq, mul_one]
    have hperm := card_mul_sum_perm (fun k => A k k) i
    have htr : A.trace = ∑ k, A k k := rfl
    rw [htr]
    field_simp
    linear_combination hperm
  · rw [Matrix.one_apply_ne hij, mul_zero]
    have h0 : ∀ σ : Equiv.Perm ι,
        ∑ ε : ι → Bool, sgn (ε i) * A (σ i) (σ j) * sgn (ε j) = 0 := by
      intro σ
      calc ∑ ε : ι → Bool, sgn (ε i) * A (σ i) (σ j) * sgn (ε j)
          = A (σ i) (σ j) * ∑ ε : ι → Bool, sgn (ε i) * sgn (ε j) := by
            rw [mul_sum]; exact sum_congr rfl fun ε _ => by ring
        _ = 0 := by rw [sum_sgn_mul_sgn hij, mul_zero]
    rw [sum_congr rfl fun σ _ => h0 σ, sum_const_zero, mul_zero]

end Conj

/-! ### Right multiplication by matrices -/

section RightMul

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Right multiplication of a family of columns by a matrix, `(u Z)ⱼ = ∑ᵢ Zᵢⱼ uᵢ`. -/
def rightMul (u : ι → V) : Matrix ι ι ℝ →ₗ[ℝ] ι → V where
  toFun Z j := ∑ i, Z i j • u i
  map_add' Z Z' := by
    funext j
    simp [add_smul, sum_add_distrib]
  map_smul' c Z := by
    funext j
    simp [smul_sum, smul_smul]

theorem rightMul_apply (u : ι → V) (Z : Matrix ι ι ℝ) (j : ι) :
    rightMul u Z j = ∑ i, Z i j • u i := rfl

theorem rightMul_smul_one [DecidableEq ι] (u : ι → V) (c : ℝ) :
    rightMul u (c • (1 : Matrix ι ι ℝ)) = c • u := by
  funext j
  simp [rightMul_apply, Matrix.one_apply, ite_smul]

end RightMul

end NormAttainment.Nuclear.Scal
