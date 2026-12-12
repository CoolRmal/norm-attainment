module

public import NormAttainment.Renorming.Perturb.Param
public import NormAttainment.Renorming.Norms.Gauge

/-!
# The scheme: choices, regions and cells, finite families, lifts and the new norm

Blueprint `blueprint/Perturb.md`, §5, §6, §7.1, §8 and §9.

* `Choice θ s ρ δ γ r κ d η ξ`: the order of choices of the scales (§5).
* `Partition N ρ r d`: regions and cells of the set of parameters, with representatives
  `rep n m` of the cells and base points `base n` of the regions (§6).
* `Families N z P η`: the finite families of residuals `(u, v)` and codes `(e, e*)` with the
  properties (R1)–(R4), (A1)–(A2), (C1)–(C5) of §7.1.
* `Lift`, `Families.Y`, `Families.G`: the lifted vectors and functionals (renorm:lift) of §8;
  `Families.U`, `Families.V` the sets of all of them.
* `Families.newNorm δ γ = N.perturb V U`: the new norm (§9), built with the gauge toolbox.

Leaves: the size estimates `Families.norm_Y_le`, `Families.dual_G_le` (§8.1) and the pairing
estimate `Families.norm_G_Y_le_one` (§8.2). The properties of the new norm are then proved here
from the gauge toolbox.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The order of choices of the scales (blueprint §5): `θ, s, ρ` come from the local test, then
`δ`, then `γ`, then `r`, then `κ = κ(r)` from the drop, then `d, η, ξ`. -/
structure Choice (θ s ρ δ γ r κ d η ξ : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_le : θ ≤ 1 / 4
  s_pos : 0 < s
  s_le : s ≤ θ / 4
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ θ / 2
  δ_pos : 0 < δ
  δ_le : δ ≤ ρ * θ * s / 1000
  γ_pos : 0 < γ
  sqrt_γ_le : Real.sqrt γ ≤ δ * ρ / 1000
  r_pos : 0 < r
  r_le : r ≤ γ * ρ ^ 2 / 1000
  κ_pos : 0 < κ
  κ_le : κ ≤ 1 / 100
  d_pos : 0 < d
  d_le : d ≤ δ * κ * γ * ρ ^ 2 / 10000
  η_pos : 0 < η
  η_le : η ≤ δ * κ * γ * ρ ^ 2 / 10000
  ξ_pos : 0 < ξ
  ξ_le : ξ ≤ δ * κ * γ * ρ ^ 2 / 10000

theorem Choice.one_le_C {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    1 ≤ 1 + 11 / 10 * δ := by
  linarith [hC.δ_pos]

theorem Param.norm_c_le_two {N : EquivNorm 𝕜 X} {p : Param 𝕜 X} (hp : p.IsParam N) :
    ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 : ‖p.f p.x‖ ≤ 1 := (N.norm_apply_le_dual_mul _ _).trans
    ((mul_le_mul hf hx (N.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
  exact (norm_sub_le _ _).trans (by linarith)

/-- The consequences of `Choice` used for the size and pairing estimates (blueprint §5). -/
theorem Choice.small {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ρ ≤ 1 / 8 ∧ 64000 * δ ≤ ρ ∧ Real.sqrt γ ≤ δ * ρ / 1000 ∧ γ ≤ Real.sqrt γ ∧
      r ≤ ρ * Real.sqrt γ / 1000 ∧ γ ≤ ρ * Real.sqrt γ / 1000 ∧
      η ≤ ρ * Real.sqrt γ / 1000 := by
  have hθ1 := hC.θ_le
  have hs := hC.s_pos
  have hs1 := hC.s_le
  have hρ := hC.ρ_pos
  have hρ1 := hC.ρ_le
  have hδ := hC.δ_pos
  have hδ1 := hC.δ_le
  have hγ := hC.γ_pos
  have hsq := hC.sqrt_γ_le
  have hr1 := hC.r_le
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hη1 := hC.η_le
  have hρ8 : ρ ≤ 1 / 8 := by linarith [hC.θ_pos]
  have hδρ : 64000 * δ ≤ ρ := by
    have h1 : ρ * θ * s ≤ ρ * (1 / 4) * (1 / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hθ1 hρ.le) (by linarith) hs.le (by positivity)
    linarith
  have hδ1' : δ ≤ 1 := by linarith
  have hsq0 := Real.sqrt_nonneg γ
  have hss := Real.mul_self_sqrt hγ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hγsq : γ ≤ Real.sqrt γ := by nlinarith
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  refine ⟨hρ8, hδρ, hsq, hγsq, ?_, ?_, ?_⟩
  · have h2 : γ * ρ ^ 2 ≤ Real.sqrt γ * ρ := mul_le_mul hγsq hρρ (by positivity) hsq0
    linarith
  · have h3 : Real.sqrt γ * Real.sqrt γ ≤ Real.sqrt γ * (δ * ρ / 1000) :=
      mul_le_mul_of_nonneg_left hsq hsq0
    have h4 : Real.sqrt γ * (δ * ρ / 1000) ≤ Real.sqrt γ * (1 * ρ / 1000) :=
      mul_le_mul_of_nonneg_left (by gcongr) hsq0
    linarith
  · have h5 : δ * κ * γ * ρ ^ 2 ≤ 1 * 1 * Real.sqrt γ * ρ :=
      mul_le_mul (mul_le_mul (mul_le_mul hδ1' (by linarith) hκ.le zero_le_one) hγsq hγ.le
        (by norm_num)) hρρ (by positivity) (by positivity)
    nlinarith

/-- Regions and cells (blueprint §6). The cell `(n, m)` is a subset of the region `n`; the
active cells are those meeting `𝒫_ρ`. Each cell has a representative and each region a base
point; for active cells these lie in `𝒫_ρ`. -/
structure Partition (N : EquivNorm 𝕜 X) (ρ r d : ℝ) where
  /-- The active cells. -/
  active : ℕ → ℕ → Prop
  /-- The representative of the cell `(n, m)`. -/
  rep : ℕ → ℕ → Param 𝕜 X
  /-- The base point of the region `n`. -/
  base : ℕ → Param 𝕜 X
  rep_isParam : ∀ n m, (rep n m).IsParam N
  base_isParam : ∀ n, (base n).IsParam N
  /-- (P1) every parameter of `𝒫_ρ` lies in an active cell, at distance `< d` from its
  representative. -/
  exists_active : ∀ p : Param 𝕜 X, p.IsGood N ρ → ∃ n m, active n m ∧ Param.D N p (rep n m) < d
  /-- (P2) -/
  rep_good : ∀ n m, active n m → (rep n m).IsGood N ρ
  /-- (P2) -/
  base_good : ∀ n m, active n m → (base n).IsGood N ρ
  /-- (P2) -/
  D_rep_base : ∀ n m, active n m → Param.D N (rep n m) (base n) < r
  /-- (P3) escape: late regions stay away from any given parameter. -/
  escape : ∀ q : Param 𝕜 X, ∃ n₀, ∀ n m, active n m → n₀ ≤ n → r / 4 ≤ Param.D N (rep n m) q

namespace Partition

variable {N : EquivNorm 𝕜 X} {ρ r d : ℝ} (P : Partition N ρ r d)

/-- The coefficient `β_c = (1 - γ) c_c / c_n` of the residual functional in (renorm:lift). -/
def β (γ : ℝ) (n m : ℕ) : 𝕜 := ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c / (P.base n).c

/-- (P2) in coordinates: the representative of an active cell is `r`-close to the base point. -/
theorem rep_sub_base {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r ∧ N.dual ((P.rep n m).f - (P.base n).f) < r ∧
      ‖(P.rep n m).c - (P.base n).c‖ < r := by
  have hD := P.D_rep_base n m h
  have hc := Param.norm_c_sub_le (P.rep_isParam n m).bounds.2.1 (P.base_isParam n).bounds.1
  have h1 := N.nonneg ((P.rep n m).x - (P.base n).x)
  have h2 := N.dual.nonneg ((P.rep n m).f - (P.base n).f)
  have h3 := norm_nonneg ((P.rep n m).a - (P.base n).a)
  refine ⟨?_, ?_, hc.trans_lt hD⟩ <;> · rw [Param.D] at hD; linarith

theorem base_c_ne_zero (hρ : 0 < ρ) {n m : ℕ} (h : P.active n m) : (P.base n).c ≠ 0 :=
  norm_pos_iff.1 (hρ.trans_le (P.base_good n m h).2.2.2.2)

theorem β_mul_base_c (hρ : 0 < ρ) (γ : ℝ) {n m : ℕ} (h : P.active n m) :
    P.β γ n m * (P.base n).c = ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c :=
  div_mul_cancel₀ _ (P.base_c_ne_zero hρ h)

theorem norm_β_sub_one_le (hρ : 0 < ρ) {γ : ℝ} (hγ : 0 ≤ γ) {n m : ℕ} (h : P.active n m) :
    ‖P.β γ n m - 1‖ ≤ (r + 2 * γ) / ρ := by
  have hne := P.base_c_ne_zero hρ h
  have heq : P.β γ n m - 1 =
      (((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c) / (P.base n).c := by
    rw [Partition.β]
    field_simp
    push_cast
    ring
  have hnum : ‖((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c‖ ≤ r + 2 * γ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ]
    have := (P.rep_sub_base h).2.2
    have := Param.norm_c_le_two (P.rep_isParam n m)
    nlinarith
  rw [heq, norm_div]
  have hr : 0 ≤ r + 2 * γ := by
    have := (P.rep_sub_base h).2.2
    linarith [norm_nonneg ((P.rep n m).c - (P.base n).c)]
  exact div_le_div₀ hr hnum hρ (P.base_good n m h).2.2.2.2

theorem norm_β_sub_one_le_of_choice {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ)
    {n m : ℕ} (h : P.active n m) : ‖P.β γ n m - 1‖ ≤ 3 * Real.sqrt γ / 1000 := by
  obtain ⟨-, -, -, -, hr, hγ, -⟩ := hC.small
  refine (P.norm_β_sub_one_le hC.ρ_pos hC.γ_pos.le h).trans ?_
  rw [div_le_iff₀ hC.ρ_pos]
  linarith

theorem norm_β_le_two {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 := by
  have h1 := P.norm_β_sub_one_le_of_choice hC h
  have h2 : ‖P.β γ n m‖ ≤ ‖P.β γ n m - 1‖ + 1 := by
    simpa using norm_add_le (P.β γ n m - 1) 1
  obtain ⟨hρ8, hδρ, hsq, -⟩ := hC.small
  have := hC.δ_pos
  have : δ * ρ ≤ 1 := by nlinarith
  linarith

end Partition

/-- The finite families of residuals and codes (blueprint §7.1). `R n`, `u n k`, `v n k`: the
residuals of the region `n`; `Ra n m ⊆ R n` with weights `wa n m`: the allowed residual
distribution of the cell `(n, m)`; `Q n m`, `e n m j`, `e' n m j` with weights `wc n m`: the
codes of the cell `(n, m)`. -/
structure Families (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) {ρ r d : ℝ}
    (P : Partition N ρ r d) (η : ℝ) where
  R : ℕ → Finset ℕ
  u : ℕ → ℕ → X
  v : ℕ → ℕ → StrongDual 𝕜 X
  Ra : ℕ → ℕ → Finset ℕ
  wa : ℕ → ℕ → ℕ → ℝ
  Q : ℕ → ℕ → Finset ℕ
  wc : ℕ → ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℕ → X
  e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X
  /-- (R1) -/
  norm_base_add_u : ∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1
  /-- (R1) -/
  dual_base_add_v : ∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1
  /-- (R2) diagonal -/
  v_u_diag : ∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η
  /-- (R2) off-diagonal, within and across regions -/
  v_u_ne : ∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η
  /-- (R3) own and earlier base heads -/
  base_f_u : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η
  /-- (R3) own and earlier base heads -/
  v_base_x : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η
  /-- (R4) uniform weak nullity -/
  u_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε
  /-- (R4) uniform weak-star nullity -/
  v_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε
  Ra_subset : ∀ n m, Ra n m ⊆ R n
  wa_nonneg : ∀ n m k, 0 ≤ wa n m k
  wa_sum : ∀ n m, ∑ k ∈ Ra n m, wa n m k = 1
  /-- (A1) -/
  rep_f_u : ∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η
  /-- (A1) -/
  v_rep_x : ∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η
  /-- (A2) -/
  mazur_u : ∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η
  /-- (A2) -/
  mazur_v : ∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η
  /-- (A2) -/
  mazur_uv : ∀ n m (T : X →L[𝕜] X),
    ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
      η * N.opNorm T
  wc_nonneg : ∀ n m j, 0 ≤ wc n m j
  wc_sum : ∀ n m, ∑ j ∈ Q n m, wc n m j = 1
  /-- (C1) -/
  norm_e : ∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3
  /-- (C1) -/
  dual_e' : ∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3
  /-- (C1) -/
  e'_e : ∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1
  /-- (C2) -/
  code_mazur : ∀ n m (T : X →L[𝕜] X),
    ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T
  /-- (C3) -/
  e'_e_ne : ∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
    ‖e' n' m' j' (e n m j)‖ ≤ η
  /-- (C4) base heads -/
  code_base : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η
  /-- (C4) residuals of the region -/
  code_res : ∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η
  /-- (C4) heads of the own representative -/
  code_rep : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η
  /-- (C5) uniform weak nullity -/
  e_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε
  /-- (C5) uniform weak-star nullity -/
  e'_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε

/-- A lift `ℓ = (n, m, k, j, σ)`: a cell `(n, m)`, a residual `k`, a code `j` and a sign. -/
structure Lift where
  n : ℕ
  m : ℕ
  k : ℕ
  j : ℕ
  σ : Bool
  deriving DecidableEq

namespace Lift

/-- The sign `s_σ = ± √γ`. -/
def sgn (γ : ℝ) (ℓ : Lift) : ℝ := if ℓ.σ then Real.sqrt γ else -Real.sqrt γ

/-- The coefficient `1 - t = 1_{k = k'} (1 - γ) + 1_{(m, j) = (m', j')} σ σ' γ` of the
comparison (blueprint §11.6). -/
def coef (γ : ℝ) (ℓ ℓ' : Lift) : ℝ :=
  (if ℓ.k = ℓ'.k then 1 - γ else 0) +
    (if ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j then (if ℓ.σ = ℓ'.σ then γ else -γ) else 0)

theorem abs_sgn (γ : ℝ) (ℓ : Lift) : |ℓ.sgn γ| = Real.sqrt γ := by
  unfold sgn
  split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg γ)
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg γ)]

theorem norm_sgn (γ : ℝ) (ℓ : Lift) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, abs_sgn]

theorem sgn_mul_self {γ : ℝ} (hγ : 0 ≤ γ) (ℓ : Lift) : ℓ.sgn γ * ℓ.sgn γ = γ := by
  unfold sgn
  split_ifs <;> simp [Real.mul_self_sqrt hγ]

end Lift

namespace Families

variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η)

/-- A lift is valid if its cell is active, its residual is allowed and its code exists. -/
def Valid (ℓ : Lift) : Prop := P.active ℓ.n ℓ.m ∧ ℓ.k ∈ F.Ra ℓ.n ℓ.m ∧ ℓ.j ∈ F.Q ℓ.n ℓ.m

/-- The lifted vector `Y_ℓ = A_c (x_c + u_{n,k} + s_σ e_{n,m,j})` (renorm:lift). -/
def Y (δ γ : ℝ) (ℓ : Lift) : X :=
  ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k + ((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j)

/-- The lifted functional `G_ℓ = A_c (f_c + β_c v_{n,k} + s_σ c_c e*_{n,m,j})` (renorm:lift). -/
def G (δ γ : ℝ) (ℓ : Lift) : StrongDual 𝕜 X :=
  ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k +
      (((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j)

/-- The set `U` of lifted vectors. -/
def U (δ γ : ℝ) : Set X := {y | ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y}

/-- The set `V` of lifted functionals. -/
def V (δ γ : ℝ) : Set (StrongDual 𝕜 X) := {g | ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g}

/-- The new norm `N' = N.perturb V U`, with unit ball `closed aconv ((B ∩ V°) ∪ U)` (§9). -/
def newNorm (δ γ : ℝ) : EquivNorm 𝕜 X := N.perturb (F.V δ γ) (F.U δ γ)

variable {θ s δ γ κ ξ : ℝ}

/-! ### Elementary bounds on the families -/

theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]

theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]

theorem norm_rep_add_u_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) :
    N ((P.rep n m).x + F.u n k) ≤ 1 + r := by
  have h1 := F.norm_base_add_u n k hk
  have h2 := (P.rep_sub_base h).1
  have heq : (P.rep n m).x + F.u n k =
      ((P.base n).x + F.u n k) + ((P.rep n m).x - (P.base n).x) := by abel
  rw [heq]
  exact (map_add_le_add N _ _).trans (by linarith)

theorem dual_rep_add_β_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) (γ : ℝ) :
    N.dual ((P.rep n m).f + P.β γ n m • F.v n k) ≤ 1 + r + 2 * ‖P.β γ n m - 1‖ := by
  have h1 := F.dual_base_add_v n k hk
  have h2 := (P.rep_sub_base h).2.1
  have h3 := F.dual_v_le hk
  have heq : (P.rep n m).f + P.β γ n m • F.v n k = ((P.base n).f + F.v n k) +
      ((P.rep n m).f - (P.base n).f) + (P.β γ n m - 1) • F.v n k := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine (map_add_le_add _ _ _).trans ?_
  refine (add_le_add (map_add_le_add _ _ _) le_rfl).trans ?_
  rw [map_smul_eq_mul]
  nlinarith [norm_nonneg (P.β γ n m - 1)]

/-! ### Leaves: size and pairing (blueprint §8.1, §8.2) -/

/-- **Size of the lifted vectors** (blueprint §8.1, leaf). -/
theorem norm_Y_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have he : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, Lift.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) (Real.sqrt_nonneg _)
  have hin := (map_add_le_add N _ _).trans (add_le_add hxu he)
  have hsq0 := Real.sqrt_nonneg γ
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + Real.sqrt γ * 3 ≤ 1 + δ / 20 := by linarith
  rw [Families.Y, N.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.nonneg _) (by linarith)).trans ?_
  nlinarith

/-- **Size of the lifted functionals** (blueprint §8.1, leaf). -/
theorem dual_G_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N.dual (F.G δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hfv := F.dual_rep_add_β_le hact (F.Ra_subset _ _ hk) γ
  have hβ := P.norm_β_sub_one_le_of_choice hC hact
  have hsq0 := Real.sqrt_nonneg γ
  have he : N.dual ((((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, Lift.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj) (N.dual.nonneg _) (by positivity)
  have hin := (map_add_le_add N.dual _ _).trans (add_le_add hfv he)
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + 2 * ‖P.β γ ℓ.n ℓ.m - 1‖ + Real.sqrt γ * 2 * 3 ≤ 1 + δ / 20 := by
    linarith
  rw [Families.G, N.dual.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.dual.nonneg _) (by linarith)).trans ?_
  nlinarith

/-- The pairing without the code terms (blueprint §8.2): the three cases `n = n'`, `n' < n`
(`Y` later) and `n < n'` (`G` later). -/
theorem norm_main_le (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hr1 : r ≤ 1) {b₁ : ℝ} {ℓ ℓ' : Lift}
    (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hβ : ‖P.β γ ℓ'.n ℓ'.m‖ ≤ 2)
    (hβ1 : ‖P.β γ ℓ'.n ℓ'.m - 1‖ ≤ b₁) :
    ‖((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
        ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)‖ ≤ 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * b₁ := by
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, -⟩ := hℓ
  obtain ⟨hact', hk', -⟩ := hℓ'
  dsimp only at hact hk hact' hk' hβ hβ1 ⊢
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hgood' := P.rep_good n' m' hact'
  obtain ⟨hx, -, -⟩ := P.rep_sub_base hact
  obtain ⟨-, hf', -⟩ := P.rep_sub_base hact'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have hf'1 : N.dual (P.rep n' m').f ≤ 1 - ρ := hgood'.2.2.1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (F.v_u_diag n k hkR)
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans hβ1
  have hr0 : 0 ≤ r := (N.nonneg _).trans hx.le
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  have hβmul : ∀ {t : 𝕜} {b : ℝ}, ‖t‖ ≤ b → ‖P.β γ n' m' * t‖ ≤ 2 * b := fun ht => by
    rw [norm_mul]
    exact mul_le_mul hβ ht (norm_nonneg _) zero_le_two
  have hfu : n' ≤ n → ‖(P.rep n' m').f (F.u n k)‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.base_f_u n k hkR n' hle
    have h2 := key ((P.rep n' m').f - (P.base n').f) (F.u n k) hf'.le hu
    have h3 : (P.rep n' m').f (F.u n k) =
        (P.base n').f (F.u n k) + ((P.rep n' m').f - (P.base n').f) (F.u n k) := by
      rw [sub_apply]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvx : n ≤ n' → ‖F.v n' k' (P.rep n m).x‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.v_base_x n' k' hkR' n hle
    have h2 := key (F.v n' k') ((P.rep n m).x - (P.base n).x) hv' hx.le
    have h3 : F.v n' k' (P.rep n m).x =
        F.v n' k' (P.base n).x + F.v n' k' ((P.rep n m).x - (P.base n).x) := by
      rw [map_sub]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvu : (n, k) ≠ (n', k') → ‖P.β γ n' m' * F.v n' k' (F.u n k)‖ ≤ 2 * η := fun hne =>
    hβmul (F.v_u_ne n k hkR n' k' hkR' hne)
  have hexp : ((P.rep n' m').f + P.β γ n' m' • F.v n' k') ((P.rep n m).x + F.u n k) =
      ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) := by
    simp only [add_apply, smul_apply, map_add, smul_eq_mul]
    ring
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · -- `G` later
    have h1 : ‖(P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)‖ ≤
        (1 - ρ) * (1 + r) := by
      rw [← map_add]
      exact key _ _ hf'1 (F.norm_rep_add_u_le hact hkR)
    have h2 := hβmul (hvx hlt.le)
    have h3 := hvu fun h => hlt.ne (congrArg Prod.fst h)
    rw [hexp]
    refine norm_add₃_le.trans ?_
    nlinarith [mul_nonneg hρ.le hr0]
  · -- same region
    have hfx : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * r := hfu le_rfl
    have h2 := hβmul (hvx le_rfl)
    rcases eq_or_ne k k' with rfl | hkk
    · -- same residual
      obtain ⟨hx', -, -⟩ := P.rep_sub_base hact'
      have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
        have heq : (P.rep n m).x - (P.rep n m').x =
            ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
        rw [heq]
        exact (map_sub_le_add N _ _).trans (by linarith)
      have hT1 : ‖(P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          1 - ρ + 2 * γ + 2 * r := by
        have heq : (P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c =
            (P.rep n m').a - (γ : 𝕜) * (P.rep n m').c +
              (P.rep n m').f ((P.rep n m).x - (P.rep n m').x) := by
          simp only [Param.c, map_sub]
          push_cast
          ring
        have h1 := key (P.rep n m').f _ (hf'1.trans (by linarith : 1 - ρ ≤ 1)) hxx
        have h3 : ‖(γ : 𝕜) * (P.rep n m').c‖ ≤ γ * 2 := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _)) hγ0
        rw [heq]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        linarith [hgood'.2.2.2.1]
      have hT4 : ‖P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          2 * η := by
        rw [← P.β_mul_base_c hρ γ hact', ← mul_sub]
        exact hβmul (F.v_u_diag n k hkR)
      have heq : ((P.rep n m').f (P.rep n m).x + (P.rep n m').f (F.u n k)) +
          P.β γ n m' * F.v n k (P.rep n m).x + P.β γ n m' * F.v n k (F.u n k) =
          ((P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) +
            (P.rep n m').f (F.u n k) + P.β γ n m' * F.v n k (P.rep n m).x +
            (P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) := by ring
      rw [hexp, heq]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
    · -- distinct residuals
      have h1 : ‖(P.rep n m').f (P.rep n m).x‖ ≤ (1 - ρ) * 1 :=
        key _ _ hf'1 (P.rep_isParam n m).bounds.1
      have h3 := hvu fun h => hkk (congrArg Prod.snd h)
      rw [hexp]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
  · -- `Y` later
    have hxn : N (P.rep n m).x ≤ 1 - ρ + r := by
      have h0 := (P.base_good n m hact).2.1
      have heq : (P.rep n m).x = (P.base n).x + ((P.rep n m).x - (P.base n).x) := by abel
      rw [heq]
      exact (map_add_le_add N _ _).trans (by linarith)
    have hg := F.dual_rep_add_β_le hact' hkR' γ
    have h1 := key _ _ (hg.trans (by linarith : 1 + r + 2 * ‖P.β γ n' m' - 1‖ ≤
      1 + r + 2 * b₁)) hxn
    have h2 := hfu hgt.le
    have h3 := hvu fun h => hgt.ne' (congrArg Prod.fst h)
    have heq : ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) =
        ((P.rep n' m').f + P.β γ n' m' • F.v n' k') (P.rep n m).x +
          (P.rep n' m').f (F.u n k) + P.β γ n' m' * F.v n' k' (F.u n k) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hexp, heq]
    refine norm_add₃_le.trans ?_
    have h4 : (r + 2 * b₁) * (1 - ρ + r) ≤ (r + 2 * b₁) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

/-- **Pairing** (blueprint §8.2, leaf): `|G_{ℓ'}(Y_ℓ)| ≤ 1` for all valid lifts. -/
theorem norm_G_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') : ‖F.G δ γ ℓ' (F.Y δ γ ℓ)‖ ≤ 1 := by
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hρs : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have hδs : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hss := Real.mul_self_sqrt hγ0
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  have hβ := P.norm_β_le_two hC hact'
  have hβ1 := P.norm_β_sub_one_le_of_choice hC hact'
  have hmain := F.norm_main_le hρ hγ0 hr1 ⟨hact, hk, hj⟩ ⟨hact', hk', hj'⟩ hβ hβ1
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  have hb' := (P.rep_isParam ℓ'.n ℓ'.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  obtain ⟨hA1', hA'⟩ := Param.A_mem hδ.le hb'.1 hb'.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hA0' : 0 ≤ Param.A N δ (P.rep ℓ'.n ℓ'.m) := by linarith
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  -- the four pieces
  have ht : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, Lift.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) hsq0
  have hw : N.dual ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, Lift.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj') (N.dual.nonneg _) (by positivity)
  have hg : N.dual ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k) ≤ 2 :=
    (F.dual_rep_add_β_le hact' (F.Ra_subset _ _ hk') γ).trans (by linarith)
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have h2 := key _ _ hg ht
  have h3 := key _ _ hw hxu
  have h4 := key _ _ hw ht
  have hGY : F.G δ γ ℓ' (F.Y δ γ ℓ) =
      ((Param.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) * (((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
        (((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j))) := by
    simp only [Families.G, Families.Y, smul_apply, map_smul, add_apply, map_add, smul_eq_mul]
    ring
  rw [hGY, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hA0,
    abs_of_nonneg hA0']
  have hX := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
    (add_le_add (add_le_add (add_le_add hmain h2) h3) h4)
  have hX' : 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * (3 * Real.sqrt γ / 1000) +
      2 * (Real.sqrt γ * 3) + Real.sqrt γ * 2 * 3 * (1 + r) +
      Real.sqrt γ * 2 * 3 * (Real.sqrt γ * 3) ≤ 1 - ρ + δ / 40 := by
    nlinarith
  have h5 := mul_le_mul hA (hX.trans hX') (norm_nonneg _) (by linarith)
  have h6 := mul_le_mul hA' h5 (by positivity) (by linarith)
  refine h6.trans ?_
  nlinarith [mul_pos hδ hδ, mul_pos hδ hρ]

/-! ### The new norm (blueprint §9) -/

theorem forall_V_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ g ∈ F.V δ γ, N.dual g ≤ 1 + 11 / 10 * δ := by
  rintro g ⟨ℓ, hℓ, rfl⟩
  exact F.dual_G_le hC hℓ

theorem forall_U_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ y ∈ F.U δ γ, N y ≤ 1 + 11 / 10 * δ := by
  rintro y ⟨ℓ, hℓ, rfl⟩
  exact F.norm_Y_le hC hℓ

/-- (N1) -/
theorem newNorm_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    F.newNorm δ γ (F.Y δ γ ℓ) ≤ 1 :=
  EquivNorm.perturb_le_one_of_mem_right (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩

/-- (N4) -/
theorem dual_newNorm_G_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    (F.newNorm δ γ).dual (F.G δ γ ℓ) ≤ 1 :=
  EquivNorm.dual_perturb_le_one_of_mem (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩
    (by
      rintro _ ⟨ℓ', hℓ', rfl⟩
      exact F.norm_G_Y_le_one hC hℓ' hℓ)

/-- (N5) -/
theorem newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    F.newNorm δ γ x ≤ (1 + 11 / 10 * δ) * N x :=
  EquivNorm.perturb_le_mul (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x

/-- (N5) -/
theorem le_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    N x ≤ (1 + 11 / 10 * δ) * F.newNorm δ γ x :=
  EquivNorm.le_mul_perturb (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x

/-- (N5) -/
theorem dist_newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) :=
  EquivNorm.dist_perturb_le (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C

/-- (N2) -/
theorem lt_or_exists_lt_of_lt_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) {x : X} {t : ℝ}
    (h : t < F.newNorm δ γ x) : t < N x ∨ ∃ g ∈ F.V δ γ, t < ‖g x‖ :=
  EquivNorm.lt_or_exists_lt_of_lt_perturb (F.forall_V_le hC) (F.forall_U_le hC) h

/-- (N3) -/
theorem exists_lt_of_lt_dual_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ)
    {f : StrongDual 𝕜 X} {t : ℝ} (h : t < (F.newNorm δ γ).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ F.V δ γ, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ F.U δ γ, t < ‖f u‖ :=
  EquivNorm.exists_lt_of_lt_dual_perturb (F.forall_V_le hC) (F.forall_U_le hC) h

end Families

end NormAttainment
