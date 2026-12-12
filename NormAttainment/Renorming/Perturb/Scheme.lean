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

/-! ### Leaves: size and pairing (blueprint §8.1, §8.2) -/

/-- **Size of the lifted vectors** (blueprint §8.1, leaf). -/
theorem norm_Y_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  sorry

/-- **Size of the lifted functionals** (blueprint §8.1, leaf). -/
theorem dual_G_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N.dual (F.G δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  sorry

/-- **Pairing** (blueprint §8.2, leaf): `|G_{ℓ'}(Y_ℓ)| ≤ 1` for all valid lifts. -/
theorem norm_G_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') : ‖F.G δ γ ℓ' (F.Y δ γ ℓ)‖ ≤ 1 := by
  sorry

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
