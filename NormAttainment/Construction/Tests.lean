module

public import NormAttainment.Construction.Space
public import NormAttainment.Defs

/-!
# Test families and block suprema (Section 2.4 of the draft)

Definitions used to state (low:four), (low:select), (low:one) and (low:ind):

* `BlockTest`: a block of a record together with the free parameters `r, R, θ` of
  (low:record); `BlockTest.Valid S B n`: the record is valid over `V`, the block has label `n`
  and the parameters satisfy `1 ≤ r ≤ n`, `R ⊆ {0, …, n - 1}`, `|R| ≤ r`, `θ = ±1` on `R`.
  `B.eval n y = D_n^{-1} r^{-p_n} |∑_{j ∈ R} θ_j d_j(y)|` is `|Q_n(y)|`.
* `TestFamily`: the labels, rule and record data of (low:record), leaving `r, R, θ` and the
  coefficients free; `TestFamily.blockSup S F n y` is `P_n^A(y) = sup_{r,R,θ} |w_n Q_n(y)|`.
* `weakSup S n y` is `P_n^0(y)`: the supremum with the weak weight over all data at `n`.
* `rootSup S K y` is `R_K(y)`: the supremum of `‖(P_n^A(y))_{n ∈ A}‖_4` over the strong
  families consisting of all the blocks of one record of root `K`.
* `SelectCondition S m P x`: the conclusion (low:select) for `m` vectors `x_i` and the cut `P`.

All suprema are over families that are bounded (`|d_j(y)| ≤ ‖y‖` for entries over `V`), and
empty suprema are `0`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment.Construction

variable (𝕜 : Type*) [RCLike 𝕜]

/-- A block of a record with the free parameters `r, R, θ` of (low:record). -/
structure BlockTest where
  record : Record 𝕜
  blk : ℕ
  r : ℕ
  R : Finset ℕ
  θ : ℕ → 𝕜

/-- The labels, rule and record data of (low:record), leaving `r, R, θ` and the coefficients
free. -/
structure TestFamily where
  strong : Bool
  A : Finset ℕ
  record : ℕ → Record 𝕜
  blk : ℕ → ℕ

variable {𝕜} (S : Setup)

/-- A valid block test at label `n`. -/
structure BlockTest.Valid (B : BlockTest 𝕜) (n : ℕ) : Prop where
  record_valid : B.record.Valid S (V 𝕜 S)
  blk_lt : B.blk < B.record.root
  label_eq : B.record.label S B.blk = n
  r_pos : 1 ≤ B.r
  r_le : B.r ≤ n
  R_sub : B.R ⊆ Finset.range n
  card_R : B.R.card ≤ B.r
  θ_sign : ∀ j ∈ B.R, B.θ j = 1 ∨ B.θ j = -1

/-- `|Q_n(y)| = D_n^{-1} r^{-p_n} |∑_{j ∈ R} θ_j d_j(y)|` for a block test at label `n`. -/
def BlockTest.eval (B : BlockTest 𝕜) (n : ℕ) (y : Space 𝕜 S) : ℝ :=
  qCoef n B.r * ‖∑ j ∈ B.R, B.θ j * toDual 𝕜 S (B.record.entry B.blk j).d y‖

/-- A valid test family: every record is valid over `V`, `blk n` is the index of the block of
label `n` in `record n`, and under the strong rule all blocks of one root come from the same
record. -/
structure TestFamily.Valid (F : TestFamily 𝕜) : Prop where
  record_valid : ∀ n ∈ F.A, (F.record n).Valid S (V 𝕜 S)
  blk_lt : ∀ n ∈ F.A, F.blk n < (F.record n).root
  label_eq : ∀ n ∈ F.A, (F.record n).label S (F.blk n) = n
  strong_rule : F.strong = true → ∀ n ∈ F.A, ∀ n' ∈ F.A,
    (F.record n).root = (F.record n').root → F.record n = F.record n'

/-- The weight `w_n` of a test family. -/
def TestFamily.weight (F : TestFamily 𝕜) (n : ℕ) : ℝ :=
  if F.strong then sL (F.record n).root else tL (F.record n).root

/-- `P_n^A(y) = sup_{r,R,θ} |w_n Q_n(y)|`. -/
def TestFamily.blockSup (F : TestFamily 𝕜) (n : ℕ) (y : Space 𝕜 S) : ℝ :=
  ⨆ B : {B : BlockTest 𝕜 // B.Valid S n ∧ B.record = F.record n ∧ B.blk = F.blk n},
    F.weight n * B.1.eval S n y

/-- `P_n^0(y)`: the supremum of `t_{K(n)} |Q_n(y)|` over all data at the label `n`. -/
def weakSup (n : ℕ) (y : Space 𝕜 S) : ℝ :=
  ⨆ B : {B : BlockTest 𝕜 // B.Valid S n}, tL B.1.record.root * B.1.eval S n y

/-- The supremum of `s_K |Q_n(y)|` over the parameters `r, R, θ` at block `k` of the record
`ρ` (with `n` the label of the block). -/
def recordBlockSup (ρ : Record 𝕜) (k : ℕ) (y : Space 𝕜 S) : ℝ :=
  ⨆ B : {B : BlockTest 𝕜 // B.Valid S (ρ.label S k) ∧ B.record = ρ ∧ B.blk = k},
    sL ρ.root * B.1.eval S (ρ.label S k) y

/-- `R_K(y)`: the supremum of `‖(P_n^A(y))_{n ∈ A}‖_4` over the strong families consisting of
all the blocks of one record of root `K` (the labels of the blocks of a valid record are
distinct, `Record.Valid.label_strictMonoOn`). -/
def rootSup (K : ℕ) (y : Space 𝕜 S) : ℝ :=
  ⨆ ρ : {ρ : Record 𝕜 // ρ.Valid S (V 𝕜 S) ∧ ρ.root = K},
    (∑ k ∈ Finset.range K, recordBlockSup S ρ.1 k y ^ 4) ^ (1 / 4 : ℝ)

/-- The conclusion of (low:select) for `m` vectors `x_i` and the cut `P = P(m)`: for every
test family, on its labels `n` with `τ_n > P`, `P_n^A(x_i) = β_{in} + e_{in}` with nonnegative
`β, e`, `‖β_i‖_4 ≤ δ_m = D_m^{-1/2}`, `‖e_i‖_4 ≤ 1` and pairwise disjoint supports of the `e_i`
(the decomposition may depend on the family). -/
def SelectCondition (m P : ℕ) (x : Fin m → Space 𝕜 S) : Prop :=
  ∀ F : TestFamily 𝕜, F.Valid S → ∃ β e : Fin m → ℕ → ℝ,
    (∀ i n, 0 ≤ β i n ∧ 0 ≤ e i n) ∧
    (∀ i, ∀ n ∈ F.A, P < tauN n → F.blockSup S n (x i) = β i n + e i n) ∧
    (∀ i, ∑ n ∈ F.A.filter (fun n => P < tauN n), β i n ^ 4 ≤ (DN m ^ (-(1 / 2 : ℝ))) ^ 4) ∧
    (∀ i, ∑ n ∈ F.A.filter (fun n => P < tauN n), e i n ^ 4 ≤ 1) ∧
    (∀ i i', i ≠ i' → ∀ n, e i n = 0 ∨ e i' n = 0)

/-- A sequence of atoms is *escaping* if the left endpoints of the assigned intervals tend to
infinity. -/
def Escaping (v : ℕ → ↥(V 𝕜 S)) : Prop :=
  Filter.Tendsto (fun i => (v i).1.I.lo) Filter.atTop Filter.atTop

/-- The norm-closed span `Y` of the atoms in `X*`. -/
def atomSpan : Submodule 𝕜 (StrongDual 𝕜 (Space 𝕜 S)) :=
  (Submodule.span 𝕜 (Set.range (atomEval 𝕜 S))).topologicalClosure

/-- Finitely supported vectors `x_i` (`i < k`) with successive support intervals. -/
def SuccessiveSupports {k : ℕ} (x : Fin k → ℕ →₀ 𝕜) : Prop :=
  ∃ K : Fin k → LevelInterval, (∀ i, (x i).support ⊆ (K i).coords S.t₀) ∧
    ∀ i i', i < i' → (K i).Precedes (K i')

end NormAttainment.Construction
