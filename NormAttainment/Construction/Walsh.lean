module

public import Mathlib
public import NormAttainment.Construction.Walsh.Data

/-!
# The initial data of Section 2.1: Walsh matrices with small row correlations

For a level `t` write `M = 4 ^ t`. The construction places, on the neighbouring levels `t` and
`t + 1` (of sizes `M` and `4 M`), `8 M` pairs of rows

* `p t i` with `M` entries `± M^{-1/2}` (level `t`),
* `q t i` with `4 M` entries `± (4M)^{-1/2}` (level `t + 1`),

taken from `5 M` distinct columns of a Hadamard matrix of order `8 M` (Sylvester's Walsh matrix
after a column permutation), so that the columns are orthogonal (`col_pp`, `col_qq`, `col_pq`),
and with independent column signs on the `p` part. For `t ≥ t₀` the distinct rows are almost
orthogonal on each part (`row_pp`, `row_qq`), and the rows of `p (t + 1)` are almost orthogonal
to the rows of `q t` on their common level `t + 1` (`cross`). The bound is `N^{-1/4}` for rows
with `N` entries.

`exists_walshData` is proved by counting, with `T = 16`. Instead of a random column permutation
of Sylvester's matrix (as in the draft) we take random columns of a structured kind, for which
the products of two distinct rows are independent signs rather than a balanced arrangement:
label rows and columns of the Hadamard matrix of order `8 M` by `(ZMod 2)^{2t} × (ZMod 2)^3`,
take the graph `(x, v x)` of a random `v : (ZMod 2)^{2t} → (ZMod 2)^3` as the `M` columns of
`p` and the points `(x, v x + (1, d))`, `d ∈ (ZMod 2)^2`, as the `4 M` columns of `q`. The
inner products of distinct rows are then (up to the normalization and a bounded factor) the sums
`∑ x, (-1)^{b · x + c · v x}`, which vanish for `c = 0` and are Rademacher sums in `v` for
`c ≠ 0`. The Rademacher tail bound `#{|∑ ε_c a_c| ≥ λ} ≤ 2 · 2^N exp(-λ²/(2N))` (Chernoff's
method on the uniform measure, `Walsh/Tail.lean`) and a union bound give good columns on every
level `t ≥ 16`; for the cross condition the column signs of `p (t + 1)` are chosen at random in
the same way, after the columns of levels `t` and `t + 1` (`Walsh/Choice.lean`,
`Walsh/Data.lean`).
-/

@[expose] public section

noncomputable section

namespace NormAttainment

/-- The initial data on all levels, with the row-correlation bounds for `t ≥ t₀`. -/
structure WalshData (t₀ : ℕ) where
  /-- `p t i c`: entry `c` (on level `t`) of the row `p_{t i}`. -/
  p : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ t) → ℝ
  /-- `q t i c`: entry `c` (on level `t + 1`) of the row `q_{t i}`. -/
  q : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ (t + 1)) → ℝ
  p_sq : ∀ t i c, p t i c ^ 2 = 1 / 4 ^ t
  q_sq : ∀ t i c, q t i c ^ 2 = 1 / 4 ^ (t + 1)
  col_pp : ∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0
  col_qq : ∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0
  col_pq : ∀ t c c', ∑ i, p t i c * q t i c' = 0
  row_pp : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, p t i c * p t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ))
  row_qq : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, q t i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))
  cross : ∀ t, t₀ ≤ t → ∀ i i',
    |∑ c, p (t + 1) i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))

/-- The initial data exist on all sufficiently high levels. -/
theorem exists_walshData : ∃ T : ℕ, ∀ t₀, T ≤ t₀ → Nonempty (WalshData t₀) :=
  ⟨Walsh.T₀, fun _ ht₀ => ⟨{
    p := Walsh.pW
    q := Walsh.qW
    p_sq := Walsh.pW_sq
    q_sq := Walsh.qW_sq
    col_pp := Walsh.sum_pW_mul_pW
    col_qq := Walsh.sum_qW_mul_qW
    col_pq := Walsh.sum_pW_mul_qW
    row_pp := fun _ ht _ _ h => Walsh.abs_sum_pW_mul_pW_le (ht₀.trans ht) h
    row_qq := fun _ ht _ _ h => Walsh.abs_sum_qW_mul_qW_le (ht₀.trans ht) h
    cross := fun _ ht i i' => Walsh.abs_sum_pW_mul_qW_le (ht₀.trans ht) i i' }⟩⟩

end NormAttainment
