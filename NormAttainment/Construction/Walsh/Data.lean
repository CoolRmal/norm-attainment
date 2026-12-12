module

public import NormAttainment.Construction.Walsh.Choice

/-!
# The initial data on all levels

The label sets of `Level.lean` are enumerated by the index types `Fin (8 * 4 ^ t)`,
`Fin (4 ^ t)` and `Fin (4 ^ (t + 1))` of the interface `WalshData`. On every level `t ≥ T₀ = 16`
the columns `vSel t` are good (`exists_isGood`), and the column signs `epsSel (t + 1)` of level
`t + 1` are chosen after `vSel t` and `vSel (t + 1)` (`exists_isCrossGood`); below `T₀` the
choices are arbitrary. The rows `pW t i` and `qW t i` then satisfy all the conditions of
`WalshData T₀`.
-/

@[expose] public section

noncomputable section

namespace NormAttainment

namespace Walsh

/-- The rows of level `t`, enumerated. -/
def eRow (t : ℕ) : Row t ≃ Fin (8 * 4 ^ t) := Fintype.equivFinOfCardEq (card_row t)

/-- The columns of `P` on level `t`, enumerated. -/
def eLv (t : ℕ) : Lv t ≃ Fin (4 ^ t) := Fintype.equivFinOfCardEq (card_lv t)

/-- The columns of `Q` on level `t` (they lie on level `t + 1`), enumerated. -/
def eLvDx (t : ℕ) : Lv t × Dx ≃ Fin (4 ^ (t + 1)) := Fintype.equivFinOfCardEq (card_lv_dx t)

/-- A column of `P` on level `t + 1` as the column of `Q` of level `t` with the same index. -/
def link (t : ℕ) (y : Lv (t + 1)) : Lv t × Dx := (eLvDx t).symm (eLv (t + 1) y)

/-- The first level with the row and cross bounds. -/
abbrev T₀ : ℕ := 16

lemma exists_vSel (t : ℕ) : ∃ v : Lv t → Ex, T₀ ≤ t → IsGood v := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨v, hv⟩ := exists_isGood ht
    exact ⟨v, fun _ => hv⟩
  · exact ⟨0, fun h => absurd h ht⟩

/-- The columns of level `t`. -/
def vSel (t : ℕ) : Lv t → Ex := Classical.choose (exists_vSel t)

lemma isGood_vSel {t : ℕ} (ht : T₀ ≤ t) : IsGood (vSel t) :=
  Classical.choose_spec (exists_vSel t) ht

lemma exists_epsSel (t : ℕ) : ∃ ε : Lv (t + 1) → ZMod 2,
    T₀ ≤ t → IsCrossGood (vSel t) (vSel (t + 1)) (link t) ε := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨ε, hε⟩ := exists_isCrossGood ht (vSel t) (vSel (t + 1)) (link t)
    exact ⟨ε, fun _ => hε⟩
  · exact ⟨0, fun h => absurd h ht⟩

/-- The column signs of level `t`. -/
def epsSel : (t : ℕ) → Lv t → ZMod 2
  | 0 => 0
  | t + 1 => Classical.choose (exists_epsSel t)

lemma isCrossGood_epsSel {t : ℕ} (ht : T₀ ≤ t) :
    IsCrossGood (vSel t) (vSel (t + 1)) (link t) (epsSel (t + 1)) :=
  Classical.choose_spec (exists_epsSel t) ht

/-- The row `p_{t i}`: entries `± 2^{-t}` on level `t`. -/
def pW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : ℝ :=
  P (vSel t) (epsSel t) ((eRow t).symm i) ((eLv t).symm c)

/-- The row `q_{t i}`: entries `± 2^{-(t+1)}` on level `t + 1`. -/
def qW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) : ℝ :=
  Q (vSel t) ((eRow t).symm i) ((eLvDx t).symm c)

lemma pW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : pW t i c ^ 2 = 1 / 4 ^ t :=
  P_sq _ _ _ _

lemma qW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) :
    qW t i c ^ 2 = 1 / 4 ^ (t + 1) :=
  Q_sq _ _ _

lemma sum_pW_mul_pW (t : ℕ) (c c' : Fin (4 ^ t)) :
    ∑ i, pW t i c * pW t i c' = if c = c' then 8 else 0 := by
  simp only [pW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    P (vSel t) (epsSel t) r ((eLv t).symm c')), sum_P_mul_P]
  simp only [Equiv.apply_eq_iff_eq]

lemma sum_qW_mul_qW (t : ℕ) (c c' : Fin (4 ^ (t + 1))) :
    ∑ i, qW t i c * qW t i c' = if c = c' then 2 else 0 := by
  simp only [qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => Q (vSel t) r ((eLvDx t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_Q_mul_Q]
  simp only [Equiv.apply_eq_iff_eq]

lemma sum_pW_mul_qW (t : ℕ) (c : Fin (4 ^ t)) (c' : Fin (4 ^ (t + 1))) :
    ∑ i, pW t i c * qW t i c' = 0 := by
  simp only [pW, qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_P_mul_Q]

lemma abs_sum_pW_mul_pW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, pW t i c * pW t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW]
  rw [Equiv.sum_comp (eLv t).symm (fun x => P (vSel t) (epsSel t) ((eRow t).symm i) x *
    P (vSel t) (epsSel t) ((eRow t).symm i') x)]
  exact abs_sum_P_mul_P_le (isGood_vSel ht) _ ((eRow t).symm.injective.ne h)

lemma abs_sum_qW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, qW t i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [qW]
  rw [Equiv.sum_comp (eLvDx t).symm (fun y => Q (vSel t) ((eRow t).symm i) y *
    Q (vSel t) ((eRow t).symm i') y)]
  exact abs_sum_Q_mul_Q_le (isGood_vSel ht) ((eRow t).symm.injective.ne h)

lemma abs_sum_pW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) (i : Fin (8 * 4 ^ (t + 1)))
    (i' : Fin (8 * 4 ^ t)) :
    |∑ c, pW (t + 1) i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW, qW]
  rw [← Equiv.sum_comp (eLv (t + 1))]
  simp only [Equiv.symm_apply_apply]
  exact abs_sum_P_mul_Q_le (φ := link t) (isCrossGood_epsSel ht) _ _

end Walsh

end NormAttainment
