module

public import NormAttainment.Nuclear.Cx.Basic

/-!
# The copy of `ℓ₁(𝕜)` in a complexification

Blueprint `blueprint/Nuclear.md`, §9. Let `IsCxDecomp 𝕜 X Z ι` and let `j : ℓ₁(ℝ) → X` be a
linear isometry. For `a ∈ ℓ₁(𝕜)` let `Re a = (re aₖ)ₖ`, `Im a = (im aₖ)ₖ ∈ ℓ₁(ℝ)` and
`J a = ι (j (Re a)) + I ι (j (Im a))`.

* `J` is `𝕜`-linear: `Re (c a) = re c Re a - im c Im a`, `Im (c a) = im c Re a + re c Im a`
  and `IsCxDecomp.smul_decomp`.
* `‖a‖/2 ≤ ‖J a‖`: `‖Re a‖ = ‖j (Re a)‖ ≤ ‖J a‖`, and `‖Im a‖ ≤ ‖J a‖` (when `I = 0`,
  `Im a = 0`), while `‖a‖₁ ≤ ‖Re a‖₁ + ‖Im a‖₁` since `|aₖ| ≤ |re aₖ| + |im aₖ|`.
* `‖J a‖ ≤ ‖a‖`: `J (eₖ) = ι (j eₖ)` has norm `1`, so by linearity and continuity
  `J a = ∑ aₖ J eₖ` has norm `≤ ∑ |aₖ| = ‖a‖`. (The cruder bound `‖J a‖ ≤ ‖Re a‖ + ‖Im a‖`,
  enough for continuity, is not: it only gives `‖J a‖ ≤ 2 ‖a‖`.)
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Cx

section L1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real part of a sequence in `ℓ₁(𝕜)`. -/
def l1Re (a : lp (fun _ : ℕ => 𝕜) 1) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun k => RCLike.re (a k), (lp.memℓp a).re⟩

/-- The imaginary part of a sequence in `ℓ₁(𝕜)`. -/
def l1Im (a : lp (fun _ : ℕ => 𝕜) 1) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun k => RCLike.im (a k), (lp.memℓp a).im⟩

@[simp] theorem l1Re_apply (a : lp (fun _ : ℕ => 𝕜) 1) (k : ℕ) :
    l1Re a k = RCLike.re (a k) := rfl

@[simp] theorem l1Im_apply (a : lp (fun _ : ℕ => 𝕜) 1) (k : ℕ) :
    l1Im a k = RCLike.im (a k) := rfl

theorem l1Re_add (a b : lp (fun _ : ℕ => 𝕜) 1) : l1Re (a + b) = l1Re a + l1Re b :=
  lp.ext (funext fun k => by simp)

theorem l1Im_add (a b : lp (fun _ : ℕ => 𝕜) 1) : l1Im (a + b) = l1Im a + l1Im b :=
  lp.ext (funext fun k => by simp)

theorem l1Re_smul (c : 𝕜) (a : lp (fun _ : ℕ => 𝕜) 1) :
    l1Re (c • a) = RCLike.re c • l1Re a - RCLike.im c • l1Im a :=
  lp.ext (funext fun k => by
    rw [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
    simp [RCLike.mul_re])

theorem l1Im_smul (c : 𝕜) (a : lp (fun _ : ℕ => 𝕜) 1) :
    l1Im (c • a) = RCLike.im c • l1Re a + RCLike.re c • l1Im a :=
  lp.ext (funext fun k => by
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp [RCLike.mul_im]
    ring)

theorem norm_l1Re_le (a : lp (fun _ : ℕ => 𝕜) 1) : ‖l1Re a‖ ≤ ‖a‖ :=
  lp.norm_mono one_ne_zero fun k => RCLike.norm_re_le_norm (a k)

theorem norm_l1Im_le (a : lp (fun _ : ℕ => 𝕜) 1) : ‖l1Im a‖ ≤ ‖a‖ :=
  lp.norm_mono one_ne_zero fun k => RCLike.norm_im_le_norm (a k)

theorem norm_le_norm_l1Re_add (a : lp (fun _ : ℕ => 𝕜) 1) : ‖a‖ ≤ ‖l1Re a‖ + ‖l1Im a‖ := by
  have hp : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s => ?_
  have h1 := lp.sum_rpow_le_norm_rpow hp (l1Re a) s
  have h2 := lp.sum_rpow_le_norm_rpow hp (l1Im a) s
  simp only [ENNReal.toReal_one, Real.rpow_one] at h1 h2 ⊢
  calc ∑ i ∈ s, ‖a i‖ ≤ ∑ i ∈ s, (‖l1Re a i‖ + ‖l1Im a i‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := norm_ofReal_add_I_mul_le (𝕜 := 𝕜) (RCLike.re (a i)) (RCLike.im (a i))
        rw [mul_comm, RCLike.re_add_im] at this
        simpa only [l1Re_apply, l1Im_apply, Real.norm_eq_abs] using this
    _ = ∑ i ∈ s, ‖l1Re a i‖ + ∑ i ∈ s, ‖l1Im a i‖ := Finset.sum_add_distrib
    _ ≤ ‖l1Re a‖ + ‖l1Im a‖ := add_le_add h1 h2

theorem l1Im_eq_zero (hI : (RCLike.I : 𝕜) = 0) (a : lp (fun _ : ℕ => 𝕜) 1) : l1Im a = 0 :=
  lp.ext (funext fun k => by simp [RCLike.im_eq_zero hI])

end L1

namespace IsCxDecomp

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {ι : X → Z}

/-- `J a = ι (j (Re a)) + I ι (j (Im a))`. -/
def l1Map (hd : IsCxDecomp 𝕜 X Z ι) (j : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) :
    lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := fun a => ι (j (l1Re a)) + (RCLike.I : 𝕜) • ι (j (l1Im a))
      map_add' := fun a b => by
        rw [l1Re_add, l1Im_add, map_add, map_add, hd.map_add', hd.map_add', smul_add]
        abel
      map_smul' := fun c a => by
        rw [RingHom.id_apply, hd.smul_decomp, l1Re_smul, l1Im_smul, map_sub, map_add, map_smul,
          map_smul, map_smul, map_smul] }
    2 fun a => by
      calc ‖ι (j (l1Re a)) + (RCLike.I : 𝕜) • ι (j (l1Im a))‖ ≤ ‖j (l1Re a)‖ + ‖j (l1Im a)‖ :=
            hd.norm_le _ _
        _ ≤ ‖a‖ + ‖a‖ := by
            rw [j.norm_map, j.norm_map]
            exact add_le_add (norm_l1Re_le a) (norm_l1Im_le a)
        _ = 2 * ‖a‖ := by ring

theorem l1Map_apply (hd : IsCxDecomp 𝕜 X Z ι) (j : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X)
    (a : lp (fun _ : ℕ => 𝕜) 1) :
    hd.l1Map j a = ι (j (l1Re a)) + (RCLike.I : 𝕜) • ι (j (l1Im a)) := rfl

theorem l1Map_single (hd : IsCxDecomp 𝕜 X Z ι) (j : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) (k : ℕ)
    (t : 𝕜) : hd.l1Map j (lp.single 1 k t) = t • ι (j (lp.single 1 k 1)) := by
  have h1 : (lp.single 1 k t : lp (fun _ : ℕ => 𝕜) 1) = t • lp.single 1 k (1 : 𝕜) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hre : l1Re (lp.single 1 k (1 : 𝕜)) = lp.single 1 k (1 : ℝ) := by
    refine lp.ext (funext fun i => ?_)
    rw [l1Re_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have him : l1Im (lp.single 1 k (1 : 𝕜)) = 0 := by
    refine lp.ext (funext fun i => ?_)
    rw [l1Im_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [h1, map_smul, l1Map_apply, hre, him, map_zero, hd.zero, smul_zero, add_zero]

/-- **The copy of `ℓ₁(𝕜)`**: `‖a‖/2 ≤ ‖J a‖ ≤ ‖a‖`. -/
theorem exists_l1 (hd : IsCxDecomp 𝕜 X Z ι) (j : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] X) :
    ∃ J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] Z, ∀ a, ‖a‖ / 2 ≤ ‖J a‖ ∧ ‖J a‖ ≤ ‖a‖ := by
  refine ⟨hd.l1Map j, fun a => ⟨?_, ?_⟩⟩
  · have h1 : ‖l1Re a‖ ≤ ‖hd.l1Map j a‖ := by
      have := (hd.le_norm' (j (l1Re a)) (j (l1Im a))).1
      rwa [j.norm_map, ← l1Map_apply] at this
    have h2 : ‖l1Im a‖ ≤ ‖hd.l1Map j a‖ := by
      by_cases hI : (RCLike.I : 𝕜) = 0
      · rw [l1Im_eq_zero hI, norm_zero]
        exact norm_nonneg _
      · have := (hd.le_norm' (j (l1Re a)) (j (l1Im a))).2 hI
        rwa [j.norm_map, ← l1Map_apply] at this
    linarith [norm_le_norm_l1Re_add a]
  · have hnorm : ∀ k, ‖ι (j (lp.single 1 k (1 : ℝ)))‖ = 1 := fun k => by
      rw [hd.norm_map', j.norm_map, lp.norm_single (by norm_num), norm_one]
    have hterm : ∀ k, ‖hd.l1Map j (lp.single 1 k (a k))‖ = ‖a k‖ := fun k => by
      rw [l1Map_single, norm_smul, hnorm, mul_one]
    have hs : HasSum (fun k => hd.l1Map j (lp.single 1 k (a k))) (hd.l1Map j a) :=
      (hd.l1Map j).hasSum (lp.hasSum_single ENNReal.one_ne_top a)
    have hp : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
    have hsumm : Summable fun k => ‖a k‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using (lp.memℓp a).summable hp
    have hnorm_a : ‖a‖ = ∑' k, ‖a k‖ := by
      rw [lp.norm_eq_tsum_rpow hp]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    rw [← hs.tsum_eq, hnorm_a]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simpa only [hterm] using hsumm
    · simp only [hterm]

end IsCxDecomp

end NormAttainment.Nuclear.Cx
