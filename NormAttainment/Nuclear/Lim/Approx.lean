module

public import NormAttainment.Nuclear.Defs

/-!
# Approximation in the stages of the limit pair

Helpers for `NormAttainment/Nuclear/Limit.lean` (blueprint `blueprint/Nuclear.md`, §5.4).

* `exists_mem_map_eq_norm_sub_lt`: a dense subspace `Z₀` of a normed space `Z` meets every fibre
  `T⁻¹(T z)` of a continuous linear map `T` into a finite-dimensional space arbitrarily close to
  `z`. Indeed `T(Z₀)` is finite-dimensional, hence closed, and dense in `T(Z)`, so it contains
  `T z`. A linear right inverse `σ : T(Z₀) → Z₀` of `T` is continuous (finite-dimensional
  domain). If `z'' ∈ Z₀` is close to `z`, then `z' = z'' - σ(T z'' - T z)` lies in `Z₀`, satisfies
  `T z' = T z`, and `‖z' - z‖ ≤ (1 + ‖σ‖ ‖T‖) ‖z'' - z‖`.
* `ofCols w`: the operator `ℓ₂ⁿ → X`, `h ↦ ∑ᵢ hᵢ wᵢ`, with columns `wᵢ`, of norm at most
  `∑ᵢ ‖wᵢ‖`.
* `exists_approx_pair`: let `X₀ = ⋃ₘ E m` and `Y₀ = ⋃ₘ F m` be dense, and let
  `U : ℓ₂ⁿ → X`, `V : ℓ₂ⁿ → Y` satisfy `b(Ueᵢ, Veⱼ) = 0`. Then there are pairs `U', V'` with the
  same property, arbitrarily close to `U, V`, whose columns lie in a common stage. First move each
  column `Veⱼ` into `Y₀` inside the fibre of `y ↦ (b(Ueᵢ, y))ᵢ` (so the new column `vⱼ` still
  annihilates `ran U`). Then move each column `Ueᵢ` into `X₀` inside the fibre of
  `x ↦ (b(x, vⱼ))ⱼ`, whose value at `Ueᵢ` is `0`. Finitely many vectors of the increasing union
  lie in a common stage. (This replaces the draft's correction of the columns of `V` by
  combinations of dual vectors `y₁, …, yₖ`: no matrix has to be inverted, because the second
  step keeps the already approximated columns `vⱼ` fixed.)
* `tendsto_sum_apply`: `∑ᵢ β(Ueᵢ, Veᵢ)` depends continuously on `(U, V)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear.Lim

section Fibre

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The image of a dense subspace under a continuous linear map into a finite-dimensional space
contains the whole image. -/
theorem map_mem_range_comp_subtypeL {Z₀ : Submodule ℝ Z} (hd : Dense (Z₀ : Set Z))
    (T : Z →L[ℝ] V) (z : Z) :
    T z ∈ LinearMap.range ((T.comp Z₀.subtypeL : Z₀ →L[ℝ] V) : Z₀ →ₗ[ℝ] V) := by
  set K := LinearMap.range ((T.comp Z₀.subtypeL : Z₀ →L[ℝ] V) : Z₀ →ₗ[ℝ] V)
  have hcl : IsClosed (K : Set V) := K.isClosed_of_finiteDimensional
  have hz : z ∈ closure (Z₀ : Set Z) := by rw [hd.closure_eq]; exact Set.mem_univ z
  have := map_mem_closure T.continuous hz (t := (K : Set V)) fun x hx => ⟨⟨x, hx⟩, rfl⟩
  rwa [hcl.closure_eq] at this

/-- **Approximation inside a fibre.** A dense subspace meets the fibre `T⁻¹(T z)` of a continuous
linear map `T` into a finite-dimensional space arbitrarily close to `z`. -/
theorem exists_mem_map_eq_norm_sub_lt {Z₀ : Submodule ℝ Z} (hd : Dense (Z₀ : Set Z))
    (T : Z →L[ℝ] V) (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' ∈ Z₀, T z' = T z ∧ ‖z' - z‖ < ε := by
  set f : Z₀ →L[ℝ] V := T.comp Z₀.subtypeL with hf
  set K := LinearMap.range (f : Z₀ →ₗ[ℝ] V) with hK
  have hTz : T z ∈ K := map_mem_range_comp_subtypeL hd T z
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have hfg : ∀ k : K, T (g k : Z) = k := fun k => by
    have h := congrArg (fun φ : K →L[ℝ] K => (φ k : V)) hg
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h
  set C : ℝ := 1 + ‖g‖ * ‖T‖ with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨z'', hz''Z, hz''⟩ := hd.exists_dist_lt z (div_pos hε hCpos)
  have hz''K : T z'' ∈ K := ⟨⟨z'', hz''Z⟩, rfl⟩
  set d : K := ⟨T z'' - T z, K.sub_mem hz''K hTz⟩ with hd'
  refine ⟨z'' - g d, Z₀.sub_mem hz''Z (g d).2, ?_, ?_⟩
  · rw [map_sub, hfg]
    simp [d]
  · have h1 : ‖(g d : Z)‖ ≤ ‖g‖ * (‖T‖ * ‖z'' - z‖) := by
      calc ‖(g d : Z)‖ = ‖g d‖ := rfl
        _ ≤ ‖g‖ * ‖d‖ := g.le_opNorm d
        _ = ‖g‖ * ‖T (z'' - z)‖ := by rw [map_sub]; rfl
        _ ≤ ‖g‖ * (‖T‖ * ‖z'' - z‖) := by gcongr; exact T.le_opNorm _
    have h2 : ‖z'' - z‖ < ε / C := by rwa [dist_comm, dist_eq_norm] at hz''
    have h3 : 0 ≤ ‖g‖ * ‖T‖ := by positivity
    calc ‖z'' - (g d : Z) - z‖ = ‖(z'' - z) - (g d : Z)‖ := by congr 1; abel
      _ ≤ ‖z'' - z‖ + ‖(g d : Z)‖ := norm_sub_le _ _
      _ ≤ C * ‖z'' - z‖ := by rw [hC]; nlinarith [norm_nonneg (z'' - z)]
      _ < C * (ε / C) := by gcongr
      _ = ε := by field_simp

end Fibre

section Cols

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The operator `ℓ₂ⁿ → X` with columns `w i`. -/
def ofCols {n : ℕ} (w : Fin n → X) : EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (w i)

theorem ofCols_apply {n : ℕ} (w : Fin n → X) (h : EuclideanSpace ℝ (Fin n)) :
    ofCols w h = ∑ i, h i • w i := by
  simp [ofCols]

@[simp] theorem ofCols_uvec {n : ℕ} (w : Fin n → X) (j : Fin n) : ofCols w (uvec j) = w j := by
  rw [ofCols_apply]
  simp [uvec]

theorem norm_ofCols_le {n : ℕ} (w : Fin n → X) : ‖ofCols w‖ ≤ ∑ i, ‖w i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    fun h => ?_
  rw [ofCols_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm ‖w i‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h i) (norm_nonneg _)

theorem norm_ofCols_le_of_lt {n : ℕ} {w : Fin n → X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ i, ‖w i‖ < δ / (n + 1)) : ‖ofCols w‖ ≤ δ := by
  refine (norm_ofCols_le w).trans ?_
  calc ∑ i, ‖w i‖ ≤ ∑ _i : Fin n, δ / (n + 1) := Finset.sum_le_sum fun i _ => (hw i).le
    _ = n * (δ / (n + 1)) := by simp
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end Cols

section Stages

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem mem_iSup_iff {E : ℕ → Submodule ℝ X} (hE : Monotone E) {x : X} :
    x ∈ (⨆ m, E m) ↔ ∃ m, x ∈ E m :=
  Submodule.mem_iSup_of_directed E hE.directed_le

theorem dense_iSup {E : ℕ → Submodule ℝ X} (hE : Monotone E)
    (hd : Dense (⋃ m, (E m : Set X))) : Dense ((⨆ m, E m : Submodule ℝ X) : Set X) := by
  rwa [Submodule.coe_iSup_of_directed E hE.directed_le]

/-- Finitely many vectors of the union of an increasing sequence of subspaces lie in all late
stages. -/
theorem eventually_forall_mem {E : ℕ → Submodule ℝ X} (hE : Monotone E) {ι : Type*} [Finite ι]
    {x : ι → X} (hx : ∀ i, ∃ m, x i ∈ E m) : ∀ᶠ m in atTop, ∀ i, x i ∈ E m :=
  Filter.eventually_all.2 fun i => by
    obtain ⟨m₀, hm₀⟩ := hx i
    exact Filter.eventually_atTop.2 ⟨m₀, fun m hm => hE hm hm₀⟩

end Stages

section Pair

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Approximation of annihilating pairs by annihilating pairs in the stages.** -/
theorem exists_approx_pair {b : X →L[ℝ] Y →L[ℝ] ℝ} {E : ℕ → Submodule ℝ X}
    {F : ℕ → Submodule ℝ Y} (hE : Monotone E) (hF : Monotone F)
    (hdE : Dense (⋃ m, (E m : Set X))) (hdF : Dense (⋃ m, (F m : Set Y))) {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (hUV : ∀ i j, b (U (uvec i)) (V (uvec j)) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U' : EuclideanSpace ℝ (Fin n) →L[ℝ] X) (V' : EuclideanSpace ℝ (Fin n) →L[ℝ] Y),
      (∀ᶠ m in atTop, (∀ i, U' (uvec i) ∈ E m) ∧ ∀ i, V' (uvec i) ∈ F m) ∧
      (∀ i j, b (U' (uvec i)) (V' (uvec j)) = 0) ∧ ‖U' - U‖ ≤ δ ∧ ‖V' - V‖ ≤ δ := by
  have hδ' : 0 < δ / (n + 1) := by positivity
  -- Step 1: move the columns of `V` into `⋃ F m`, keeping them in the annihilator of `ran U`.
  set T : Y →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i => b (U (uvec i)) with hT
  choose v hvF hvT hvn using fun j =>
    exists_mem_map_eq_norm_sub_lt (dense_iSup hF hdF) T (V (uvec j)) hδ'
  have hv0 : ∀ i j, b (U (uvec i)) (v j) = 0 := fun i j => by
    have := congrFun (hvT j) i
    simpa [T, hUV] using this
  -- Step 2: move the columns of `U` into `⋃ E m`, keeping them in the annihilator of the `v j`.
  set T' : X →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun j => b.flip (v j) with hT'
  choose u huE huT hun using fun i =>
    exists_mem_map_eq_norm_sub_lt (dense_iSup hE hdE) T' (U (uvec i)) hδ'
  have hu0 : ∀ i j, b (u i) (v j) = 0 := fun i j => by
    have := congrFun (huT i) j
    simpa [T', hv0] using this
  refine ⟨U + ofCols fun i => u i - U (uvec i), V + ofCols fun j => v j - V (uvec j), ?_,
    fun i j => by simpa using hu0 i j, ?_, ?_⟩
  · have h1 := eventually_forall_mem hE fun i => (mem_iSup_iff hE).1 (huE i)
    have h2 := eventually_forall_mem hF fun j => (mem_iSup_iff hF).1 (hvF j)
    refine (h1.and h2).mono fun m hm => ⟨fun i => ?_, fun j => ?_⟩
    · simpa using hm.1 i
    · simpa using hm.2 j
  · rw [add_sub_cancel_left]
    exact norm_ofCols_le_of_lt hδ.le hun
  · rw [add_sub_cancel_left]
    exact norm_ofCols_le_of_lt hδ.le hvn

/-- `∑ᵢ β(Ueᵢ, Veᵢ)` is continuous in `(U, V)`. -/
theorem tendsto_sum_apply (β : X →L[ℝ] Y →L[ℝ] ℝ) {n : ℕ} {ι : Type*} {l : Filter ι}
    {U : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] X} {V : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] Y}
    {U₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] X} {V₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] Y}
    (hU : Tendsto U l (𝓝 U₀)) (hV : Tendsto V l (𝓝 V₀)) :
    Tendsto (fun k => ∑ i, β (U k (uvec i)) (V k (uvec i))) l
      (𝓝 (∑ i, β (U₀ (uvec i)) (V₀ (uvec i)))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  have hu : Tendsto (fun k => U k (uvec i)) l (𝓝 (U₀ (uvec i))) :=
    ((ContinuousLinearMap.apply ℝ X (uvec i)).continuous.tendsto U₀).comp hU
  have hv : Tendsto (fun k => V k (uvec i)) l (𝓝 (V₀ (uvec i))) :=
    ((ContinuousLinearMap.apply ℝ Y (uvec i)).continuous.tendsto V₀).comp hV
  exact (β.continuous₂.tendsto (U₀ (uvec i), V₀ (uvec i))).comp (hu.prodMk_nhds hv)

end Pair

end NormAttainment.Nuclear.Lim
