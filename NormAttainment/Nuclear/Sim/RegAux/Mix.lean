module

public import NormAttainment.Nuclear.Sim.RegAux.Uniform
public import NormAttainment.Nuclear.Nuc.Cube

/-!
# Averages over the product spaces of `exists_moments`

Helpers for the proof of `exists_moments` (`Sim/Moments.lean`), on uniform finite product
spaces (the uniform measure on a product is the product of the uniform measures):

* `avg_drop`, `l1Norm_drop`, `l2Norm_drop`: a function of `(a, x)` alone has the same average,
  `L₁` norm and `L₂` norm on `A × (X × Y)` as on `A × X`.
* `avg_sgn_mul`: an independent sign `σ` has mean zero, `𝔼 σ g = 0`.
* `avg_mix_moment`, `avg_mix_tensor`: for an independent sign `σ`,
  `𝔼 u (z + σ t) = 𝔼 u z` and `𝔼 (x + σ y)(z + σ t) = 𝔼 x z + 𝔼 y t` (as `σ² = 1`).
* `avg_mul_add_mean_zero`, `avg_add_mean_zero_mul`: adding an independent term `γ` with
  `𝔼 γ = 0` does not change `𝔼 u f`, since `𝔼 u γ = 𝔼 u 𝔼 γ = 0`.
* `hasDistortion_of`: the distortion of `H + T(Y)` (`H` the span of the coordinate signs) from
  a bound for the functions `∑ vᵢ εᵢ + T y`, which are exactly the elements of `H + T(Y)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace NormAttainment.Nuclear.Sim.RegAux

section Drop

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y] [Nonempty Y]

/-- Dropping an unused last factor does not change the average. -/
theorem avg_drop (g : A × X → ℝ) :
    avg (fun ω : A × (X × Y) => g (ω.1, ω.2.1)) = avg g := by
  rw [avg_prod, avg_prod g]
  congr 1
  funext a
  exact avg_fst (β := Y) (fun x => g (a, x))

theorem l1Norm_drop (g : A × X → ℝ) :
    l1Norm (fun ω : A × (X × Y) => g (ω.1, ω.2.1)) = l1Norm g :=
  avg_drop (fun p => |g p|)

theorem l2Norm_drop (g : A × X → ℝ) :
    l2Norm (fun ω : A × (X × Y) => g (ω.1, ω.2.1)) = l2Norm g :=
  congrArg Real.sqrt (avg_drop (Y := Y) (fun p => g p ^ 2))

/-- Adding an independent mean-zero term does not change `𝔼 u f`. -/
theorem avg_mul_add_mean_zero (u f : A × X → ℝ) (γ : Y → ℝ) (hγ : avg γ = 0) :
    avg (fun ω : A × (X × Y) => u (ω.1, ω.2.1) * (f (ω.1, ω.2.1) + γ ω.2.2)) =
      avg (fun ω : A × X => u ω * f ω) := by
  have h1 : (fun ω : A × (X × Y) => u (ω.1, ω.2.1) * (f (ω.1, ω.2.1) + γ ω.2.2)) =
      fun ω => u (ω.1, ω.2.1) * f (ω.1, ω.2.1) + u (ω.1, ω.2.1) * γ ω.2.2 := by
    funext ω
    ring
  have h2 : avg (fun ω : A × (X × Y) => u (ω.1, ω.2.1) * γ ω.2.2) = 0 := by
    have h3 : ∀ a, avg (fun p : X × Y => u (a, p.1) * γ p.2) = 0 := by
      intro a
      have h4 : ∀ x, avg (fun y : Y => u (a, x) * γ y) = 0 := fun x => by
        rw [avg_mul_left, hγ, mul_zero]
      rw [avg_prod]
      simp only [h4, avg_zero']
    rw [avg_prod]
    simp only [h3, avg_zero']
  rw [h1, avg_add', avg_drop (fun ω : A × X => u ω * f ω), h2, add_zero]

/-- Adding an independent mean-zero term does not change `𝔼 f u`. -/
theorem avg_add_mean_zero_mul (u f : A × X → ℝ) (γ : Y → ℝ) (hγ : avg γ = 0) :
    avg (fun ω : A × (X × Y) => (f (ω.1, ω.2.1) + γ ω.2.2) * u (ω.1, ω.2.1)) =
      avg (fun ω : A × X => f ω * u ω) := by
  calc avg (fun ω : A × (X × Y) => (f (ω.1, ω.2.1) + γ ω.2.2) * u (ω.1, ω.2.1))
      = avg (fun ω : A × (X × Y) => u (ω.1, ω.2.1) * (f (ω.1, ω.2.1) + γ ω.2.2)) := by
        congr 1
        funext ω
        ring
    _ = avg (fun ω : A × X => u ω * f ω) := avg_mul_add_mean_zero u f γ hγ
    _ = avg (fun ω : A × X => f ω * u ω) := by
        congr 1
        funext ω
        ring

end Drop

section Sign

variable {A Ω : Type*} [Fintype A] [Fintype Ω]

/-- An independent sign has mean zero. -/
theorem avg_sgn_mul (g : Ω → ℝ) : avg (fun x : Ω × Bool => sgn x.2 * g x.1) = 0 := by
  have h : ∀ o : Ω, avg (fun β : Bool => sgn β * g o) = 0 := by
    intro o
    rw [avg_bool]
    simp
  rw [avg_prod]
  simp only [h, avg_zero']

/-- `𝔼 u (z + σ t) = 𝔼 u z` for an independent sign `σ`. -/
theorem avg_mix_moment [Nonempty Ω] (u z : A → ℝ) (t : Ω → ℝ) :
    avg (fun ω : A × (Ω × Bool) => u ω.1 * (z ω.1 + sgn ω.2.2 * t ω.2.1)) =
      avg (fun a => u a * z a) := by
  have h1 : (fun ω : A × (Ω × Bool) => u ω.1 * (z ω.1 + sgn ω.2.2 * t ω.2.1)) =
      fun ω => u ω.1 * z ω.1 + u ω.1 * (sgn ω.2.2 * t ω.2.1) := by
    funext ω
    ring
  have h2 : avg (fun ω : A × (Ω × Bool) => u ω.1 * (sgn ω.2.2 * t ω.2.1)) = 0 := by
    have h3 : ∀ a, avg (fun x : Ω × Bool => u a * (sgn x.2 * t x.1)) = 0 := by
      intro a
      rw [avg_mul_left, avg_sgn_mul, mul_zero]
    rw [avg_prod]
    simp only [h3, avg_zero']
  rw [h1, avg_add', avg_fst (β := Ω × Bool) (fun a => u a * z a), h2, add_zero]

/-- `𝔼 (x + σ y)(z + σ t) = 𝔼 x z + 𝔼 y t` for an independent sign `σ`. -/
theorem avg_mix_tensor [Nonempty A] [Nonempty Ω] (x z : A → ℝ) (y t : Ω → ℝ) :
    avg (fun ω : A × (Ω × Bool) =>
        (x ω.1 + sgn ω.2.2 * y ω.2.1) * (z ω.1 + sgn ω.2.2 * t ω.2.1)) =
      avg (fun a => x a * z a) + avg (fun o => y o * t o) := by
  have h1 : (fun ω : A × (Ω × Bool) =>
        (x ω.1 + sgn ω.2.2 * y ω.2.1) * (z ω.1 + sgn ω.2.2 * t ω.2.1)) =
      fun ω => (x ω.1 * z ω.1 + sgn ω.2.2 * (x ω.1 * t ω.2.1 + y ω.2.1 * z ω.1)) +
        y ω.2.1 * t ω.2.1 := by
    funext ω
    have hs := sgn_mul_self ω.2.2
    linear_combination (y ω.2.1 * t ω.2.1) * hs
  have h2 : avg (fun ω : A × (Ω × Bool) =>
      sgn ω.2.2 * (x ω.1 * t ω.2.1 + y ω.2.1 * z ω.1)) = 0 := by
    have h3 : ∀ a, avg (fun p : Ω × Bool => sgn p.2 * (x a * t p.1 + y p.1 * z a)) = 0 :=
      fun a => avg_sgn_mul (fun o => x a * t o + y o * z a)
    rw [avg_prod]
    simp only [h3, avg_zero']
  have h3 : avg (fun ω : A × (Ω × Bool) => y ω.2.1 * t ω.2.1) = avg (fun o => y o * t o) := by
    rw [avg_snd (α := A) (fun p : Ω × Bool => y p.1 * t p.1),
      avg_fst (β := Bool) (fun o => y o * t o)]
  rw [h1, avg_add', avg_add', avg_fst (β := Ω × Bool) (fun a => x a * z a), h2, h3, add_zero]

end Sign

/-- **Distortion of `H + T(Y)`** from a bound on the functions `∑ vᵢ εᵢ + T y`. -/
theorem hasDistortion_of {n : ℕ} {Ω₀ : Type*} [Fintype Ω₀] {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] (T : Y →ₗ[ℝ] ((Fin n → Bool) × Ω₀ → ℝ)) {D : ℝ}
    (h : ∀ (v : Fin n → ℝ) (y : Y), l2Norm (fun ω => ∑ i, v i * rad i ω.1 + T y ω) ≤
      D * l1Norm (fun ω => ∑ i, v i * rad i ω.1 + T y ω)) :
    HasDistortion (signSpan n Ω₀ ⊔ LinearMap.range T) D := by
  intro f hf
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 ht
  have hfun : (∑ i, v i • fun ω : (Fin n → Bool) × Ω₀ => rad i ω.1) + T y =
      fun ω => ∑ i, v i * rad i ω.1 + T y ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [hfun]
  exact h v y

end NormAttainment.Nuclear.Sim.RegAux
