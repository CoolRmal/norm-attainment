module

public import NormAttainment.Nuclear.Round
public import NormAttainment.Nuclear.Simultaneous
public import NormAttainment.Nuclear.Iter.Construction

/-!
# The iteration and the limit pair

Blueprint `blueprint/Nuclear.md`, §5.1 and §5.3 (draft, Section 5). Apply `RoundProperty` in
rounds `m = 0, 1, 2, …` (recursion on bundled finite stages), take the direct limit of the
isometric embeddings and complete (`X, Y : Type`), and transport every round property to the
limit: norming (from the norming summands and density), the requests, `g` on the stages, the
free summands, and the slack (compose the `η`-extensions between two stages, then Hahn–Banach).

## Files

* `Iter/DirectLimit.lean`: the completed direct limit of a sequence of linear isometries
  `ι k : E k → E (k + 1)` of real normed spaces. **Representation:** `Seq ι` is the submodule of
  `∀ k, E k` of sequences that eventually follow the maps (`x (k + 1) = ι k (x k)` for large `k`),
  with the seminorm given by the eventual value of `‖x k‖`; the limit is
  `UniformSpace.Completion (Seq ι)`, a Banach space in which sequences at distance zero are
  identified, so no quotient is formed by hand. `E k` embeds isometrically (zero before `k`, the
  images of `x` from `k` on), the union of the stages is dense, and the limit is separable when
  the stages are. Compatible contractive stage pairings extend to a pairing of norm `≤ 1` of the
  two limits (eventual value on `Seq ι × Seq ι'`, then extension to the completions). Norming on
  the limit follows from `(1 - 2⁻ʲ)`-norming on every stage `j`.
* `Iter/EtaExt.lean`: composition of `η`-extensions, `Slack` from an `η`-extension plus
  Hahn–Banach, invariance of `g` under linear isometric equivalence, and factorization of operators
  `ℓ₂ⁿ → X` with columns in an embedded stage.
* `Iter/Stages.lean`: the bundled stages (`Stage G`: two finite-dimensional spaces, a contractive
  pairing, `g ≤ G`), the output of a round (`Round`), and the recursion
  `stage (m + 1) = (round m).next` with `Classical.choice`. Also `M ≥ 0` (forced by
  `RoundProperty`).
* `Iter/Construction.lean`: the limit pair `X h, Y h`, the pairing, the stages `E m, F m` (ranges
  of the embeddings) and `J m`, and the proof of `IsConstruction`.

## Informal proof (adapted to the Lean statements)

Let `(E_m, F_m, b_m)` be the stage at the start of round `m` and `ι_m, ι'_m` the embeddings of
round `m`; `b_{m+1}(ι_m x, ι'_m y) = b_m(x, y)`. Let `X, Y` be the completed direct limits and `b`
the extension of the `b_m`; `‖b‖ ≤ 1` since `‖b_m‖ ≤ 1`, and `E m, F m` are the images of
`E_m, F_m`, finite-dimensional, increasing, with dense union.

* *Norming.* For `z ∈ E_k` and `c < ‖z‖` choose `j ≥ k` with `(1 - 2⁻ʲ) ‖z‖ > c`; round `j` gives
  `y ∈ F_{j+1}` of norm `≤ 1` with `b(z, y) ≥ (1 - 2⁻ʲ) ‖z‖`. For general `x ∈ X` approximate by
  such `z` within `δ = (‖x‖ - c)/3`. Same for `Y`.
* *`g`.* `E m` is isometric to `E_m`.
* *Requests.* Columns in `E m, F m` pull back to `U', V'` into `E_m, F_m` with the same norms and
  annihilation; round `m` gives the centre `(U₀, V₀)`, the certificate for all bilinear forms on
  `E_{m+1} × F_{m+1}` and `p` with values in `E_{m+1}`. Push forward; a bilinear form `β` on
  `X × Y` restricts to `E_{m+1} × F_{m+1}` with norm `≤ ‖β‖`, and `M ≥ 0`.
* *Slack.* The composite `E_m → E_{m'}` is an `η`-extension (composition, `η ≤ 1`). For `f` of
  norm `≤ 1` on `E m` extend `f` along it to `f''` on `E_{m'}` and then to `X` by Hahn–Banach. If
  `h` has norm `≤ 1` on `E m'` and vanishes on `E m`, split `z = x + ∑ wᵢ` up to `δ`; then
  `|(f' ± (1 - η) h)(z)| ≤ ‖x‖ + ∑ (η cᵢ + (1 - η) cᵢ) ≤ ‖z‖ + δ`.
* *Free maps.* `J m` is `J` of round `m` followed by the embedding of `E_{m+1}`; all its
  properties are isometric invariants (`x ∈ E m` is the image of `ι_m z`).

**Deviation.** The draft starts from `ℝ × ℝ` with `b(s, t) = s t`; we start from the zero spaces
(`g(0) ≤ G` is trivial, and no field of `IsConstruction` needs a nonzero first stage). Hence the
hypotheses `√3 ≤ G` and `0 ≤ η` are not needed; `η ≤ 1` is used for the slack.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace NormAttainment.Nuclear

-- The iteration starts from the zero spaces, so `hG : √3 ≤ G` and `hη : 0 ≤ η` are not needed.
set_option linter.unusedVariables false in
/-- **The limit pair** from the rounds. -/
theorem exists_construction_of_roundProperty {G M L η : ℝ} (hG : Real.sqrt 3 ≤ G) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (h : RoundProperty G M L η) :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace X ∧
      TopologicalSpace.SeparableSpace X ∧
      ∃ (b : X →L[ℝ] Y →L[ℝ] ℝ) (E : ℕ → Submodule ℝ X) (F : ℕ → Submodule ℝ Y)
        (J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X), IsConstruction b E F J G M L η :=
  ⟨Iter.X h, Iter.Y h, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Iter.pair h, Iter.Esub h, Iter.Fsub h, Iter.Jmap h, Iter.isConstruction h hη1⟩

/-- **Section 5 of the draft.** The pair `X, Y` with all the properties used in Sections 6–7. -/
theorem exists_construction :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y), CompleteSpace X ∧
      TopologicalSpace.SeparableSpace X ∧
      ∃ (b : X →L[ℝ] Y →L[ℝ] ℝ) (E : ℕ → Submodule ℝ X) (F : ℕ → Submodule ℝ Y)
        (J : ∀ m : ℕ, EuclideanSpace ℝ (Fin m) →L[ℝ] X) (G M L η : ℝ),
        1 ≤ G ∧ 0 ≤ M ∧ 1 ≤ L ∧ η < 1 ∧ IsConstruction b E F J G M L η := by
  obtain ⟨G, α, η, hG, hα, hα1, hη, hη1, hsim⟩ := exists_simProperty
  obtain ⟨X, Y, i1, i2, i3, i4, hc, hs, b, E, F, J, hC⟩ :=
    exists_construction_of_roundProperty hG hη hη1.le
      (roundProperty_of_simProperty hG hα hα1 hη hη1 hsim)
  refine ⟨X, Y, i1, i2, i3, i4, hc, hs, b, E, F, J, G, 4 * α⁻¹ ^ 2, 2 * α⁻¹, η, ?_, by positivity,
    ?_, hη1, hC⟩
  · have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · have : 1 ≤ α⁻¹ := one_le_inv₀ hα |>.2 hα1
    linarith

end NormAttainment.Nuclear
