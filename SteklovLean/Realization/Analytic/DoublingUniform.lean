module

public import SteklovLean.Realization.Analytic.DoublingForceBall

@[expose] public section

/-! **lem:lift, lem:sheet, prop:matrixdouble and thm:reference uniformly on the force ball.** The constants are chosen before `d` and before the
force `F`, `|F| ≤ d²`. The data at `(d, F)` are those of the path that is regular except at `d`, where it has the balanced configuration with force
`F`; they depend only on this configuration (`pathData_congr`). -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
open SteklovLean.Realization.Finite (FiniteDoublingCoordinates doublingVarsigma doublingOffset finiteDoublingWaistScale regularPolygonDoublingCoordinates
  doublingSourceGamma IndependentDoublingForces)
local instance localInstance_0606f6ed_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {γ b : ℕ}

/-- What the statements of section 7 use of the balanced doubling data at one `d`: the cut radius `R`, the parameter `s`, the half lengths `S_e`, the
heights and angles of the centres, and the matrix `𝒢`. -/
structure DoublingData (γ b : ℕ) where
  R : ℝ
  s : ℝ
  len : Fin γ ⊕ Fin b → ℝ
  height : Fin γ → ℝ
  angleF : Fin γ → AddCircle (2 * Real.pi)
  angleH : Fin b → AddCircle (2 * Real.pi)
  matrix : Matrix (Fin γ ⊕ Fin b) (Fin γ ⊕ Fin b) ℝ

variable [NeZero γ] [NeZero b] {D D' : ℝ} {y y' : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)}

/-- The data of a path at `d`. -/
def pathData (h : IsDoublingPath D y) (d : ℝ) : DoublingData γ b where
  R := articleDoublingCutRadius (pathOffsets h) d
  s := articleDoublingReferenceLogScale (pathOffsets h) d
  len := articleDoublingReferenceNeckLength (pathOffsets h) (pathWaists h) d
  height := articleDoublingFullCentreHeight (pathOffsets h) d
  angleF := (pathFullAngles h).angle d
  angleH := (pathHalfAngles h).angle d
  matrix := articleDoublingGreenMatrix (pathOffsets h) (articleDoublingOmegaConjugatedPoleFieldRegularMatrix (pathFullPoles h) (pathHalfPoles h)) d

omit [NeZero γ] [NeZero b] in
theorem pathShift_congr {d : ℝ} (hy : y d = y' d) : pathShift y d = pathShift y' d := by
  funext i
  unfold pathShift
  rw [hy]

/-- The data at `d` depend only on the configuration at `d`. -/
theorem pathData_congr (h : IsDoublingPath D y) (h' : IsDoublingPath D' y') {d : ℝ} (hy : y d = y' d) : pathData h d = pathData h' d := by
  have h1 : (pathOffsets h).waistScale d = (pathOffsets h').waistScale d := by
    change finiteDoublingWaistScale (doublingVarsigma (y d)) d = finiteDoublingWaistScale (doublingVarsigma (y' d)) d
    rw [hy]
  have h2 : (pathOffsets h).shift d = (pathOffsets h').shift d := pathShift_congr hy
  have h3 : (pathFullAngles h).angle d = (pathFullAngles h').angle d := by
    funext i
    change ((SteklovLean.Realization.Finite.doublingAngle (y d) (residue γ i) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [hy]
    rfl
  have h4 : (pathHalfAngles h).angle d = (pathHalfAngles h').angle d := by
    funext i
    change ((SteklovLean.Realization.Finite.doublingBoundaryAngle (y d) (residue b i) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [hy]
    rfl
  have h5 : (pathWaists h).ratio d = (pathWaists h').ratio d := by
    change (Sum.elim (fun i => SteklovLean.Realization.Finite.doublingFullWeight (y d) (residue γ i))
      fun j => SteklovLean.Realization.Finite.doublingBoundaryWeight (y d) (residue b j)) = _
    rw [hy]
    rfl
  have h6 : articleDoublingFullCentreHeight (pathOffsets h) d = articleDoublingFullCentreHeight (pathOffsets h') d := by
    funext i
    unfold articleDoublingFullCentreHeight
    rw [h2]
  have hR : articleDoublingCutRadius (pathOffsets h) d = articleDoublingCutRadius (pathOffsets h') d := by
    unfold articleDoublingCutRadius
    rw [h1]
  have hs : articleDoublingReferenceLogScale (pathOffsets h) d = articleDoublingReferenceLogScale (pathOffsets h') d := by
    unfold articleDoublingReferenceLogScale
    rw [h1]
  have hl : articleDoublingReferenceNeckLength (pathOffsets h) (pathWaists h) d = articleDoublingReferenceNeckLength (pathOffsets h') (pathWaists h') d := by
    funext e
    unfold articleDoublingReferenceNeckLength
    rw [hs, h5]
  have hp : (pathFullPoles h).poleField d = (pathFullPoles h').poleField d := by
    funext j t θ
    change fullPoleFieldValue d (articleDoublingFullCentreHeight (pathOffsets h) d j) ((pathFullAngles h).angle d j) t θ =
      fullPoleFieldValue d (articleDoublingFullCentreHeight (pathOffsets h') d j) ((pathFullAngles h').angle d j) t θ
    rw [h6, h3]
  have hm : articleDoublingOmegaConjugatedPoleFieldRegularMatrix (pathFullPoles h) (pathHalfPoles h) d =
      articleDoublingOmegaConjugatedPoleFieldRegularMatrix (pathFullPoles h') (pathHalfPoles h') d := by
    have a1 : articleDoublingFullCentreHeight (pathFullPoles h).centres d = articleDoublingFullCentreHeight (pathFullPoles h').centres d := h6
    have a2 : (pathFullPoles h).angles.angle d = (pathFullPoles h').angles.angle d := h3
    have a3 : (pathHalfPoles h).angle d = (pathHalfPoles h').angle d := h4
    have a4 : (pathHalfPoles h).regularValue d = (pathHalfPoles h').regularValue d := by
      funext i j
      change (halfPolesOfAngles (pathHalfAngles h)).regularValue d i j = (halfPolesOfAngles (pathHalfAngles h')).regularValue d i j
      simp only [halfPolesOfAngles, h4]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedFullPoleRegularMatrix,
        articleDoublingFullPoleDiagonalRegularCoefficient, articleDoublingOmegaConjugatedFullPoleField, a1, a2, hp]
    · simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix, a1, a2, a3]
    · simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix,
        articleDoublingOmegaConjugatedFullPoleField, a3, hp]
    · simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix,
        articleDoublingHalfBoundaryPhysicalRegularMatrixEntry, a4]
      rfl
  unfold pathData
  rw [hR, hs, hl, h6, h3, h4]
  congr 1
  unfold articleDoublingGreenMatrix
  rw [hR, hm]

/-- The path that is regular except at `d`, where it is `z`. -/
def spikePath (d : ℝ) (z : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b) :=
  Function.update (fun _ => regularPolygonDoublingCoordinates γ b) d z

theorem spikePath_self (d : ℝ) (z : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) : spikePath d z d = z := by
  unfold spikePath
  rw [Function.update_self]

theorem spikePath_isPath {d : ℝ} (hd : 0 < d) (z : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) : IsDoublingPath 1 (spikePath d z) := by
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 ∧ spikePath d z x = regularPolygonDoublingCoordinates γ b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with x (h0 : 0 < x) (h1 : x < d) (h2 : x < 1)
    exact ⟨h0, h2, Function.update_of_ne h1.ne _ _⟩
  have hl {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div h0).mpr h1.le)
  refine ⟨one_pos, tendsto_const_nhds.congr' (he.mono fun x hx => hx.2.2.symm), he.mono fun x ⟨h0, h1, h2⟩ => ?_, he.mono fun x ⟨h0, h1, h2⟩ i => ?_⟩
  · have h3 : doublingVarsigma (regularPolygonDoublingCoordinates γ b) = -doublingSourceGamma γ b := rfl
    rw [h2, h3]
    unfold finiteDoublingWaistScale
    rw [Real.log_exp, neg_div, neg_add_cancel, abs_zero, one_mul]
    exact hl h0 h1
  · have h3 : doublingOffset (regularPolygonDoublingCoordinates γ b) i = 0 := rfl
    rw [h2, h3, abs_zero, one_mul]
    exact mul_nonneg h0.le (hl h0 h1)

/-- **The doubling data at the parameter `d` with force `F`.** -/
def forcedData (r : ℝ) {d : ℝ} (hd : 0 < d) (F : IndependentDoublingForces γ b) : DoublingData γ b :=
  pathData (spikePath_isPath hd (forcedCoordinates γ b r d F)) d


end Steklov.Realization.Analytic
