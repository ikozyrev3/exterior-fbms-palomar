module

public import SteklovLean.MazetMendesLocalThickening

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionGaussFormula
end SteklovLean.HigherCodimensionImmersionGaussFormula
namespace SteklovLean.HigherCodimensionImmersionGaussTensoriality
end SteklovLean.HigherCodimensionImmersionGaussTensoriality
namespace SteklovLean.HigherCodimensionImmersionNormalProjection
end SteklovLean.HigherCodimensionImmersionNormalProjection
namespace SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
end SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
namespace SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry
end SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry

@[expose] public section

/-! # Actual second derivatives entering the Mazet–Mendes second fundamental form -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.MazetMendesSecondFundamentalForm
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesHalfCylinder MazetMendesParametrization MazetMendesManifoldDifferential MazetMendesLocalThickening
open HigherCodimensionImmersionSecondFundamentalFormSymmetry
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionNormalProjection


/-- Smooth ambient first time derivative on the original real cover. -/
theorem timeVector_contDiff (α : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ timeVector α p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ timeCoordinates α p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [timeCoordinates, MazetMendesProfiles.radialVelocity, MazetMendesProfiles.scale] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp h

/-- Smooth ambient first angular derivative on the original real cover. -/
theorem angleVector_contDiff (α : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angleVector α p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angleCoordinates α p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [angleCoordinates, MazetMendesProfiles.radius] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp h

/-- The time diagonal of the actual ordinary Hessian on the real cover. -/
theorem fderiv_timeVector_time (α : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ timeVector α q.1 q.2) p (1,0) =
      (MazetMendesSecondDerivatives.secondVector α p.1 p.2) := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ timeVector α q.1 q.2) p :=
    (timeVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact h.deriv.symm.trans (MazetMendesSecondDerivatives.time_second α p.1 p.2).deriv

/-- The angle diagonal is the negative time diagonal on the real cover. -/
theorem fderiv_angleVector_angle (α : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ angleVector α q.1 q.2) p (0,1) =
      -(MazetMendesSecondDerivatives.secondVector α p.1 p.2) := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ angleVector α q.1 q.2) p :=
    (angleVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact h.deriv.symm.trans (MazetMendesSecondDerivatives.angle_second α p.1 p.2).deriv

/-- The literal smooth affine change from standard model coordinates to
real cover coordinates has the expected actual derivative. -/
theorem hasFDerivAt_shiftCoordinates (x : Model2) :
    HasFDerivAt (fun y : Model2 ↦ (y 0, y 1))
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) x :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt).prodMk
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt

/-- Differentiability of the time first derivative in the standard model. -/
theorem differentiableAt_timeReading (α : ℝ) (x : Model2) :
    DifferentiableAt ℝ (fun y : Model2 ↦ timeVector α (y 0) (y 1)) x := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ timeVector α p.1 p.2)
      (x 0,x 1) := (timeVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ timeVector α p.1 p.2) ∘
      (fun y : Model2 ↦ (y 0,y 1))) x :=
    hf.comp x (hasFDerivAt_shiftCoordinates x).differentiableAt
  exact h

/-- Differentiability of the angle first derivative in the standard model. -/
theorem differentiableAt_angleReading (α : ℝ) (x : Model2) :
    DifferentiableAt ℝ (fun y : Model2 ↦ angleVector α (y 0) (y 1)) x := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleVector α p.1 p.2)
      (x 0,x 1) := (angleVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ angleVector α p.1 p.2) ∘
      (fun y : Model2 ↦ (y 0,y 1))) x :=
    hf.comp x (hasFDerivAt_shiftCoordinates x).differentiableAt
  exact h

/-- Time Hessian diagonal in standard model coordinates. -/
theorem fderiv_timeReading_time (α : ℝ) (x : Model2) :
    fderiv ℝ (fun y : Model2 ↦ timeVector α (y 0) (y 1)) x
      (EuclideanSpace.single 0 1) = (MazetMendesSecondDerivatives.secondVector α (x 0) (x 1)) := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ timeVector α p.1 p.2) (x 0,x 1) :=
    (timeVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_shiftCoordinates x)
  have heq : fderiv ℝ (fun y : Model2 ↦ timeVector α (y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ timeVector α p.1 p.2) (x 0,x 1)).comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) := h.fderiv
  rw [heq]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ timeVector α p.1 p.2) (x 0,x 1) (1,0) = _
  exact fderiv_timeVector_time α (x 0,x 1)

/-- Angular Hessian diagonal in standard model coordinates. -/
theorem fderiv_angleReading_angle (α : ℝ) (x : Model2) :
    fderiv ℝ (fun y : Model2 ↦ angleVector α (y 0) (y 1)) x
      (EuclideanSpace.single 1 1) = -(MazetMendesSecondDerivatives.secondVector α (x 0) (x 1)) := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleVector α p.1 p.2) (x 0,x 1) :=
    (angleVector_contDiff α).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_shiftCoordinates x)
  have heq : fderiv ℝ (fun y : Model2 ↦ angleVector α (y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ angleVector α p.1 p.2) (x 0,x 1)).comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) := h.fderiv
  rw [heq]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ angleVector α p.1 p.2) (x 0,x 1) (0,1) = _
  exact fderiv_angleVector_angle α (x 0,x 1)

/-- The genuine time diagonal of the within Hessian on the model half-space. -/
theorem readingHessian_time (α : ℝ) (x : Model2)
    (hx : x ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading α) y
      (EuclideanSpace.single 0 1)) (Set.range (𝓡∂ 2)) x (EuclideanSpace.single 0 1) =
      (MazetMendesSecondDerivatives.secondVector α (x 0) (x 1)) := by
  have hfirst : Set.EqOn
      (fun y : Model2 ↦ fderiv ℝ (reading α) y (EuclideanSpace.single 0 1))
      (fun y : Model2 ↦ timeVector α (y 0) (y 1))
      (Set.range (𝓡∂ 2)) := by
    intro y _
    change fderiv ℝ (fun z : Model2 ↦ position α (z 0) (z 1)) y
      (EuclideanSpace.single 0 1) = _
    simpa using reading_fderiv α y
      (EuclideanSpace.single 0 1)
  rw [fderivWithin_congr' hfirst hx,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x hx)
      (differentiableAt_timeReading α x)]
  exact fderiv_timeReading_time α x

/-- The genuine angular diagonal is the negative time diagonal. -/
theorem readingHessian_angle (α : ℝ) (x : Model2)
    (hx : x ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading α) y
      (EuclideanSpace.single 1 1)) (Set.range (𝓡∂ 2)) x (EuclideanSpace.single 1 1) =
      -(MazetMendesSecondDerivatives.secondVector α (x 0) (x 1)) := by
  have hfirst : Set.EqOn
      (fun y : Model2 ↦ fderiv ℝ (reading α) y (EuclideanSpace.single 1 1))
      (fun y : Model2 ↦ angleVector α (y 0) (y 1))
      (Set.range (𝓡∂ 2)) := by
    intro y _
    change fderiv ℝ (fun z : Model2 ↦ position α (z 0) (z 1)) y
      (EuclideanSpace.single 1 1) = _
    simpa using reading_fderiv α y
      (EuclideanSpace.single 1 1)
  rw [fderivWithin_congr' hfirst hx,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x hx)
      (differentiableAt_angleReading α x)]
  exact fderiv_angleReading_angle α x


end SteklovLean.MazetMendesSecondFundamentalForm


