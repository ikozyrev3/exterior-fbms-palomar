module

public import SteklovLean.Realization.Finite.LimitingDoublingResiduals

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The scaled original full regular expression splits into the exact background,
boundary, off-diagonal interior and regular diagonal contributions. -/
theorem finiteFullHeight_error_decomposition [DecidableEq I] {c d : ℝ}
    (hd : d ≠ 0) (sigma L : ℝ) (A : FiniteDoublingData c I J) (i : I) :
    let q := (A.fullPole i).1
    finiteDoublingFullHeightResidual sigma d A i -
      (sigma*A.fullWeight i+L*A.background+(∑ j, A.boundaryWeight j)/2) =
      A.background*(upsilon c q.1-L) +
      (∑ j, A.boundaryWeight j*(d*boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q-1/2)) +
      (∑ k ∈ Finset.univ.erase i, A.fullWeight k*(d*interiorCylinderPoleFieldExtension c (A.fullPole k) q)) +
      A.fullWeight i*(d*interiorCylinderPoleRegularPart c (A.fullPole i) q) -
      d*A.fullWeight i*Real.log (2*annulusRadius c q.1/A.fullWeight i) := by
  dsimp only
  unfold finiteDoublingFullHeightResidual
  rw [finiteDoublingFullRegularPart_expansion]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp only [← mul_assoc,← Finset.sum_mul]
  field_simp
  ring_nf
  simp only [mul_assoc,← Finset.mul_sum]
  ring

/-- Exact full height error, using the ORIGINAL own regular part and OTHER
native fields. The own singular extension never appears in the interaction sum. -/
theorem criticalFullHeight_error_decomposition [DecidableEq I]
    {d : ℝ} (hd : d ≠ 0) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+doublingOffset y i) (i : I) :
    let A := criticalFiniteDoublingData d y hdom
    let q := (A.fullPole i).1
    finiteDoublingFullHeightResidual (doublingVarsigma y) d A i -
      limitingDoublingFullHeight y i =
      doublingBackground y * (upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i)-2*realizationCriticalParameter 0) +
      (∑ j, doublingBoundaryWeight y j *
        (d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (A.boundaryAngle j) q-1/2)) +
      (∑ k ∈ Finset.univ.erase i, doublingFullWeight y k *
        (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d) (A.fullPole k) q)) +
      doublingFullWeight y i * (d*interiorCylinderPoleRegularPart (realizationCriticalParameter d) (A.fullPole i) q) -
      d*doublingFullWeight y i*Real.log (2*annulusRadius (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i)/doublingFullWeight y i) := by
  convert! finiteFullHeight_error_decomposition hd (doublingVarsigma y)
    (2*realizationCriticalParameter 0) (criticalFiniteDoublingData d y hdom) i using 1

/-- Exact boundary height error: the background cancels by the original
boundary value of upsilon, while all boundary and interior fields remain literal. -/
theorem finiteBoundaryHeight_error_decomposition [DecidableEq J] {c d : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : d ≠ 0)
    (sigma L : ℝ) (A : FiniteDoublingData c I J) (j : J) :
    let q := boundaryCylinderPoint c (A.boundaryAngle j)
    finiteDoublingBoundaryHeightResidual sigma d A j -
      (sigma*A.boundaryWeight j+A.background+L*(∑ k, A.boundaryWeight k)) =
      (∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*
        (d*boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q-L)) +
      (∑ i, A.fullWeight i*(d*interiorCylinderPoleFieldExtension c (A.fullPole i) q)) +
      A.boundaryWeight j*(d*boundaryCylinderPoleRegularPart c (A.boundaryAngle j) q-L) -
      d*A.boundaryWeight j*Real.log (2*c/A.boundaryWeight j) := by
  dsimp only
  unfold finiteDoublingBoundaryHeightResidual
  rw [finiteDoublingBoundaryRegularPart_expansion]
  have hb : (boundaryCylinderPoint c (A.boundaryAngle j)).1 = Real.artanh c := rfl
  rw [hb,upsilon_boundary hc hc1]
  have he := Finset.sum_erase_add (s := Finset.univ) (f := A.boundaryWeight) (Finset.mem_univ j)
  rw [← he]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp only [← mul_assoc,← Finset.sum_mul]
  field_simp
  ring_nf
  simp only [mul_assoc,← Finset.mul_sum]
  ring

/-- Literal boundary height error in the original critical coordinate family. -/
theorem criticalBoundaryHeight_error_decomposition [DecidableEq J]
    {d : ℝ} (hd : d ∈ Set.Ioo (0 : ℝ) 1) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+doublingOffset y i) (j : J) :
    let A := criticalFiniteDoublingData d y hdom
    let q := boundaryCylinderPoint (realizationCriticalParameter d) (A.boundaryAngle j)
    finiteDoublingBoundaryHeightResidual (doublingVarsigma y) d A j -
      limitingDoublingBoundaryHeight y j =
      (∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*
        (d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (A.boundaryAngle k) q-
          realizationCriticalParameter 0/2)) +
      (∑ i, doublingFullWeight y i*
        (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d) (A.fullPole i) q)) +
      doublingBoundaryWeight y j*(d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
        (A.boundaryAngle j) q-realizationCriticalParameter 0/2) -
      d*doublingBoundaryWeight y j*Real.log (2*realizationCriticalParameter d/doublingBoundaryWeight y j) := by
  have hc := realizationCriticalParameter_mem_Ioo hd
  convert! finiteBoundaryHeight_error_decomposition hc.1 hc.2 hd.1.ne'
    (doublingVarsigma y) (realizationCriticalParameter 0/2) (criticalFiniteDoublingData d y hdom) j using 1
  dsimp only [limitingDoublingBoundaryHeight,criticalFiniteDoublingData]
  simp only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

end SteklovLean.Realization.Finite


