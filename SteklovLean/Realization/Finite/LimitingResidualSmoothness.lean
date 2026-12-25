module

public import SteklovLean.Realization.Finite.DoublingInputChart

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Joint smoothness of the ORIGINAL seven coordinate projections in the
standard ambient product norms, including every original index. -/
theorem doublingCoordinateProjections_contDiff :
    ContDiff ℝ ∞ (doublingVarsigma (I := I) (J := J)) ∧
    ContDiff ℝ ∞ (doublingBackground (I := I) (J := J)) ∧
    (∀ i : I, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i)) ∧
    (∀ j : J, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j)) ∧
    (∀ i : I, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingOffset y i)) ∧
    (∀ i : I, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingAngle y i)) ∧
    (∀ j : J, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryAngle y j)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold doublingVarsigma; fun_prop
  · unfold doublingBackground; fun_prop
  · intro i; unfold doublingFullWeight; fun_prop
  · intro j; unfold doublingBoundaryWeight; fun_prop
  · intro i; unfold doublingOffset; fun_prop
  · intro i; unfold doublingAngle; fun_prop
  · intro j; unfold doublingBoundaryAngle; fun_prop

/-- Actual complex source centres are JOINTLY C-infinity in all seven groups. -/
theorem doublingComplexPoint_contDiff (i : I) :
    ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingComplexPoint y i) := by
  have hp := doublingCoordinateProjections_contDiff (I := I) (J := J)
  have hx := Complex.ofRealCLM.contDiff.comp (hp.2.2.2.2.1 i)
  have ha := Complex.ofRealCLM.contDiff.comp (hp.2.2.2.2.2.1 i)
  have hI : ContDiff ℝ ∞ (fun _ : FiniteDoublingCoordinates I J => Complex.I) := contDiff_const
  convert! (hx.add (ha.mul hI)).cexp using 1

/-- Original proposed limiting height families are JOINTLY C-infinity,
without position, separation or positivity hypotheses. -/
theorem limitingDoublingHeights_contDiff :
    (∀ i : I, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => limitingDoublingFullHeight y i)) ∧
    (∀ j : J, ContDiff ℝ ∞ (fun y : FiniteDoublingCoordinates I J => limitingDoublingBoundaryHeight y j)) := by
  have hp := doublingCoordinateProjections_contDiff (I := I) (J := J)
  have hk := ContDiff.sum (fun j (_ : j ∈ Finset.univ) => hp.2.2.2.1 j)
  have hc : ContDiff ℝ ∞ (fun _ : FiniteDoublingCoordinates I J => realizationCriticalParameter 0) := contDiff_const
  have hc2 : ContDiff ℝ ∞ (fun _ : FiniteDoublingCoordinates I J => 2*realizationCriticalParameter 0) := contDiff_const
  constructor
  · intro i
    convert! ((hp.1.mul (hp.2.2.1 i)).add (hc2.mul hp.2.1)).add
      (hk.div_const 2) using 1
  · intro j
    convert! ((hp.1.mul (hp.2.2.2.1 j)).add hp.2.1).add
      ((hc.mul hk).div_const 2) using 1

/-- Joint smoothness of the ORIGINAL complex full force at EVERY separated
source configuration whose actual normalizing full waist is nonzero. -/
theorem limitingDoublingFullForce_contDiffAt [DecidableEq I]
    (y : FiniteDoublingCoordinates I J) (i : I)
    (hw : doublingFullWeight y i ≠ 0) (hz : Function.Injective (doublingComplexPoint y)) :
    ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J => limitingDoublingFullForce z i) y := by
  have hp := doublingCoordinateProjections_contDiff (I := I) (J := J)
  have hω (k : I) := (Complex.ofRealCLM.contDiff.comp (hp.2.2.1 k)).contDiffAt (x := y)
  have hbg := (Complex.ofRealCLM.contDiff.comp hp.2.1).contDiffAt (x := y)
  have hZ (k : I) := (doublingComplexPoint_contDiff (J := J) k).contDiffAt (x := y)
  have ht (k : I) (hk : k ∈ Finset.univ.erase i) :
      ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J =>
        (doublingFullWeight z k : ℂ)*doublingComplexPoint z i /
          (doublingComplexPoint z i-doublingComplexPoint z k)) y := by
    have hn : doublingComplexPoint y i-doublingComplexPoint y k ≠ 0 :=
      sub_ne_zero.mpr (fun he => (Ne.symm (Finset.ne_of_mem_erase hk)) (hz he))
    convert! ((hω k).mul (hZ i)).mul (((hZ i).sub (hZ k)).inv hn) using 1
  have hs := ContDiffAt.sum ht
  have hwi : (doublingFullWeight y i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  convert! (hbg.neg.add hs).mul ((hω i).inv hwi) using 1

/-- Joint smoothness of the ORIGINAL limiting boundary force at EVERY
separated native boundary configuration with nonzero actual own waist. -/
theorem limitingDoublingBoundaryForce_contDiffAt [DecidableEq J]
    (y : FiniteDoublingCoordinates I J) (j : J)
    (hw : doublingBoundaryWeight y j ≠ 0)
    (hz : Function.Injective (fun k => (doublingBoundaryAngle y k : Real.Angle))) :
    ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J => limitingDoublingBoundaryForce z j) y := by
  have hp := doublingCoordinateProjections_contDiff (I := I) (J := J)
  have ht (k : J) (hk : k ∈ Finset.univ.erase j) : ContDiffAt ℝ ∞
      (fun z : FiniteDoublingCoordinates I J => doublingBoundaryWeight z k *
        deriv boundaryStarKernel (doublingBoundaryAngle z j-doublingBoundaryAngle z k)) y := by
    have hn : ((doublingBoundaryAngle y j-doublingBoundaryAngle y k : ℝ) : Real.Angle) ≠ 0 := by
      rw [Real.Angle.coe_sub]
      exact sub_ne_zero.mpr (fun he => (Ne.symm (Finset.ne_of_mem_erase hk)) (hz he))
    have hK : ContDiffAt ℝ ∞ (deriv boundaryStarKernel)
        (doublingBoundaryAngle y j-doublingBoundaryAngle y k) :=
      (boundaryStarKernel_contDiffAt_native _ hn).derivWithin (m := ∞) (by simp)
    have ha := ((hp.2.2.2.2.2.2 j).sub (hp.2.2.2.2.2.2 k)).contDiffAt (x := y)
    convert! (hp.2.2.2.1 k).contDiffAt.mul (hK.comp y ha) using 1
  convert! (ContDiffAt.sum ht).div ((hp.2.2.2.1 j).contDiffAt) hw using 1

/-- The EXACT affine source input parameterization is JOINTLY C-infinity. -/
theorem polygonDoublingInputChart_contDiff (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ContDiff ℝ ∞ (polygonDoublingInputChart gamma b) := by
  have he : polygonDoublingInputChart gamma b =
      (fun v => regularPolygonDoublingCoordinates gamma b+doublingInputEmbedding gamma b v) :=
    funext (polygonDoublingInputChart_eq_add gamma b)
  rw [he]
  convert! contDiff_const.add
    (LinearMap.toContinuousLinearMap (doublingInputEmbedding gamma b)).contDiff using 1

set_option backward.isDefEq.respectTransparency true

/-- The EXACT independent M_0 is jointly C-infinity at EVERY original
admissible source point. No map smoothness is assumed as source data. -/
theorem limitingDoublingResidualMap_contDiffAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) (hy : DoublingCoordinatesAdmissible y) :
    ContDiffAt ℝ ∞ (limitingDoublingResidualMap gamma b) y := by
  have hH := limitingDoublingHeights_contDiff (I := ZMod gamma) (J := ZMod b)
  have hF (i : ZMod gamma) : ContDiffAt ℝ ∞
      (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => limitingDoublingFullForce z i) y :=
    limitingDoublingFullForce_contDiffAt y i (hy.1.1 i).ne' hy.2.2.2.1
  have hR (i : ZMod gamma) : ContDiffAt ℝ ∞
      (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => (limitingDoublingFullForce z i).re) y := by
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) (limitingDoublingFullForce y i) :=
      Complex.reCLM.contDiff.contDiffAt
    convert! hc.comp (f := fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      limitingDoublingFullForce z i) y (hF i) using 1
  have hA (i : ZMod gamma) : ContDiffAt ℝ ∞
      (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => -(limitingDoublingFullForce z i).im) y := by
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) (limitingDoublingFullForce y i) :=
      Complex.imCLM.contDiff.contDiffAt
    convert! (hc.comp (f := fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      limitingDoublingFullForce z i) y (hF i)).neg using 1
  have hB (j : ZMod b) : ContDiffAt ℝ ∞
      (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => limitingDoublingBoundaryForce z j) y :=
    limitingDoublingBoundaryForce_contDiffAt y j (hy.1.2 j).ne' hy.2.2.2.2
  have hh1 : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      fun r : EvenReflectionIndex gamma => limitingDoublingFullHeight z r.1) y :=
    contDiffAt_pi.mpr (fun r => (hH.1 r.1).contDiffAt)
  have hh2 : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      fun r : EvenReflectionIndex b => limitingDoublingBoundaryHeight z r.1) y :=
    contDiffAt_pi.mpr (fun r => (hH.2 r.1).contDiffAt)
  have hr : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      fun r : EvenReflectionIndex gamma => (limitingDoublingFullForce z r.1).re) y :=
    contDiffAt_pi.mpr (fun r => hR r.1)
  have ha : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      fun r : FreeReflectionIndex gamma => -(limitingDoublingFullForce z r.1).im) y :=
    contDiffAt_pi.mpr (fun r => hA r.1)
  have hb : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) =>
      fun r : FreeReflectionIndex b => limitingDoublingBoundaryForce z r.1) y :=
    contDiffAt_pi.mpr (fun r => hB r.1)
  convert! hh1.prodMk (hh2.prodMk (hr.prodMk (ha.prodMk hb))) using 1

set_option backward.isDefEq.respectTransparency false

/-- The literal source M_0 in the EXACT affine normalized reflected input
parameters, with the EXISTING independent output carrier. -/
def sourceLimitingResidualMap (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingInputVariations gamma b → IndependentDoublingResiduals gamma b :=
  fun v => limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)

/-- Joint C-infinity at every admissible chart input, not just along lines. -/
theorem sourceLimitingResidualMap_contDiffAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (hv : DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v)) :
    ContDiffAt ℝ ∞ (sourceLimitingResidualMap gamma b) v := by
  convert! (limitingDoublingResidualMap_contDiffAt gamma b _ hv).comp v
    (polygonDoublingInputChart_contDiff gamma b).contDiffAt using 1

/-- The ACTUAL normalized reflected M_0 has a Frechet derivative at zero.
Existence is PROVED from joint smoothness, never a tangent-input field. -/
theorem sourceLimitingResidualMap_differentiableAt_zero (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DifferentiableAt ℝ (sourceLimitingResidualMap gamma b) 0 := by
  apply (sourceLimitingResidualMap_contDiffAt gamma b 0 ?_).differentiableAt (by simp)
  rw [polygonDoublingInputChart_zero]
  exact regularPolygonDoublingCoordinates_admissible gamma b


/-- The ACTUAL Frechet derivative of exact source M_0 in the exact input
chart and EXISTING independent output space. Invertibility is not a field. -/
def sourceLimitingDerivative (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingInputVariations gamma b →L[ℝ] IndependentDoublingResiduals gamma b :=
  fderiv ℝ (sourceLimitingResidualMap gamma b) 0

/-- The named operator IS the genuine derivative; no derivative-existence
or target-matrix hypothesis is among its inputs. -/
theorem sourceLimitingResidualMap_hasFDerivAt_zero (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    HasFDerivAt (sourceLimitingResidualMap gamma b) (sourceLimitingDerivative gamma b) 0 :=
  (sourceLimitingResidualMap_differentiableAt_zero gamma b).hasFDerivAt

/-- Every directional derivative of the ACTUAL input-chart map is evaluation
of this ONE joint Frechet derivative, ready for exact source block adapters. -/
theorem sourceLimitingDerivative_hasDerivAt_line (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) :
    HasDerivAt (fun t : ℝ => sourceLimitingResidualMap gamma b (t • v))
      (sourceLimitingDerivative gamma b v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    convert! (hasDerivAt_id (0 : ℝ)).smul_const v using 1 <;> simp
  have hm : HasFDerivAt (sourceLimitingResidualMap gamma b)
      (sourceLimitingDerivative gamma b) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using sourceLimitingResidualMap_hasFDerivAt_zero gamma b
  convert! hm.comp_hasDerivAt 0 hl using 1

end SteklovLean.Realization.Finite


