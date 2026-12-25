module

public import SteklovLean.Realization.Analytic.FilledCylinderUnitTensorReadings
public import SteklovLean.Realization.Analytic.FilledPhysicalCoordinateSource
public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm
public import SteklovLean.Realization.Analytic.HolePhysicalCircleTrace

@[expose] public section

/-! Actual angular derivatives of the physical circle value and gradient
traces. Strict whole-circle interior membership is explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_74bf250e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem hasFDerivAt_filledUnitLowerCoordinate {a : ℝ} {α : ℝ≥0}
    (E : FilledC2HolderJet a α) (i : Fin 3) {p : ℝ×ℝ} (hp : a<p.1) :
    HasFDerivAt (filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc)
      (realCoordinateDifferential
        (filledUnitCoordinateLift E 0 (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 p)
        (filledUnitCoordinateLift E 0 (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 p)) p := by
  apply (hasStrictFDerivAt_of_continuous_coordinate_partials (isOpen_Ioi.prod isOpen_univ)
    (continuous_filledUnitCoordinateLift E 0 _).continuousOn
    (continuous_filledUnitCoordinateLift E 0 _).continuousOn _ _ ⟨hp,mem_univ _⟩).hasFDerivAt
  · intro q hq
    have he := filledUnitCoordinateLift_radial E 0 i hq.1
    fin_cases i <;> exact he
  · intro q hq
    have he := filledUnitCoordinateLift_angular E 0 i q
    fin_cases i <;> exact he

def filledPhysicalCircleCurve (k : ℝ) (base : ℝ×ℝ) (R x : ℝ) : ℝ×ℝ :=
  (base.1+R*Real.cos x/k,base.2+R*Real.sin x/k)

theorem filledPhysicalCircleCurve_hasDerivAt (k : ℝ) (base : ℝ×ℝ) (R x : ℝ) :
    HasDerivAt (filledPhysicalCircleCurve k base R)
      (-R*Real.sin x/k,R*Real.cos x/k) x := by
  have hx := (((Real.hasDerivAt_cos x).const_mul R).div_const k).const_add base.1
  have hy := (((Real.hasDerivAt_sin x).const_mul R).div_const k).const_add base.2
  have he := hx.prodMk hy
  change HasDerivAt (filledPhysicalCircleCurve k base R) _ x at he
  exact he.congr_deriv (by ext <;> dsimp <;> ring)

section
variable {d k R : ℝ} (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0}
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)

def filledPhysicalCircleCoordinateTrace (n : ℕ) (q : Source (FilledCylinder (filledDoublingA d)) α) :
    Source (AddCircle (2*Real.pi)) α :=
  holePhysicalCircleTraceCLM hR base Z hcircle hZ α
    (sourceRestriction Z (filledPhysicalCoordinateSource d hk base n q))

theorem filledPhysicalCircleCoordinateTrace_values (n : ℕ)
    (q : Source (FilledCylinder (filledDoublingA d)) α) (x : ℝ) :
    values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ n q) (x : AddCircle (2*Real.pi))=
      (k^n)⁻¹*values q (halfLineRetraction (filledDoublingA d) (filledPhysicalCircleCurve k base R x).1,
        ((filledPhysicalCircleCurve k base R x).2 : AddCircle (2*Real.pi))) := by
  have hp : filledDoublingA d≤(filledPhysicalCircleCurve k base R x).1 := by
    have he := hcircle (x : AddCircle (2*Real.pi))
    change filledDoublingA d≤base.1+(holePolarPoint R 1 (x : AddCircle (2*Real.pi))).re/k at he
    simpa only [filledPhysicalCircleCurve,holePolarPoint,mul_one,circleFirstCosine_real] using he
  have hm : filledDoublingPhysicalEndCylinderMap d k base
      ⟨holePolarPoint R 1 (x : AddCircle (2*Real.pi)),hcircle (x : AddCircle (2*Real.pi))⟩=
      (halfLineRetraction (filledDoublingA d) (filledPhysicalCircleCurve k base R x).1,
        ((filledPhysicalCircleCurve k base R x).2 : AddCircle (2*Real.pi))) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [halfLineRetraction_eq hp]
      change base.1+(holePolarPoint R 1 (x : AddCircle (2*Real.pi))).re/k=base.1+R*Real.cos x/k
      simp only [holePolarPoint,mul_one,circleFirstCosine_real]
    · change ((base.2+(holePolarPoint R 1 (x : AddCircle (2*Real.pi))).im/k : ℝ) : AddCircle (2*Real.pi))=
        ((base.2+R*Real.sin x/k : ℝ) : AddCircle (2*Real.pi))
      simp only [holePolarPoint,mul_one,circleFirstSine_real]
  unfold filledPhysicalCircleCoordinateTrace
  rw [holePhysicalCircleTraceCLM_values,sourceRestriction_values,filledPhysicalCoordinateSource_values]
  change (k^n)⁻¹*values q (filledDoublingPhysicalEndCylinderMap d k base
    ⟨holePolarPoint R 1 (x : AddCircle (2*Real.pi)),hcircle (x : AddCircle (2*Real.pi))⟩)=_
  rw [hm]

theorem filledPhysicalCircleCoordinateTrace_hasDerivAt
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1)
    (i : Fin 3) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ n
      (E.val i.castSucc.castSucc.castSucc)) (y : AddCircle (2*Real.pi)))
      (R*(-Real.sin x*values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ (n+1)
          (E.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2)) (x : AddCircle (2*Real.pi))+
        Real.cos x*values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ (n+1)
          (E.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2)) (x : AddCircle (2*Real.pi)))) x := by
  have hp : filledDoublingA d<(filledPhysicalCircleCurve k base R x).1 := by
    have he := hinterior (x : AddCircle (2*Real.pi))
    change filledDoublingA d<base.1+(holePolarPoint R 1 (x : AddCircle (2*Real.pi))).re/k at he
    simpa only [filledPhysicalCircleCurve,holePolarPoint,mul_one,circleFirstCosine_real] using he
  have hd := (hasFDerivAt_filledUnitLowerCoordinate E i hp).comp_hasDerivAt x
    (filledPhysicalCircleCurve_hasDerivAt k base R x)
  have he := hd.const_mul ((k^n)⁻¹)
  have hf : (fun y : ℝ => values (filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ n
      (E.val i.castSucc.castSucc.castSucc)) (y : AddCircle (2*Real.pi)))=
      (fun y => (k^n)⁻¹*filledUnitCoordinateLift E 0 i.castSucc.castSucc.castSucc
        (filledPhysicalCircleCurve k base R y)) := by
    funext y
    rw [filledPhysicalCircleCoordinateTrace_values]
    simp only [filledUnitCoordinateLift,zero_add]
  rw [hf]
  apply he.congr_deriv
  rw [filledPhysicalCircleCoordinateTrace_values,filledPhysicalCircleCoordinateTrace_values]
  simp only [realCoordinateDifferential,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,filledUnitCoordinateLift,zero_add,pow_succ,mul_inv_rev]
  change (k^n)⁻¹*(values (E.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2)
      (halfLineRetraction (filledDoublingA d) (filledPhysicalCircleCurve k base R x).1,
        ((filledPhysicalCircleCurve k base R x).2 : AddCircle (2*Real.pi)))*(-R*Real.sin x/k)+
    values (E.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2)
      (halfLineRetraction (filledDoublingA d) (filledPhysicalCircleCurve k base R x).1,
        ((filledPhysicalCircleCurve k base R x).2 : AddCircle (2*Real.pi)))*(R*Real.cos x/k))=_
  ring

end
end Steklov.Realization.Analytic
