module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.NeckPhysicalTensorDerivatives

@[expose] public section

/-! The operator fields measured by the unit-chart norm are the genuine
Frechet gradient and Hessian on the open end. Closed-end coordinate
one-sided derivatives and continuous extensions were proved separately. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_e17f3289_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (θ : ℝ)

def filledUnitCoordinateLift (i : Fin 6) (p : ℝ × ℝ) : ℝ :=
  values (U.val i) (halfLineRetraction a p.1,((θ+p.2 : ℝ) : AddCircle (2*Real.pi)))

theorem continuous_filledUnitCoordinateLift (i : Fin 6) : Continuous (filledUnitCoordinateLift U θ i) := by
  have hr : Continuous (fun p : ℝ × ℝ => halfLineRetraction a p.1) :=
    (halfLineRetraction a).continuous.comp continuous_fst
  have ht : Continuous (fun p : ℝ × ℝ => ((θ+p.2 : ℝ) : AddCircle (2*Real.pi))) := by fun_prop
  exact (values (U.val i)).continuous.comp (hr.prodMk ht)

theorem filledUnitCoordinateLift_radial (i : Fin 3) {p : ℝ × ℝ} (hp : a<p.1) :
    HasDerivAt (fun s => filledUnitCoordinateLift U θ (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1 (s,p.2))
      (filledUnitCoordinateLift U θ (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 p) p.1 := by
  have hr : halfLineRetraction a p.1=(⟨p.1,hp.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hp.le)
  have h := (filledC2HolderJet_radial_derivative U i (⟨p.1,hp.le⟩ : Ici a)
    ((θ+p.2 : ℝ) : AddCircle (2*Real.pi))).hasDerivAt (Ici_mem_nhds hp)
  simpa only [filledUnitCoordinateLift,hr] using! h

theorem filledUnitCoordinateLift_angular (i : Fin 3) (p : ℝ × ℝ) :
    HasDerivAt (fun y => filledUnitCoordinateLift U θ (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1 (p.1,y))
      (filledUnitCoordinateLift U θ (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 p) p.2 := by
  have h := (filledC2HolderJet_angular_derivative U i (halfLineRetraction a p.1) (θ+p.2)).comp p.2
    ((hasDerivAt_id p.2).const_add θ)
  simpa only [filledUnitCoordinateLift,Function.comp_def,mul_one,add_comm θ] using! h

theorem hasFDerivAt_filledUnitHeight {p : ℝ × ℝ} (hp : a<p.1) :
    HasFDerivAt (filledUnitCoordinateLift U θ 0)
      (realCoordinateDifferential (filledUnitCoordinateLift U θ 1 p) (filledUnitCoordinateLift U θ 2 p)) p := by
  exact (hasStrictFDerivAt_of_continuous_coordinate_partials (isOpen_Ioi.prod isOpen_univ)
    (continuous_filledUnitCoordinateLift U θ 1).continuousOn
    (continuous_filledUnitCoordinateLift U θ 2).continuousOn
    (fun q hq => filledUnitCoordinateLift_radial U θ 0 hq.1)
    (fun q _ => filledUnitCoordinateLift_angular U θ 0 q) ⟨hp,mem_univ _⟩).hasFDerivAt

theorem hasFDerivAt_filledUnitGradient {p : ℝ × ℝ} (hp : a<p.1) :
    HasFDerivAt (fun q => realCoordinateDifferential (filledUnitCoordinateLift U θ 1 q)
      (filledUnitCoordinateLift U θ 2 q))
      (realCoordinateHessian (filledUnitCoordinateLift U θ 3 p)
        (filledUnitCoordinateLift U θ 4 p) (filledUnitCoordinateLift U θ 5 p)) p := by
  have hg := (hasStrictFDerivAt_of_continuous_coordinate_partials (isOpen_Ioi.prod isOpen_univ)
    (continuous_filledUnitCoordinateLift U θ 3).continuousOn
    (continuous_filledUnitCoordinateLift U θ 4).continuousOn
    (fun q hq => filledUnitCoordinateLift_radial U θ 1 hq.1)
    (fun q _ => filledUnitCoordinateLift_angular U θ 1 q) ⟨hp,mem_univ _⟩).hasFDerivAt
  have hh := (hasStrictFDerivAt_of_continuous_coordinate_partials (isOpen_Ioi.prod isOpen_univ)
    (continuous_filledUnitCoordinateLift U θ 4).continuousOn
    (continuous_filledUnitCoordinateLift U θ 5).continuousOn
    (fun q hq => filledUnitCoordinateLift_radial U θ 2 hq.1)
    (fun q _ => filledUnitCoordinateLift_angular U θ 2 q) ⟨hp,mem_univ _⟩).hasFDerivAt
  have hd := coordinateDifferentialFactory.hasFDerivAt.comp p (hg.prodMk hh)
  rw [coordinateDifferentialFactory_comp] at hd
  exact hd

theorem hasFDerivAt_filledUnit_fderiv {p : ℝ × ℝ} (hp : a<p.1) :
    HasFDerivAt (fun q => fderiv ℝ (filledUnitCoordinateLift U θ 0) q)
      (realCoordinateHessian (filledUnitCoordinateLift U θ 3 p)
        (filledUnitCoordinateLift U θ 4 p) (filledUnitCoordinateLift U θ 5 p)) p := by
  apply (hasFDerivAt_filledUnitGradient U θ hp).congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show p∈Ioi a ×ˢ (univ : Set ℝ) from ⟨hp,mem_univ _⟩)] with q hq
  exact (hasFDerivAt_filledUnitHeight U θ hq.1).fderiv


end
end Steklov.Realization.Analytic
