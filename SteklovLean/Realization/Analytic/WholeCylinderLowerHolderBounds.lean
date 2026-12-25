module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Lower Holder coordinate norms follow from actual derivatives and uniform
coordinate value bounds on the complete whole cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_cb4d053b_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)
include hR hA

theorem wholeCylinder_lower_coordinate_lipschitz {B : ℝ} (hB : 0 ≤ B) (i : Fin 3)
    (hb : ∀ (j : Fin 6) (p : GlobalAngularCylinder), |values (U j) p| ≤ B)
    (p q : GlobalAngularCylinder) :
    |values (U i.castSucc.castSucc.castSucc) p-values (U i.castSucc.castSucc.castSucc) q| ≤ (2*B)*dist p q := by
  have hsR : (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1=i.castSucc.castSucc.castSucc := by
    fin_cases i <;> rfl
  have hsA : (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1=i.castSucc.castSucc.castSucc := by
    fin_cases i <;> rfl
  have hrad (x : ℝ) (_ : x ∈ (univ : Set ℝ)) := (hR i p.2 x).hasDerivWithinAt (s := univ)
  simp only [hsR] at hrad
  have hr := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hrad
    (fun x _ => (show ‖values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (x,p.2)‖ ≤ B from hb _ _))
    convex_univ (mem_univ q.1) (mem_univ p.1)
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  obtain ⟨d,hd,habs⟩ := exists_circle_difference_lift p.2 q.2
  have hy : ((x-d : ℝ) : AddCircle (2*Real.pi))=q.2 := by rw [AddCircle.coe_sub,hx]; exact hd
  have hang (z : ℝ) (_ : z ∈ (univ : Set ℝ)) := (hA i q.1 z).hasDerivWithinAt (s := univ)
  simp only [hsA] at hang
  have ha := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hang
    (fun z _ => (show ‖values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2)
      (q.1,(z : AddCircle (2*Real.pi)))‖ ≤ B from hb _ _))
    convex_univ (mem_univ (x-d)) (mem_univ x)
  have hr' : |values (U i.castSucc.castSucc.castSucc) p-
      values (U i.castSucc.castSucc.castSucc) (q.1,p.2)| ≤ B*|p.1-q.1| := by
    simpa only [Real.norm_eq_abs,Prod.eta] using hr
  have ha' : |values (U i.castSucc.castSucc.castSucc) (q.1,p.2)-
      values (U i.castSucc.castSucc.castSucc) q| ≤ B*dist p.2 q.2 := by
    simpa only [Real.norm_eq_abs,hx,hy,sub_sub_cancel,habs,Prod.eta] using ha
  have h1 : |p.1-q.1| ≤ dist p q := le_max_left _ _
  have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  exact (abs_sub_le _ _ _).trans ((add_le_add hr' ha').trans
    ((add_le_add (mul_le_mul_of_nonneg_left h1 hB)
      (mul_le_mul_of_nonneg_left h2 hB)).trans_eq (by ring)))

theorem norm_wholeCylinder_lower_coordinate_le_of_bounds {B : ℝ} (hB : 0 ≤ B)
    (hα1 : (α : ℝ) ≤ 1) (i : Fin 3)
    (hb : ∀ (j : Fin 6) (p : GlobalAngularCylinder), |values (U j) p| ≤ B) :
    ‖U i.castSucc.castSucc.castSucc‖ ≤ 2*B := by
  have hh := bounded_lipschitz_holder hα1 (values (U i.castSucc.castSucc.castSucc)) (hb _)
    (show 0 ≤ 2*B by positivity) (wholeCylinder_lower_coordinate_lipschitz U hR hA hB i hb)
  have he := norm_source_le_of_value_holder_bounds (U i.castSucc.castSucc.castSucc) hB
    (show 0 ≤ 2*B by positivity) (hb _) (by simpa only [max_self] using hh)
  exact he.trans (max_le (by linarith) le_rfl)

end
end Steklov.Realization.Analytic
