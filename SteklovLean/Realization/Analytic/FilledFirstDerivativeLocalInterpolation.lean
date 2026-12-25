module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.LocalFirstInterpolation

@[expose] public section

/-! Scale-sharp first derivative interpolation for compatible actual
closed-cylinder jets. Only local forward-segment value bounds are required. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledC2_radial_first_local_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0<h) (p : FilledCylinder a)
    (hvalue : ∀ s : Ici a, p.1.val≤s.val → s.val≤p.1.val+2*h →
      |values (U.val 0) (s,p.2)|≤A) :
    h*|values (U.val 1) p|≤6*A+13*‖U‖*h^2*(2*h)^(α : ℝ) := by
  have hret (x : ℝ) (hx : a≤x) : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) :=
    Subtype.ext (halfLineRetraction_eq hx)
  have hf (x : ℝ) (hx : a≤x) : HasDerivWithinAt
      (fun y => values (U.val 0) (halfLineRetraction a y,p.2))
      (values (U.val 1) (halfLineRetraction a x,p.2)) (Ici a) x := by
    simpa only [filledC2EdgeIndices,hret x hx] using!
      filledC2HolderJet_radial_derivative U 0 ⟨x,hx⟩ p.2
  have hg (x : ℝ) (hx : a≤x) : HasDerivWithinAt
      (fun y => values (U.val 1) (halfLineRetraction a y,p.2))
      (values (U.val 3) (halfLineRetraction a x,p.2)) (Ici a) x := by
    simpa only [filledC2EdgeIndices,hret x hx] using!
      filledC2HolderJet_radial_derivative U 1 ⟨x,hx⟩ p.2
  have hp : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  have he := first_derivative_forward_holder_bound p.1.property hh (norm_nonneg U) α.property hf hg
    (by
      intro x hx
      have hxa : a≤x := p.1.property.trans hx.1
      rw [hret x hxa]
      exact hvalue ⟨x,hxa⟩ hx.1 hx.2)
    (by
      intro x hx
      have hxa : a≤x := p.1.property.trans hx.1
      have hd : dist (halfLineRetraction a x,p.2) (halfLineRetraction a p.1.val,p.2)=|x-p.1.val| := by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
        change |(halfLineRetraction a x).val-(halfLineRetraction a p.1.val).val|=_
        rw [halfLineRetraction_eq hxa,halfLineRetraction_eq p.1.property]
      have hb := values_holder_bound (U.val 3) (halfLineRetraction a x,p.2) (halfLineRetraction a p.1.val,p.2)
      rw [hd] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (norm_filledC2HolderJet_coordinate_le U 3)
        (Real.rpow_nonneg (abs_nonneg _) _)))
  simp only [hp,Prod.mk.eta] at he
  exact he

theorem filledC2_angular_first_local_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0<h) (t : Ici a) (θ : ℝ)
    (hvalue : ∀ x∈Icc θ (θ+2*h), |values (U.val 0) (t,(x : AddCircle (2*Real.pi)))|≤A) :
    h*|values (U.val 2) (t,(θ : AddCircle (2*Real.pi)))|≤
      6*A+13*‖U‖*h^2*(2*h)^(α : ℝ) := by
  have hf (x : ℝ) (_ : θ≤x) : HasDerivWithinAt
      (fun y : ℝ => values (U.val 0) (t,(y : AddCircle (2*Real.pi))))
      (values (U.val 2) (t,(x : AddCircle (2*Real.pi)))) (Ici θ) x := by
    simpa only [filledC2EdgeIndices] using!
      (filledC2HolderJet_angular_derivative U 0 t x).hasDerivWithinAt (s:=Ici θ)
  have hg (x : ℝ) (_ : θ≤x) : HasDerivWithinAt
      (fun y : ℝ => values (U.val 2) (t,(y : AddCircle (2*Real.pi))))
      (values (U.val 5) (t,(x : AddCircle (2*Real.pi)))) (Ici θ) x := by
    simpa only [filledC2EdgeIndices] using!
      (filledC2HolderJet_angular_derivative U 2 t x).hasDerivWithinAt (s:=Ici θ)
  apply first_derivative_forward_holder_bound (le_refl θ) hh (norm_nonneg U) α.property hf hg hvalue
  intro x hx
  have hc : dist (x : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi))≤|x-θ| := by
    rw [dist_eq_norm,← AddCircle.coe_sub]
    have h : ‖((x-θ : ℝ) : AddCircle (2*Real.pi))‖≤‖x-θ‖ := QuotientAddGroup.norm_mk_le_norm
    simpa only [Real.norm_eq_abs] using h
  have hd : dist (t,(x : AddCircle (2*Real.pi))) (t,(θ : AddCircle (2*Real.pi)))≤|x-θ| := by
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hc
  have hb := values_holder_bound (U.val 5) (t,(x : AddCircle (2*Real.pi))) (t,(θ : AddCircle (2*Real.pi)))
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.property)
    (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (norm_filledC2HolderJet_coordinate_le U 5)
      (Real.rpow_nonneg (abs_nonneg _) _)))

theorem filledC2_first_block_local_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0<h) (t : Ici a) (θ : ℝ)
    (hvalue : ∀ s : Ici a, t.val≤s.val → s.val≤t.val+2*h →
      ∀ y∈Icc θ (θ+2*h), |values (U.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A)
    (i : Fin 2) :
    h*|values (U.val (⟨i.val+1,by omega⟩ : Fin 6)) (t,(θ : AddCircle (2*Real.pi)))|≤
      6*A+13*‖U‖*h^2*(2*h)^(α : ℝ) := by
  fin_cases i
  · exact filledC2_radial_first_local_interpolation U hh (t,(θ : AddCircle (2*Real.pi)))
      (fun s hs hs' => hvalue s hs hs' θ ⟨le_rfl,by linarith⟩)
  · exact filledC2_angular_first_local_interpolation U hh t θ
      (hvalue t le_rfl (by linarith))

end Steklov.Realization.Analytic
