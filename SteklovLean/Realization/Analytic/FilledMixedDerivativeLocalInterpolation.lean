module

public import SteklovLean.Realization.Analytic.FilledSecondDerivativeLocalInterpolation
public import SteklovLean.Realization.Analytic.Holder.RectangularMixedInterpolation

@[expose] public section

/-! The actual compatible mixed coordinate has scale-sharp local control
on forward cylinder rectangles, including the radial endpoint. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledC2_mixed_local_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0<h) (t : Ici a) (θ : ℝ)
    (hvalue : ∀ s : Ici a, t.val≤s.val → s.val≤t.val+h →
      ∀ y∈Icc θ (θ+h), |values (U.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A) :
    h^2*|values (U.val 4) (t,(θ : AddCircle (2*Real.pi)))|≤
      4*A+‖U‖*h^2*h^(α : ℝ) := by
  have hret (x : ℝ) (hx : a≤x) : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) :=
    Subtype.ext (halfLineRetraction_eq hx)
  have hf (x : ℝ) (hx : a≤x) (y : ℝ) : HasDerivWithinAt
      (fun s => values (U.val 0) (halfLineRetraction a s,(y : AddCircle (2*Real.pi))))
      (values (U.val 1) (halfLineRetraction a x,(y : AddCircle (2*Real.pi)))) (Ici a) x := by
    simpa only [filledC2EdgeIndices,hret x hx] using!
      filledC2HolderJet_radial_derivative U 0 ⟨x,hx⟩ (y : AddCircle (2*Real.pi))
  have hg (x : ℝ) (hx : a≤x) (y : ℝ) : HasDerivAt
      (fun z : ℝ => values (U.val 1) (halfLineRetraction a x,(z : AddCircle (2*Real.pi))))
      (values (U.val 4) (halfLineRetraction a x,(y : AddCircle (2*Real.pi)))) y := by
    simpa only [filledC2EdgeIndices] using!
      filledC2HolderJet_angular_derivative U 1 (halfLineRetraction a x) y
  have htret : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  have he := mixed_derivative_forward_holder_bound t.property hh (norm_nonneg U) α.property hf hg
    (by
      intro x hx y hy
      have hxa : a≤x := t.property.trans hx.1
      rw [hret x hxa]
      exact hvalue ⟨x,hxa⟩ hx.1 hx.2 y hy)
    (by
      intro x hx y hy
      have hxa : a≤x := t.property.trans hx.1
      have hc : dist (y : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi))≤|y-θ| := by
        rw [dist_eq_norm,← AddCircle.coe_sub]
        have hq : ‖((y-θ : ℝ) : AddCircle (2*Real.pi))‖≤‖y-θ‖ := QuotientAddGroup.norm_mk_le_norm
        simpa only [Real.norm_eq_abs] using hq
      have hd : dist (halfLineRetraction a x,(y : AddCircle (2*Real.pi)))
          (halfLineRetraction a t.val,(θ : AddCircle (2*Real.pi)))≤max |x-t.val| |y-θ| := by
        rw [Prod.dist_eq]
        apply max_le
        · have hr : dist (halfLineRetraction a x) (halfLineRetraction a t.val)=|x-t.val| := by
            change |(halfLineRetraction a x).val-(halfLineRetraction a t.val).val|=_
            rw [halfLineRetraction_eq hxa,halfLineRetraction_eq t.property]
          rw [hr]
          exact le_max_left _ _
        · exact hc.trans (le_max_right _ _)
      have hb := values_holder_bound (U.val 4)
        (halfLineRetraction a x,(y : AddCircle (2*Real.pi)))
        (halfLineRetraction a t.val,(θ : AddCircle (2*Real.pi)))
      exact hb.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.property)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (norm_filledC2HolderJet_coordinate_le U 4)
          (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _))))
  simp only [htret] at he
  exact he

theorem filledC2_second_block_local_interpolation {a A h : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hh : 0<h) (t : Ici a) (θ : ℝ)
    (hvalue : ∀ s : Ici a, t.val≤s.val → s.val≤t.val+2*h →
      ∀ y∈Icc θ (θ+2*h), |values (U.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A)
    (i : Fin 3) :
    h^2*|values (U.val (⟨i.val+3,by omega⟩ : Fin 6)) (t,(θ : AddCircle (2*Real.pi)))|≤
      4*A+12*‖U‖*h^2*(2*h)^(α : ℝ) := by
  have hθ : θ∈Icc θ (θ+2*h) := ⟨le_rfl,by linarith⟩
  fin_cases i
  · exact filledC2_radial_second_local_interpolation U hh (t,(θ : AddCircle (2*Real.pi)))
      (fun s hs hs' => hvalue s hs hs' θ hθ)
  · change h^2*|values (U.val 4) (t,(θ : AddCircle (2*Real.pi)))|≤
      4*A+12*‖U‖*h^2*(2*h)^(α : ℝ)
    have hm := filledC2_mixed_local_interpolation U hh t θ (by
      intro s hs hs' y hy
      exact hvalue s hs (by linarith) y ⟨hy.1,by linarith [hy.2]⟩)
    have hp : h^(α : ℝ)≤(2*h)^(α : ℝ) :=
      Real.rpow_le_rpow hh.le (by linarith) α.property
    have hU : 0≤‖U‖*h^2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have hb := mul_le_mul_of_nonneg_left hp hU
    have hpos : 0≤‖U‖*h^2*(2*h)^(α : ℝ) := by positivity
    nlinarith
  · exact filledC2_angular_second_local_interpolation U hh t θ
      (fun y hy => hvalue t le_rfl (by linarith) y hy)

end Steklov.Realization.Analytic
