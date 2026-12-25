module

public import SteklovLean.Realization.Analytic.PolarCartesianReconstruction
public import SteklovLean.Realization.Analytic.PolarLocalLogCoordinates

@[expose] public section

/-! Joint C2 descent through the closed exterior circle, using smooth local
logarithmic charts and the exact physical radius identity. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_718f1b6c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_polarComplexBase {r : ℝ} (hr : 0<r) (θ : ℝ) : ‖polarComplexBase r θ‖=r := by
  simp [polarComplexBase,Complex.norm_exp,abs_of_pos hr]

theorem polarLocalLogCoordinates_radius {r : ℝ} (hr : 0<r) (θ : ℝ) (z : ℝ×ℝ)
    (hz : Complex.equivRealProdCLM.symm z≠0) :
    (polarLocalLogCoordinates r θ z).1=‖Complex.equivRealProdCLM.symm z‖ := by
  change r*Real.exp (Complex.log (Complex.equivRealProdCLM.symm z/polarComplexBase r θ)).re=_
  rw [Complex.log_re,Real.exp_log (norm_pos_iff.mpr (div_ne_zero hz (polarComplexBase_ne_zero hr θ))),
    norm_div,norm_polarComplexBase hr θ]
  field_simp

theorem contDiffWithinAt_polarScalarCartesian_closed {R r : ℝ} (hR : 0<R) (hr : R≤r) (θ : ℝ)
    (F : ℝ → AddCircle (2*Real.pi) → ℝ)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ×ℝ => F p.1 (p.2 : AddCircle (2*Real.pi)))
      (Ici R ×ˢ (univ : Set ℝ))) :
    ContDiffWithinAt ℝ 2 (polarScalarCartesian F)
      {z : ℝ×ℝ | R≤‖Complex.equivRealProdCLM.symm z‖} (realPolarPoint r θ) := by
  have hr0 : 0<r := hR.trans_le hr
  let S : Set (ℝ×ℝ) := {z | R≤‖Complex.equivRealProdCLM.symm z‖}
  have hz (z : ℝ×ℝ) (hz : z∈S) : Complex.equivRealProdCLM.symm z≠0 := by
    apply norm_pos_iff.mp
    exact hR.trans_le hz
  have hmap : MapsTo (polarLocalLogCoordinates r θ) S (Ici R ×ˢ (univ : Set ℝ)) := by
    intro z hz'
    exact ⟨by rw [polarLocalLogCoordinates_radius hr0 θ z (hz z hz')]; exact hz',mem_univ _⟩
  have himage : ContDiffWithinAt ℝ 2 (fun p : ℝ×ℝ => F p.1 (p.2 : AddCircle (2*Real.pi)))
      (Ici R ×ˢ (univ : Set ℝ)) (polarLocalLogCoordinates r θ (realPolarPoint r θ)) := by
    rw [polarLocalLogCoordinates_base hr0 θ]
    exact hF (r,θ) ⟨hr,mem_univ _⟩
  have hc := himage.comp (realPolarPoint r θ)
    (contDiffAt_polarLocalLogCoordinates hr0 θ).contDiffWithinAt hmap
  have he (z : ℝ×ℝ) (hz' : z∈S) : polarScalarCartesian F z=
      F (polarLocalLogCoordinates r θ z).1 ((polarLocalLogCoordinates r θ z).2 : AddCircle (2*Real.pi)) := by
    calc
      polarScalarCartesian F z=polarScalarCartesian F
          (realPolarPoint (polarLocalLogCoordinates r θ z).1 (polarLocalLogCoordinates r θ z).2) :=
        congrArg (polarScalarCartesian F) (polarLocalLogCoordinates_inverse hr0 θ z (hz z hz')).symm
      _ = _ := polarScalarCartesian_polar F (by
        change 0<r*Real.exp (polarLocalLog r θ z).re
        positivity) _
  have hb : realPolarPoint r θ∈S := by
    change R≤‖Complex.equivRealProdCLM.symm (realPolarPoint r θ)‖
    rw [complex_encode_realPolarPoint,norm_polarComplexBase hr0 θ]
    exact hr
  exact hc.congr he (he _ hb)

end Steklov.Realization.Analytic
