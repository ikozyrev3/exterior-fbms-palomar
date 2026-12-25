module

public import SteklovLean.FraserSargentHalfCylinderCharts
public import SteklovLean.MazetMendesSecondDerivatives

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.MazetMendesHalfCylinder
open MazetMendesProfiles MazetMendesParametrization MazetMendesSecondDerivatives
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
local instance localInstance_d55262b6_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev Model2 := EuclideanSpace ℝ (Fin 2)

def exteriorPosition (α : ℝ) (q : HalfCylinder 0) : Ambient :=
  WithLp.toLp 2 ![radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).re,
    radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).im, height α q.1]

theorem exteriorPosition_coe (α : ℝ) (t : Ici (0 : ℝ)) (θ : ℝ) :
    exteriorPosition α (t,(θ : AddCircle (2*Real.pi))) = position α t θ := by
  unfold exteriorPosition position coordinates
  rw [AddCircle.homeomorphCircle'_apply_mk]
  simp [Circle.coe_exp,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem continuous_position (α : ℝ) : Continuous (exteriorPosition α) := by
  have hc : Continuous (fun q : HalfCylinder 0 ↦ (AddCircle.homeomorphCircle' q.2 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.homeomorphCircle'.continuous.comp continuous_snd)
  have h : Continuous (fun q : HalfCylinder 0 ↦
      ![radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).re,
        radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).im,height α q.1]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [radius,height] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp h

theorem chart_reading (α a : ℝ) (p : EuclideanHalfSpace 2) :
    exteriorPosition α ((boundaryChart 0 a).symm p) = position α (p.1 0) (p.1 1) := by
  change exteriorPosition α (⟨0+p.1 0,_⟩,(p.1 1 : AddCircle (2*Real.pi))) = _
  rw [exteriorPosition_coe]
  change position α (0+p.1 0) (p.1 1) = _
  rw [zero_add]

theorem reading_smooth (α : ℝ) :
    ContDiff ℝ ∞ (fun x : Model2 ↦ position α (x 0) (x 1)) :=
  (smooth_position α).comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.prodMk
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)


end SteklovLean.MazetMendesHalfCylinder


