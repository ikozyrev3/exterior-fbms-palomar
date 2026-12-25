module

public import SteklovLean.MazetMendesManifoldDifferential

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff
namespace SteklovLean.MazetMendesTangentInjection
open MazetMendesParametrization MazetMendesHalfCylinder MazetMendesManifoldDifferential
open MazetMendesDifferential
open FraserSargentProperEmbedding (HalfCylinder)

theorem reading_injective {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi/2)
    (x : Model2) (hx : 0 ≤ x 0) :
    Function.Injective (fderiv ℝ (fun y : Model2 ↦ position α (y 0) (y 1)) x) := by
  intro v w hvw
  rw [reading_fderiv,reading_fderiv] at hvw
  have hp : (v 0,v 1) = (w 0,w 1) :=
    differential_injective hα hα1 (x 0,x 1) hx (by
      rw [fderiv_position_apply,fderiv_position_apply]
      exact hvw)
  ext i
  fin_cases i
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp


end SteklovLean.MazetMendesTangentInjection


