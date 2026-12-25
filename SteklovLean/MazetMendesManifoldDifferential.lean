module

public import SteklovLean.MazetMendesDifferential
public import SteklovLean.MazetMendesHalfCylinder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.MazetMendesManifoldDifferential
open MazetMendesParametrization MazetMendesHalfCylinder MazetMendesDifferential
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)


theorem reading_fderiv (α : ℝ) (x v : Model2) :
    fderiv ℝ (fun y : Model2 ↦ position α (y 0) (y 1)) x v =
      v 0 • timeVector α (x 0) (x 1) + v 1 • angleVector α (x 0) (x 1) := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hmap : HasFDerivAt (fun y : Model2 ↦ (y 0,y 1)) (p0.prod p1) x :=
    p0.hasFDerivAt.prodMk p1.hasFDerivAt
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ position α p.1 p.2) (x 0,x 1) :=
    (MazetMendesSecondDerivatives.smooth_position α).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp x hmap
  have heq : fderiv ℝ (fun y : Model2 ↦ position α (y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ position α p.1 p.2) (x 0,x 1)).comp (p0.prod p1) := h.fderiv
  rw [heq]
  exact fderiv_position_apply α (x 0,x 1) (v 0,v 1)

end SteklovLean.MazetMendesManifoldDifferential


