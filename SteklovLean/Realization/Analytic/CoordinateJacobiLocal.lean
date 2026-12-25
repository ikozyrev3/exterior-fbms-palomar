module

public import SteklovLean.Realization.Analytic.NeckTestOperator

@[expose] public section

/-! Locality and additivity of the actual coordinate Jacobi operator under
genuine second differentiability. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic
open Neck

theorem second_deriv_add_of_contDiffAt {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun x => f x+g x)) t=deriv (deriv f) t+deriv (deriv g) t := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
    (iteratedDeriv_fun_add (n := 2) hf hg)

theorem cylinderJacobi_add_of_contDiffAt {F G : ℝ × ℝ → ℝ} (t x : ℝ)
    (hF : ContDiffAt ℝ 2 F (t,x)) (hG : ContDiffAt ℝ 2 G (t,x)) :
    cylinderJacobi (fun p => F p+G p) (t,x)=cylinderJacobi F (t,x)+cylinderJacobi G (t,x) := by
  have hFr := hF.comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hGr := hG.comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hFa := hF.comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  have hGa := hG.comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  simp only [Function.comp_def,id_eq] at hFr hGr hFa hGa
  unfold cylinderJacobi
  dsimp only
  rw [second_deriv_add_of_contDiffAt hFr hGr,second_deriv_add_of_contDiffAt hFa hGa]
  ring

theorem cylinderJacobi_congr_nhds {F G : ℝ × ℝ → ℝ} (t x : ℝ)
    (h : F =ᶠ[𝓝 (t,x)] G) : cylinderJacobi F (t,x)=cylinderJacobi G (t,x) := by
  have hr := h.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto t)
  have ha := h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto x)
  simp only [Function.comp_def,id_eq] at hr ha
  unfold cylinderJacobi
  dsimp only
  rw [hr.deriv.deriv_eq,ha.deriv.deriv_eq,h.eq_of_nhds]

end Steklov.Realization.Analytic
