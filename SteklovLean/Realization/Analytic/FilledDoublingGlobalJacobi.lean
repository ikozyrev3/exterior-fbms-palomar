module

public import SteklovLean.Realization.Analytic.FilledDoublingArticleOmega
public import SteklovLean.Realization.Analytic.FilledDoublingCollarNativeJacobi
public import SteklovLean.Realization.Analytic.FilledDoublingOrthonormalFrame

@[expose] public section

/-! The genuine global Omega-conjugated native Jacobi operator and its
local identification with the already derived collar operator. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck Filter

theorem filledDoublingNativeScalarJacobi_congr_nhds {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    {u v : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ) (he : u =ᶠ[nhds p] v)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    filledDoublingNativeScalarJacobi hd0 hd u p=filledDoublingNativeScalarJacobi hd0 hd v p := by
  have h1 := filledDoublingNativeScalarJacobi_eq_cylinder hd0 hd p hu
  have h2 := filledDoublingNativeScalarJacobi_eq_cylinder hd0 hd p hv
  have hr := he.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto p.1)
  have ha := he.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto p.2)
  simp only [Function.comp_def,id_eq] at hr ha
  unfold rotationalCylinderJacobi at h1 h2
  dsimp only at h1 h2
  simp only [Prod.eta] at h1 h2
  rw [hr.deriv.deriv_eq,ha.deriv.deriv_eq,he.eq_of_nhds] at h1
  exact mul_left_cancel₀ (pow_ne_zero 2 (filledDoublingScale_pos_all hd0 hd p.1).ne') (h1.trans h2.symm)

theorem filledDoublingArticleOmega_eventually_collar {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) (hp : ‖(filledDoublingNativeImmersion hd0 hd).toFun p‖<2) :
    filledDoublingArticleOmega d =ᶠ[nhds p] (fun q => Real.exp (-filledDoublingLogRadius d q.1)) := by
  have hc := (filledDoublingNativeImmersion hd0 hd).contMDiff_two.continuous
  have hn : {q | ‖(filledDoublingNativeImmersion hd0 hd).toFun q‖<2}∈nhds p :=
    (isOpen_lt hc.norm continuous_const).mem_nhds hp
  filter_upwards [hn] with q hq
  exact filledDoublingArticleOmega_collar hd0 hd q hq.le

def filledDoublingNativeGlobalConjugatedJacobi {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  filledDoublingArticleOmega d p*filledDoublingNativeScalarJacobi hd0 hd
    (fun q => u q/filledDoublingArticleOmega d q) p


end Steklov.Realization.Analytic
