module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondKernel

@[expose] public section

/-! # Actual second radial differentiation and kernel cancellations -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set Filter
local instance localInstance_33a27384_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonSecondRadialValue (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, circlePoissonSecondRadialKernel r y * F (θ - y) ∂AddCircle.haarAddCircle

theorem hasDerivAt_circlePoissonRadialValue {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x : ℝ => circlePoissonRadialValue x F θ)
      (circlePoissonSecondRadialValue r F θ) r := by
  have hF : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => F (θ - p.2)) :=
    F.continuous.comp (continuous_const.sub continuous_snd)
  exact hasDerivAt_circleIntegral_of_continuousOn
    (F := fun x y => circlePoissonRadialKernel x y * F (θ - y))
    (G := fun x y => circlePoissonSecondRadialKernel x y * F (θ - y))
    (U := Ioo (0 : ℝ) 1) isOpen_Ioo
    (continuousOn_circlePoissonRadialKernel_joint.mul hF.continuousOn)
    (continuousOn_circlePoissonSecondRadialKernel_joint.mul hF.continuousOn)
    (fun y x hx => (hasDerivAt_circlePoissonRadialKernel hx.1.le hx.2 y).mul_const (F (θ - y)))
    ⟨hr0, hr1⟩

def logarithmicPoissonSecondRadial (F : C(AddCircle (2 * Real.pi), ℝ)) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Real.exp (-t) * circlePoissonRadialValue (Real.exp (-t)) F θ +
    (Real.exp (-t))^2 * circlePoissonSecondRadialValue (Real.exp (-t)) F θ

theorem hasDerivAt_logarithmicPoissonRadial (F : C(AddCircle (2 * Real.pi), ℝ))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => logarithmicPoissonRadial F x θ)
      (logarithmicPoissonSecondRadial F t θ) t := by
  have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hD := (hasDerivAt_circlePoissonRadialValue (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) F θ).comp t he
  convert! he.neg.mul hD using 1
  dsimp only [logarithmicPoissonSecondRadial, Function.comp_def, Pi.neg_apply]
  ring

theorem logarithmicPoisson_second_radial_deriv (F : C(AddCircle (2 * Real.pi), ℝ))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F y θ) x) t =
      logarithmicPoissonSecondRadial F t θ := by
  have he : (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F y θ) x) =ᶠ[𝓝 t]
      (fun x : ℝ => logarithmicPoissonRadial F x θ) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (hasDerivAt_logarithmicPoissonValue F hx θ).deriv
  exact ((hasDerivAt_logarithmicPoissonRadial F ht θ).congr_of_eventuallyEq he).deriv


theorem continuous_circlePoissonSecondRadialValue (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun p : Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
      circlePoissonSecondRadialValue p.1.val F p.2) := by
  let : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.isLocallyClosed.locallyCompactSpace
  have hk : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      circlePoissonSecondRadialKernel p.1.1.val p.2) := by
    have hp : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
        (p.1.1.val, p.2)) := by fun_prop
    have hc := continuousOn_circlePoissonSecondRadialKernel_joint.comp_continuous hp
      (fun p => ⟨p.1.1.property, mem_univ _⟩)
    simpa only [Function.comp_def] using! hc
  have hf : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      F (p.1.2 - p.2)) := F.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) (hk.mul hf) isCompact_univ

theorem continuous_logarithmicPoissonSecondRadial (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
      logarithmicPoissonSecondRadial F p.1.val p.2) := by
  have hr : Continuous (fun t : Ioi (0 : ℝ) => Real.exp (-t.val)) :=
    Real.continuous_exp.comp continuous_subtype_val.neg
  have hR : Continuous (fun t : Ioi (0 : ℝ) =>
      (⟨Real.exp (-t.val), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos t.property)⟩ : Ioo (0 : ℝ) 1)) :=
    hr.subtype_mk _
  have hp : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
      ((⟨Real.exp (-p.1.val), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.1.property)⟩ : Ioo (0 : ℝ) 1), p.2)) :=
    (hR.comp continuous_fst).prodMk continuous_snd
  have hc := (continuous_circlePoissonRadialValue F).comp hp
  have hc2 := (continuous_circlePoissonSecondRadialValue F).comp hp
  exact ((hr.comp continuous_fst).mul hc).add (((hr.comp continuous_fst).pow 2).mul hc2)


end Steklov.Realization.Analytic.Holder
