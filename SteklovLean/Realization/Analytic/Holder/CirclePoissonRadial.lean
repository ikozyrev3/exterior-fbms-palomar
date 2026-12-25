module

public import SteklovLean.Realization.Analytic.Holder.CircleLocalParametricDerivative
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHalfCylinder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialKernel

@[expose] public section

/-! # Genuine interior radial differentiation of the Poisson reference -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set Filter
local instance localInstance_00669d69_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonRadialValue (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, circlePoissonRadialKernel r y * F (θ - y) ∂AddCircle.haarAddCircle

theorem hasDerivAt_circlePoissonIntegral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x : ℝ => ∫ y, circlePoissonKernel x y * F (θ - y) ∂AddCircle.haarAddCircle)
      (circlePoissonRadialValue r F θ) r := by
  have hF : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => F (θ - p.2)) :=
    F.continuous.comp (continuous_const.sub continuous_snd)
  exact hasDerivAt_circleIntegral_of_continuousOn
    (F := fun x y => circlePoissonKernel x y * F (θ - y))
    (G := fun x y => circlePoissonRadialKernel x y * F (θ - y))
    (U := Ioo (0 : ℝ) 1) isOpen_Ioo
    (continuousOn_circlePoissonKernel_joint.mul hF.continuousOn)
    (continuousOn_circlePoissonRadialKernel_joint.mul hF.continuousOn)
    (fun y x hx => (hasDerivAt_circlePoissonKernel hx.1.le hx.2 y).mul_const (F (θ - y)))
    ⟨hr0, hr1⟩

theorem hasDerivAt_circlePoissonFamily_radius {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => circlePoissonFamily x F θ) (circlePoissonRadialValue r F θ) r := by
  apply (hasDerivAt_circlePoissonIntegral hr0 hr1 F θ).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr0 hr1] with x hx
  rw [circlePoissonFamily_eq hx.1.le hx.2]
  rfl

/-- An ambient formula agreeing exactly with the closed half-cylinder
reference at every nonnegative height. -/
def logarithmicPoissonValue (F : C(AddCircle (2 * Real.pi), ℝ)) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ := circlePoissonFamily (Real.exp (-t)) F θ

theorem logarithmicPoissonValue_eq_halfCylinder (F : C(AddCircle (2 * Real.pi), ℝ))
    (t : Ici (0 : ℝ)) (θ : AddCircle (2 * Real.pi)) :
    logarithmicPoissonValue F t.val θ = halfCylinderPoisson F (t, θ) := rfl

def logarithmicPoissonRadial (F : C(AddCircle (2 * Real.pi), ℝ)) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  -Real.exp (-t) * circlePoissonRadialValue (Real.exp (-t)) F θ

theorem hasDerivAt_logarithmicPoissonValue (F : C(AddCircle (2 * Real.pi), ℝ))
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    HasDerivAt (fun x => logarithmicPoissonValue F x θ) (logarithmicPoissonRadial F t θ) t := by
  have h := (hasDerivAt_circlePoissonFamily_radius (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) F θ).comp t
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
  convert! h using 1
  simp only [logarithmicPoissonRadial, neg_mul, mul_neg, mul_one]
  ring

/-- Joint continuity of the actual radial derivative integral on the open
radius interval, derived under the compact angular integral. -/
theorem continuous_circlePoissonRadialValue (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun p : Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
      circlePoissonRadialValue p.1.val F p.2) := by
  let : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.isLocallyClosed.locallyCompactSpace
  have hk : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      circlePoissonRadialKernel p.1.1.val p.2) := by
    have hp : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
        (p.1.1.val, p.2)) := by fun_prop
    have hc := continuousOn_circlePoissonRadialKernel_joint.comp_continuous hp
      (fun p => ⟨p.1.1.property, mem_univ _⟩)
    simpa only [Function.comp_def] using! hc
  have hf : Continuous (fun p : (Ioo (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      F (p.1.2 - p.2)) := F.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) (hk.mul hf) isCompact_univ

theorem continuous_logarithmicPoissonRadial (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
      logarithmicPoissonRadial F p.1.val p.2) := by
  have hr : Continuous (fun t : Ioi (0 : ℝ) => Real.exp (-t.val)) :=
    Real.continuous_exp.comp continuous_subtype_val.neg
  have hR : Continuous (fun t : Ioi (0 : ℝ) =>
      (⟨Real.exp (-t.val), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos t.property)⟩ : Ioo (0 : ℝ) 1)) :=
    hr.subtype_mk _
  have hp : Continuous (fun p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi) =>
      ((⟨Real.exp (-p.1.val), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.1.property)⟩ : Ioo (0 : ℝ) 1), p.2)) :=
    (hR.comp continuous_fst).prodMk continuous_snd
  have hc := (continuous_circlePoissonRadialValue F).comp hp
  exact (hr.comp continuous_fst).neg.mul hc

theorem hasDerivAt_circlePoissonRadialValue_angle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (θ : AddCircle (2 * Real.pi))) θ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonRadialValue r F (x : AddCircle (2 * Real.pi)))
      (circlePoissonRadialValue r G (θ : AddCircle (2 * Real.pi))) θ := by
  have hk : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0, hr1⟩, mem_univ y⟩)
  exact hasDerivAt_circleKernelConvolutionMap ⟨circlePoissonRadialKernel r, hk⟩ F G hd θ

theorem hasDerivAt_logarithmicPoissonValue_angle (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (θ : AddCircle (2 * Real.pi))) θ) (t θ : ℝ) :
    HasDerivAt (fun x : ℝ => logarithmicPoissonValue F t (x : AddCircle (2 * Real.pi)))
      (logarithmicPoissonValue G t (θ : AddCircle (2 * Real.pi))) θ :=
  hasDerivAt_circlePoissonFamily F G hd (Real.exp (-t)) θ

theorem hasDerivAt_logarithmicPoissonRadial_angle (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (θ : AddCircle (2 * Real.pi))) θ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => logarithmicPoissonRadial F t (x : AddCircle (2 * Real.pi)))
      (logarithmicPoissonRadial G t (θ : AddCircle (2 * Real.pi))) θ :=
  (hasDerivAt_circlePoissonRadialValue_angle (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) F G hd θ).const_mul (-Real.exp (-t))


end Steklov.Realization.Analytic.Holder
