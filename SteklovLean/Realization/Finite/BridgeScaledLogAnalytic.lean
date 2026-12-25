module

public import SteklovLean.Realization.Finite.BridgeScaledProjectionFamily

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The genuine removable divided difference of an analytic real function
is analytic at every point, including the removable point. -/
theorem analytic_divided_difference_analytic {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (x : ℝ) : AnalyticAt ℝ (dslope f 0) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := hf 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have he : (fun y => (f y-f 0)/y) =ᶠ[𝓝 x] dslope f 0 := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp only [dslope_of_ne f hy,slope_def_field,sub_zero]
    exact (((hf x).sub analyticAt_const).div analyticAt_id hx).congr he

/-- The exact blown-up physical projection is jointly real analytic. -/
theorem scaledRadiusProjectionParameter_analyticAt
    (z : ℝ × ℝ × (ℝ × ℝ)) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × (ℝ × ℝ) =>
      scaledRadiusProjectionParameter z.1 z.2.1 z.2.2) z := by
  have hcosh (x : ℝ) : AnalyticAt ℝ (dslope Real.cosh 0) x := analytic_divided_difference_analytic (fun _ => Real.analyticAt_cosh) x
  have hcos (x : ℝ) : AnalyticAt ℝ (dslope Real.cos 0) x := analytic_divided_difference_analytic (fun _ => Real.analyticAt_cos) x
  have hsinh (x : ℝ) : AnalyticAt ℝ (dslope Real.sinh 0) x := analytic_divided_difference_analytic (fun _ => Real.analyticAt_sinh) x
  have hsin (x : ℝ) : AnalyticAt ℝ (dslope Real.sin 0) x := analytic_divided_difference_analytic (fun _ => Real.analyticAt_sin) x
  let Z := ℝ × ℝ × (ℝ × ℝ)
  have hu : AnalyticAt ℝ (fun z : Z => z.1) z := analyticAt_fst
  have hr : AnalyticAt ℝ (fun z : Z => z.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hx : AnalyticAt ℝ (fun z : Z => z.2.2.1) z := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hy : AnalyticAt ℝ (fun z : Z => z.2.2.2) z := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have ha := hr.mul hx
  have hb := hr.mul hy
  have hdc := (hcosh _).comp ha
  have hds := (hcos _).comp hb
  have hdh := (hsinh _).comp ha
  have hdt := (hsin _).comp hb
  have hc := Real.analyticAt_cos.comp hb
  have hh := Real.analyticAt_cosh.comp ha
  have hs := Real.analyticAt_sinh.comp ha
  change AnalyticAt ℝ (fun z : Z =>
    (z.2.2.1+z.1*(z.2.2.1*dslope Real.cosh 0 (z.2.1*z.2.2.1)*Real.cos (z.2.1*z.2.2.2)+
      z.2.2.2*dslope Real.cos 0 (z.2.1*z.2.2.2)+z.1*z.2.2.1*dslope Real.sinh 0 (z.2.1*z.2.2.1)*Real.cos (z.2.1*z.2.2.2)-z.1*z.2.2.1),
    (Real.cosh (z.2.1*z.2.2.1)+z.1*Real.sinh (z.2.1*z.2.2.1))*z.2.2.2*dslope Real.sin 0 (z.2.1*z.2.2.2))) z
  have hfirst := hx.add (hu.mul (((((hx.mul hdc).mul hc).add (hy.mul hds)).add
    (((hu.mul hx).mul hdh).mul hc)).sub (hu.mul hx)))
  exact hfirst.prod (((hh.add (hu.mul hs)).mul hy).mul hdt)

/-- Where the source displacement and its exact physical projection are
nonzero, the complete normalized logarithmic correction is real analytic. -/
theorem scaledPhysicalLogParameter_analyticAt
    (z : ℝ × ℝ × (ℝ × ℝ)) (hx : z.2.2 ≠ 0)
    (hp : scaledRadiusProjectionParameter z.1 z.2.1 z.2.2 ≠ 0) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × (ℝ × ℝ) =>
      scaledPhysicalLogParameter z.1 z.2.1 z.2.2) z := by
  have hx' : z.2.2 ≠ (0,0) := hx
  have hp' : scaledRadiusProjectionParameter z.1 z.2.1 z.2.2 ≠ (0,0) := hp
  have hd : 0 < z.2.2.1^2+z.2.2.2^2 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hx')
  have hp0 : 0 < (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).1^2+
      (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).2^2 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hp')
  have hps := scaledRadiusProjectionParameter_analyticAt z
  have hpf := analyticAt_fst.comp hps
  have hpsnd := analyticAt_snd.comp hps
  have hnum := (hpf.pow 2).add (hpsnd.pow 2)
  have hden : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.2.1^2+w.2.2.2^2) z := by
    have hx : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.2.1) z := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hy : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.2.2) z := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    exact (hx.pow 2).add (hy.pow 2)
  have hq := hnum.div hden hd.ne'
  have hl0 : AnalyticAt ℝ Real.log
      (((scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).1^2+
        (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).2^2)/(z.2.2.1^2+z.2.2.2^2)) :=
    analyticAt_log (div_pos hp0 hd)
  have hl := hl0.comp (x := z) hq
  have hlinear : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.1*w.2.1/2*w.2.2.1) z := by
    have hu : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.1) z := analyticAt_fst
    have hr : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.1) z := analyticAt_fst.comp analyticAt_snd
    have hx : AnalyticAt ℝ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.2.1) z := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    exact ((hu.mul hr).div_const).mul hx
  exact (hl.div_const).sub hlinear


end SteklovLean.Realization.Finite.BridgeScale


