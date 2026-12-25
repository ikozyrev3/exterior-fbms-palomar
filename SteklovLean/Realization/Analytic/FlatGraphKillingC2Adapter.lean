module

public import SteklovLean.Realization.Analytic.FlatGraphFluxGeometry

@[expose] public section

noncomputable section
namespace Steklov.Realization.Analytic
open Filter Topology

abbrev FlatGraphCoordinate := ℝ × ℝ

def flatGraphCoordinateX : FlatGraphCoordinate := (1, 0)
def flatGraphCoordinateY : FlatGraphCoordinate := (0, 1)

def flatGraphHeightPx (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ f z flatGraphCoordinateX

def flatGraphHeightPy (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ f z flatGraphCoordinateY

def flatGraphHeightFxx (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ (flatGraphHeightPx f) z flatGraphCoordinateX

def flatGraphHeightFxy (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ (flatGraphHeightPx f) z flatGraphCoordinateY

def flatGraphHeightFyx (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ (flatGraphHeightPy f) z flatGraphCoordinateX

def flatGraphHeightFyy (f : FlatGraphCoordinate → ℝ) (z : FlatGraphCoordinate) : ℝ :=
  fderiv ℝ (flatGraphHeightPy f) z flatGraphCoordinateY

def flatGraphKillingHeightKx (f : FlatGraphCoordinate → ℝ) (a b : ℝ)
    (z : FlatGraphCoordinate) : ℝ := a * z.2 + b * f z

def flatGraphKillingHeightKy (f : FlatGraphCoordinate → ℝ) (a c : ℝ)
    (z : FlatGraphCoordinate) : ℝ := -a * z.1 + c * f z

def flatGraphKillingHeightKz (b c : ℝ) (z : FlatGraphCoordinate) : ℝ :=
  -b * z.1 - c * z.2

def flatGraphKillingHeightW (f : FlatGraphCoordinate → ℝ)
    (z : FlatGraphCoordinate) : ℝ :=
  flatGraphW (flatGraphHeightPx f z, flatGraphHeightPy f z)

theorem flatGraphHeightPx_hasDerivAt_x (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => flatGraphHeightPx f (t, y))
      (flatGraphHeightFxx f (x, y)) x := by
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ f) (x, y) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpx : ContDiffAt ℝ 1 (fun z => (fderiv ℝ f z) flatGraphCoordinateX) (x, y) := by
    exact hgrad.clm_apply contDiffAt_const
  have hpx' := hpx.differentiableAt_one.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, y)) flatGraphCoordinateX x := by
      simpa [flatGraphCoordinateX] using
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc := hpx'.comp_hasDerivAt x hline
  change HasDerivAt (fun t => (fderiv ℝ f (t, y)) flatGraphCoordinateX)
    ((fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateX) (x, y))
      flatGraphCoordinateX) x
  exact hc

theorem flatGraphHeightPx_hasDerivAt_y (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => flatGraphHeightPx f (x, t))
      (flatGraphHeightFxy f (x, y)) y := by
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ f) (x, y) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpx : ContDiffAt ℝ 1 (fun z => (fderiv ℝ f z) flatGraphCoordinateX) (x, y) := by
    exact hgrad.clm_apply contDiffAt_const
  have hpx' := hpx.differentiableAt_one.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (x, t)) flatGraphCoordinateY y := by
      simpa [flatGraphCoordinateY] using
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hc := hpx'.comp_hasDerivAt y hline
  change HasDerivAt (fun t => (fderiv ℝ f (x, t)) flatGraphCoordinateX)
    ((fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateX) (x, y))
      flatGraphCoordinateY) y
  exact hc

theorem flatGraphHeightPy_hasDerivAt_x (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => flatGraphHeightPy f (t, y))
      (flatGraphHeightFyx f (x, y)) x := by
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ f) (x, y) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpy : ContDiffAt ℝ 1 (fun z => (fderiv ℝ f z) flatGraphCoordinateY) (x, y) := by
    exact hgrad.clm_apply contDiffAt_const
  have hpy' := hpy.differentiableAt_one.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, y)) flatGraphCoordinateX x := by
    simpa [flatGraphCoordinateX] using
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc := hpy'.comp_hasDerivAt x hline
  change HasDerivAt (fun t => (fderiv ℝ f (t, y)) flatGraphCoordinateY)
    ((fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateY) (x, y))
      flatGraphCoordinateX) x
  exact hc

theorem flatGraphHeightPy_hasDerivAt_y (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => flatGraphHeightPy f (x, t))
      (flatGraphHeightFyy f (x, y)) y := by
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ f) (x, y) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hpy : ContDiffAt ℝ 1 (fun z => (fderiv ℝ f z) flatGraphCoordinateY) (x, y) := by
    exact hgrad.clm_apply contDiffAt_const
  have hpy' := hpy.differentiableAt_one.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (x, t)) flatGraphCoordinateY y := by
      simpa [flatGraphCoordinateY] using
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hc := hpy'.comp_hasDerivAt y hline
  change HasDerivAt (fun t => (fderiv ℝ f (x, t)) flatGraphCoordinateY)
    ((fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateY) (x, y))
      flatGraphCoordinateY) y
  exact hc

theorem flatGraphHeight_hasDerivAt_x (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => f (t, y)) (flatGraphHeightPx f (x, y)) x := by
  have hdiff := (hf.of_le (by norm_num)).differentiableAt_one
  have hline : HasDerivAt (fun t : ℝ => (t, y)) flatGraphCoordinateX x := by
    simpa [flatGraphCoordinateX] using
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt x hline
  simpa [flatGraphCoordinateX, flatGraphHeightPx, Function.comp_def] using hc

theorem flatGraphHeight_hasDerivAt_y (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    HasDerivAt (fun t => f (x, t)) (flatGraphHeightPy f (x, y)) y := by
  have hdiff := (hf.of_le (by norm_num)).differentiableAt_one
  have hline : HasDerivAt (fun t : ℝ => (x, t)) flatGraphCoordinateY y := by
    simpa [flatGraphCoordinateY] using
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt y hline
  simpa [flatGraphCoordinateY, flatGraphHeightPy, Function.comp_def] using hc

theorem hasDerivAt_flatGraphW_coords (p q : ℝ → ℝ) (p' q' : ℝ) (t : ℝ)
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => flatGraphW (p s, q s))
      ((p t * p' + q t * q') / flatGraphW (p t, q t)) t := by
  have hp2 : HasDerivAt (p ^ 2) (2 * p t * p') t := by
    exact (hp.pow 2).congr_deriv (by norm_num [pow_one])
  have hq2 : HasDerivAt (q ^ 2) (2 * q t * q') t := by
    exact (hq.pow 2).congr_deriv (by norm_num [pow_one])
  have hsum0 : HasDerivAt (fun s => p s ^ 2 + q s ^ 2)
      (2 * p t * p' + 2 * q t * q') t := hp2.add hq2
  have hsum : HasDerivAt (fun s => 1 + (p s ^ 2 + q s ^ 2))
      (2 * p t * p' + 2 * q t * q') t := by
    exact hsum0.const_add 1
  have hroot := hsum.sqrt (by positivity : 1 + (p t ^ 2 + q t ^ 2) ≠ 0)
  have hw : flatGraphW (p t, q t) ≠ 0 := (flatGraphW_pos (p t, q t)).ne'
  change HasDerivAt (fun s => Real.sqrt (1 + (p s ^ 2 + q s ^ 2)))
    ((2 * p t * p' + 2 * q t * q') / (2 * Real.sqrt (1 + (p t ^ 2 + q t ^ 2)))) t
    at hroot
  have hfun : (fun s => flatGraphW (p s, q s)) =
      (fun s => Real.sqrt (1 + (p s ^ 2 + q s ^ 2))) := by
    funext s
    simp [flatGraphW, add_assoc]
  have hrootW := hroot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s => congrFun hfun s))
  have hcoef : (2 * p t * p' + 2 * q t * q') /
      (2 * Real.sqrt (1 + (p t ^ 2 + q t ^ 2))) =
    (p t * p' + q t * q') / flatGraphW (p t, q t) := by
    rw [flatGraphW]
    have hspos : 0 < Real.sqrt (1 + (p t ^ 2 + q t ^ 2)) := by positivity
    field_simp [ne_of_gt hspos]
    ring_nf
  exact hrootW.congr_deriv hcoef

/-- The coordinate derivatives needed for the planar graph Killing-current
divergence identity. -/
structure FlatGraphKillingCoordinateDerivatives
    (px py kx ky kz w fxx fxy fyy : FlatGraphPlaneVector → ℝ)
    (x y a b c : ℝ) : Prop where
  px_x : HasDerivAt (fun t => px (t, y)) (fxx (x, y)) x
  py_x : HasDerivAt (fun t => py (t, y)) (fxy (x, y)) x
  kx_x : HasDerivAt (fun t => kx (t, y)) (b * px (x, y)) x
  ky_x : HasDerivAt (fun t => ky (t, y)) (-a + c * px (x, y)) x
  kz_x : HasDerivAt (fun t => kz (t, y)) (-b) x
  w_x : HasDerivAt (fun t => w (t, y))
    ((px (x, y) * fxx (x, y) + py (x, y) * fxy (x, y)) / w (x, y)) x
  px_y : HasDerivAt (fun t => px (x, t)) (fxy (x, y)) y
  py_y : HasDerivAt (fun t => py (x, t)) (fyy (x, y)) y
  kx_y : HasDerivAt (fun t => kx (x, t)) (a + b * py (x, y)) y
  ky_y : HasDerivAt (fun t => ky (x, t)) (c * py (x, y)) y
  kz_y : HasDerivAt (fun t => kz (x, t)) (-c) y
  w_y : HasDerivAt (fun t => w (x, t))
    ((px (x, y) * fxy (x, y) + py (x, y) * fyy (x, y)) / w (x, y)) y

theorem flatGraphHeightFxy_eq_fyx (f : FlatGraphCoordinate → ℝ) (x y : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    flatGraphHeightFxy f (x, y) = flatGraphHeightFyx f (x, y) := by
  let f' : FlatGraphCoordinate → FlatGraphCoordinate →L[ℝ] ℝ := fderiv ℝ f
  let f'' : FlatGraphCoordinate → FlatGraphCoordinate →L[ℝ]
      FlatGraphCoordinate →L[ℝ] ℝ := fderiv ℝ f'
  have hev : ∀ᶠ z in 𝓝 (x, y), HasFDerivAt f (f' z) z := by
    filter_upwards [hf.eventually (by norm_num)] with z hz
    exact (hz.of_le (by norm_num)).differentiableAt_one.hasFDerivAt
  have hreg : ContDiffAt ℝ 1 f' (x, y) := by
    exact hf.fderiv_right (m := 1) (by norm_num)
  have hsecond : HasFDerivAt f' (f'' (x, y)) (x, y) :=
    hreg.differentiableAt_one.hasFDerivAt
  have hs := second_derivative_symmetric_of_eventually hev hsecond
    flatGraphCoordinateX flatGraphCoordinateY
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    hreg.differentiableAt_one
  have hconstX : DifferentiableAt ℝ
      (fun _ : FlatGraphCoordinate => flatGraphCoordinateX) (x, y) :=
    differentiableAt_const flatGraphCoordinateX
  have hconstY : DifferentiableAt ℝ
      (fun _ : FlatGraphCoordinate => flatGraphCoordinateY) (x, y) :=
    differentiableAt_const flatGraphCoordinateY
  change (fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateX) (x, y))
      flatGraphCoordinateY =
    (fderiv ℝ (fun z => (fderiv ℝ f z) flatGraphCoordinateY) (x, y))
      flatGraphCoordinateX
  rw [fderiv_clm_apply hdiff hconstX, fderiv_clm_apply hdiff hconstY]
  simpa [f', f'', ContinuousLinearMap.flip_apply] using hs.symm

theorem flatGraphKillingCoordinateDerivatives_of_c2
    (f : FlatGraphCoordinate → ℝ) (x y a b c : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    FlatGraphKillingCoordinateDerivatives
      (flatGraphHeightPx f) (flatGraphHeightPy f)
      (flatGraphKillingHeightKx f a b) (flatGraphKillingHeightKy f a c)
      (flatGraphKillingHeightKz b c) (flatGraphKillingHeightW f)
      (flatGraphHeightFxx f) (flatGraphHeightFxy f) (flatGraphHeightFyy f)
      x y a b c := by
  have hpxx := flatGraphHeightPx_hasDerivAt_x f x y hf
  have hpxy := flatGraphHeightPx_hasDerivAt_y f x y hf
  have hpyx := flatGraphHeightPy_hasDerivAt_x f x y hf
  have hpyy := flatGraphHeightPy_hasDerivAt_y f x y hf
  have hfx := flatGraphHeight_hasDerivAt_x f x y hf
  have hfy := flatGraphHeight_hasDerivAt_y f x y hf
  constructor
  · exact hpxx
  · convert hpyx using 1
    exact flatGraphHeightFxy_eq_fyx f x y hf
  · change HasDerivAt (fun t => a * y + b * f (t, y)) (b * flatGraphHeightPx f (x, y)) x
    exact (hfx.const_mul b).const_add (a * y)
  · change HasDerivAt (fun t => (-a) * t + c * f (t, y))
      (-a + c * flatGraphHeightPx f (x, y)) x
    change HasDerivAt ((fun t => (-a) * t) + (fun t => c * f (t, y))) _ _
    simpa [Function.id_def] using ((hasDerivAt_id x).const_mul (-a)).add (hfx.const_mul c)
  · change HasDerivAt ((fun t => (-b) * t) + (fun _ => -(c * y))) (-b) x
    simpa [Function.id_def] using ((hasDerivAt_id x).const_mul (-b)).add
      (hasDerivAt_const x (-c * y))
  · have hw := hasDerivAt_flatGraphW_coords
      (fun t => flatGraphHeightPx f (t, y))
      (fun t => flatGraphHeightPy f (t, y))
      (flatGraphHeightFxx f (x, y)) (flatGraphHeightFxy f (x, y)) x hpxx
      (by
        convert hpyx using 1
        exact flatGraphHeightFxy_eq_fyx f x y hf)
    exact hw
  · exact hpxy
  · exact hpyy
  · change HasDerivAt ((fun t => a * t) + (fun t => b * f (x, t)))
      (a + b * flatGraphHeightPy f (x, y)) y
    simpa [Function.id_def] using ((hasDerivAt_id y).const_mul a).add (hfy.const_mul b)
  · change HasDerivAt (fun t => -a * x + c * f (x, t))
      (c * flatGraphHeightPy f (x, y)) y
    exact (hfy.const_mul c).const_add (-a * x)
  · change HasDerivAt ((fun _ => -b * x) + (fun t => -(c * t))) (-c) y
    simpa [Function.id_def, neg_mul] using (hasDerivAt_const y (-b * x)).add
      ((hasDerivAt_id y).const_mul (-c))
  · have hw := hasDerivAt_flatGraphW_coords
      (fun t => flatGraphHeightPx f (x, t))
      (fun t => flatGraphHeightPy f (x, t))
      (flatGraphHeightFxy f (x, y)) (flatGraphHeightFyy f (x, y)) y hpxy hpyy
    exact hw

end Steklov.Realization.Analytic


