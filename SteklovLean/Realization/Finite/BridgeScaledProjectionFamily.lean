module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.BridgeProjectionBilipschitz
public import SteklovLean.Realization.Finite.BridgeRadiusUniformLog

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Divided differences of a real analytic function have a genuine smooth
removable value at the origin. -/
theorem analytic_divided_difference_smooth {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) :
    ContDiff ℝ ∞ (dslope f 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := hf 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have he : dslope f 0 =ᶠ[𝓝 x] (fun y => (f y-f 0)/y) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp only [dslope_of_ne f hy,slope_def_field,sub_zero]
    have hh : ContDiffAt ℝ ∞ (fun y => (f y-f 0)/y) x :=
      ((hf x).contDiffAt.sub contDiffAt_const).div contDiffAt_id hx
    exact hh.congr_of_eventuallyEq he

/-- The exact physical projection after division by its displacement scale,
with all removable scalar divided differences retained at zero scale. -/
def scaledRadiusProjectionParameter (u r : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1+u*(x.1*dslope Real.cosh 0 (r*x.1)*Real.cos (r*x.2)+
      x.2*dslope Real.cos 0 (r*x.2)+u*x.1*dslope Real.sinh 0 (r*x.1)*Real.cos (r*x.2)-u*x.1),
    (Real.cosh (r*x.1)+u*Real.sinh (r*x.1))*x.2*dslope Real.sin 0 (r*x.2))

/-- The scaled projection is smooth jointly in pole parameter, scale, and
both displacement variables, including zero scale. -/
theorem scaledRadiusProjectionParameter_contDiff :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => scaledRadiusProjectionParameter z.1 z.2.1 z.2.2) := by
  have hcosh : ContDiff ℝ ∞ (dslope Real.cosh 0) := analytic_divided_difference_smooth (fun _ => Real.analyticAt_cosh)
  have hcos : ContDiff ℝ ∞ (dslope Real.cos 0) := analytic_divided_difference_smooth (fun _ => Real.analyticAt_cos)
  have hsinh : ContDiff ℝ ∞ (dslope Real.sinh 0) := analytic_divided_difference_smooth (fun _ => Real.analyticAt_sinh)
  have hsin : ContDiff ℝ ∞ (dslope Real.sin 0) := analytic_divided_difference_smooth (fun _ => Real.analyticAt_sin)
  unfold scaledRadiusProjectionParameter
  fun_prop

/-- At every scale this is exactly the original orthogonal projection,
not merely its limiting Taylor model. -/
theorem scaledRadiusProjectionParameter_exact (u r : ℝ) (x : ℝ × ℝ) :
    r • scaledRadiusProjectionParameter u r x = radiusProjectionParameter u (r • x) := by
  have hcosh := sub_smul_dslope Real.cosh 0 (r*x.1)
  have hcos := sub_smul_dslope Real.cos 0 (r*x.2)
  have hsinh := sub_smul_dslope Real.sinh 0 (r*x.1)
  have hsin := sub_smul_dslope Real.sin 0 (r*x.2)
  simp only [sub_zero,smul_eq_mul,Real.cosh_zero,Real.cos_zero,Real.sinh_zero,Real.sin_zero,sub_zero] at hcosh hcos hsinh hsin
  have hc : Real.cosh (r*x.1) = 1+(r*x.1)*dslope Real.cosh 0 (r*x.1) := by linarith
  have hd : Real.cos (r*x.2) = 1+(r*x.2)*dslope Real.cos 0 (r*x.2) := by linarith
  have he : Real.sinh (r*x.1) = (r*x.1)*dslope Real.sinh 0 (r*x.1) := by linarith
  have hf : Real.sin (r*x.2) = (r*x.2)*dslope Real.sin 0 (r*x.2) := by linarith
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,scaledRadiusProjectionParameter,radiusProjectionParameter,Prod.fst,Prod.snd] <;>
    simp only [hc,hd,he,hf] <;> ring

/-- The removable value is the identity tangent map at zero scale. -/
theorem scaledRadiusProjectionParameter_zero (u : ℝ) (x : ℝ × ℝ) :
    scaledRadiusProjectionParameter u 0 x = x := by
  apply Prod.ext <;>
    simp [scaledRadiusProjectionParameter,dslope_same,Real.deriv_cosh,Real.deriv_cos,
      Real.deriv_sinh,Real.deriv_sin]

/-- One lower projection bound holds on the closed parameter interval,
including the two limiting tangent values. -/
theorem radiusProjectionParameter_uniform_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (-1) 1, ∀ h : ℝ × ℝ, ‖h‖ ≤ δ →
      (1/2:ℝ)*‖h‖ ≤ ‖radiusProjectionParameter u h‖ := by
  obtain ⟨δ,hδ,_,hbilip⟩ := physicalRadiusNormalizedCoordinates_uniform_bilipschitz
  refine ⟨δ,hδ,?_⟩
  intro u hu h hh
  let V : Set ℝ := {v | (1/2:ℝ)*‖h‖ ≤ ‖radiusProjectionParameter v h‖}
  have hcont : Continuous (fun v : ℝ => radiusProjectionParameter v h) := by
    unfold radiusProjectionParameter
    fun_prop
  have hclosed : IsClosed V := isClosed_le continuous_const hcont.norm
  have hsub : Ioo (-1:ℝ) 1 ⊆ V := by
    intro v hv
    have ht : Real.tanh (Real.artanh v) = v := Real.tanh_artanh hv
    have hhmem : h ∈ Metric.closedBall (0:ℝ × ℝ) δ := by
      simpa [Metric.mem_closedBall,dist_zero_right] using hh
    have hzmem : (0:ℝ × ℝ) ∈ Metric.closedBall 0 δ := by simp [hδ.le]
    have hb := ((hbilip (Real.artanh v)).1 h hhmem 0 hzmem).1
    have hz : physicalRadiusNormalizedCoordinates (Real.artanh v) (0:ℝ × ℝ) = 0 := by
      change physicalRadiusNormalizedCoordinates (Real.artanh v) (0,0) = (0,0)
      exact physicalRadiusNormalizedCoordinates_zero _
    rw [hz,sub_zero,sub_zero,← radiusProjectionParameter_tanh,ht] at hb
    exact hb
  have hclosure : Icc (-1:ℝ) 1 ⊆ V := by
    rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact hclosed.closure_subset_iff.mpr hsub
  exact hclosure hu

/-- The normalized physical projection stays uniformly nonzero on the fixed
unit annulus, including the zero-scale extension. -/
theorem scaledRadiusProjectionParameter_uniform_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (-1) 1, ∀ r : ℝ, |r| ≤ δ →
      ∀ x : ℝ × ℝ, ‖x‖ ≤ 2 →
        (1/2:ℝ)*‖x‖ ≤ ‖scaledRadiusProjectionParameter u r x‖ := by
  obtain ⟨δ₀,hδ₀,hbound⟩ := radiusProjectionParameter_uniform_lower
  let δ := δ₀/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro u hu r hr x hx
  by_cases hr0 : r = 0
  · subst r
    rw [scaledRadiusProjectionParameter_zero]
    linarith [norm_nonneg x]
  have hsmall : ‖r • x‖ ≤ δ₀ := by
    rw [norm_smul,Real.norm_eq_abs]
    have hh := mul_le_mul hr hx (norm_nonneg x) hδ.le
    dsimp [δ] at hh
    linarith
  have hh := hbound u hu (r • x) hsmall
  rw [← scaledRadiusProjectionParameter_exact,norm_smul,Real.norm_eq_abs,
    norm_smul,Real.norm_eq_abs] at hh
  have hrpos : 0 < |r| := abs_pos.mpr hr0
  nlinarith

/-- The exact geometric logarithm on a fixed annulus after dilation, with
the linear physical radial term subtracted. -/
def scaledPhysicalLogParameter (u r : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.log (((scaledRadiusProjectionParameter u r x).1^2+
    (scaledRadiusProjectionParameter u r x).2^2)/(x.1^2+x.2^2))/2-u*r/2*x.1

/-- The normalized logarithm is exactly the original physical correction
at every nonzero scale and nonzero displacement. -/
theorem scaledPhysicalLogParameter_exact (t r : ℝ) (hr : r ≠ 0)
    (x : ℝ × ℝ) (hx : x ≠ 0) :
    scaledPhysicalLogParameter (Real.tanh t) r x =
      Real.log (1+physicalRadiusLogIncrement t (r • x))/2-
        Real.tanh t/2*(r • x).1 := by
  have hx' : x ≠ (0,0) := by rw [show ((0,0):ℝ × ℝ) = 0 from rfl]; exact hx
  have hd : x.1^2+x.2^2 ≠ 0 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact (sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hx')).ne'
  have hratio : 1+physicalRadiusLogIncrement t (r • x) =
      ((scaledRadiusProjectionParameter (Real.tanh t) r x).1^2+
        (scaledRadiusProjectionParameter (Real.tanh t) r x).2^2)/(x.1^2+x.2^2) := by
    unfold physicalRadiusLogIncrement physicalRadiusRelativeError
    rw [physicalRadiusFlatDisplacement_sq,← radiusProjectionParameter_tanh,
      ← scaledRadiusProjectionParameter_exact]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp [hr,hd]
    ring
  unfold scaledPhysicalLogParameter
  rw [← hratio]
  simp only [Prod.smul_fst,smul_eq_mul]
  ring

/-- The logarithmic family has the expected zero value at zero scale. -/
theorem scaledPhysicalLogParameter_zero (u : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) :
    scaledPhysicalLogParameter u 0 x = 0 := by
  have hx' : x ≠ (0,0) := by rw [show ((0,0):ℝ × ℝ) = 0 from rfl]; exact hx
  have hd : x.1^2+x.2^2 ≠ 0 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact (sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hx')).ne'
  simp [scaledPhysicalLogParameter,scaledRadiusProjectionParameter_zero,hd]

/-- All joint jets of the blown-up exact logarithm are uniformly bounded
on one fixed annulus and one fixed scale interval, including zero scale. -/
theorem scaledPhysicalLogParameter_uniform_joint_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ u ∈ Icc (-1) 1, ∀ r : ℝ, |r| ≤ δ →
      ∀ x : ℝ × ℝ, (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) =>
          scaledPhysicalLogParameter z.1 z.2.1 z.2.2) (u,r,x) ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × (ℝ × ℝ) =>
          scaledPhysicalLogParameter z.1 z.2.1 z.2.2) (u,r,x)‖ ≤ B := by
  obtain ⟨δ,hδ,hproj⟩ := scaledRadiusProjectionParameter_uniform_lower
  let X : Set (ℝ × ℝ) := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let K : Set (ℝ × ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ (Icc (-δ) δ ×ˢ X)
  have hX : IsCompact X := by
    have he : X = {x | (1/2:ℝ) ≤ ‖x‖} ∩ Metric.closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hX)
  let f : ℝ × ℝ × (ℝ × ℝ) → ℝ := fun z => scaledPhysicalLogParameter z.1 z.2.1 z.2.2
  have hf (z : ℝ × ℝ × (ℝ × ℝ)) (hz : z ∈ K) : ContDiffAt ℝ ∞ f z := by
    have hnx : 0 < ‖z.2.2‖ := lt_of_lt_of_le (by norm_num) hz.2.2.1
    have hxne : z.2.2 ≠ (0,0) := by
      intro he
      have hn : ‖z.2.2‖ = 0 := by rw [he]; change ‖(0:ℝ × ℝ)‖ = 0; exact norm_zero
      linarith
    have hd : 0 < z.2.2.1^2+z.2.2.2^2 := by
      rw [← physicalRadiusFlatDisplacement_sq]
      exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hxne)
    have hsmall : |z.2.1| ≤ δ := abs_le.mpr hz.2.1
    have hlower := hproj z.1 hz.1 z.2.1 hsmall z.2.2 hz.2.2.2
    have hpne : scaledRadiusProjectionParameter z.1 z.2.1 z.2.2 ≠ (0,0) := by
      intro he
      rw [he] at hlower
      have hn : ‖((0,0):ℝ × ℝ)‖ = 0 := by change ‖(0:ℝ × ℝ)‖ = 0; exact norm_zero
      rw [hn] at hlower
      linarith
    have hp : 0 < (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).1^2+
        (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).2^2 := by
      rw [← physicalRadiusFlatDisplacement_sq]
      exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hpne)
    have hden : z.2.2.1^2+z.2.2.2^2 ≠ 0 := hd.ne'
    have hratio : ((scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).1^2+
        (scaledRadiusProjectionParameter z.1 z.2.1 z.2.2).2^2)/(z.2.2.1^2+z.2.2.2^2) ≠ 0 :=
      (div_pos hp hd).ne'
    have hps : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × (ℝ × ℝ) =>
      scaledRadiusProjectionParameter w.1 w.2.1 w.2.2) z := scaledRadiusProjectionParameter_contDiff.contDiffAt
    have hnum := (hps.fst.pow 2).add (hps.snd.pow 2)
    have hdenfun : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.2.2.1^2+w.2.2.2^2) z := by fun_prop
    have hq := hnum.div hdenfun hden
    have hl := hq.log hratio
    have hlinear : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × (ℝ × ℝ) => w.1*w.2.1/2*w.2.2.1) z := by fun_prop
    exact (hl.div_const 2).sub hlinear
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hf n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro u hu r hr x hxl hxu
  have hk : (u,r,x) ∈ K := ⟨hu,abs_le.mp hr,⟨hxl,hxu⟩⟩
  exact ⟨hf (u,r,x) hk,fun j hj => hbound (u,r,x) hk j hj⟩

/-- The linear scale derivative of the blown-up exact logarithmic correction
vanishes at every actual pole height and nonzero annular direction. -/
theorem scaledPhysicalLogParameter_scale_deriv_zero (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) :
    deriv (fun r : ℝ => scaledPhysicalLogParameter (Real.tanh t) r x) 0 = 0 := by
  obtain ⟨C,hC,hgeo⟩ := physicalRadius_relative_log_uniform_quadratic
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 ((0,0):ℝ × ℝ)) := by
    have hh : Continuous (fun r : ℝ => r • x) := by fun_prop
    simpa only [zero_smul,show ((0,0):ℝ × ℝ) = 0 from rfl] using hh.continuousAt.tendsto (x := (0:ℝ))
  have hev := ht.eventually hgeo
  have hbig : (fun r : ℝ => scaledPhysicalLogParameter (Real.tanh t) r x) =O[𝓝 0]
      (fun r : ℝ => r^2) := by
    apply IsBigO.of_bound (C*‖x‖^2)
    filter_upwards [hev] with r hr
    by_cases hr0 : r = 0
    · subst r
      rw [scaledPhysicalLogParameter_zero _ x hx]
      simp
    · have hbound := (hr t).1
      have he : scaledPhysicalLogParameter (Real.tanh t) r x =
          (Real.log (1+physicalRadiusLogIncrement t (r • x))-
            Real.tanh t*(r • x).1)/2 := by
        rw [scaledPhysicalLogParameter_exact t r hr0 x hx]
        ring
      rw [he,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [norm_smul,Real.norm_eq_abs] at hbound
      have hn : ‖r^2‖ = r^2 := by simp [Real.norm_eq_abs]
      rw [hn]
      have hb' : |Real.log (1+physicalRadiusLogIncrement t (r • x))-Real.tanh t*(r • x).1| ≤
          C*‖x‖^2*r^2 := by
        calc
          _ ≤ C*(|r| * ‖x‖)^2 := hbound
          _ = C*‖x‖^2*r^2 := by rw [mul_pow,sq_abs]; ring
      have hp : 0 ≤ C*‖x‖^2*r^2 := by positivity
      linarith
  have hlittle := hbig.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
  have hd : HasDerivAt (fun r : ℝ => scaledPhysicalLogParameter (Real.tanh t) r x) 0 0 := by
    apply (hasDerivAt_iff_isLittleO).2
    simpa [scaledPhysicalLogParameter_zero _ x hx] using hlittle
  exact hd.deriv


end SteklovLean.Realization.Finite.BridgeScale


