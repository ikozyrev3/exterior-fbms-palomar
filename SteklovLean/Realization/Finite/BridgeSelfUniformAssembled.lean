module

public import SteklovLean.Realization.Finite.BridgeFarDirectTwoVariable
public import SteklovLean.Realization.Finite.BridgeSelfUniformTaylor
public import SteklovLean.Realization.Finite.GreenFirstModeUniformC2
public import SteklovLean.Realization.Finite.GreenZeroLogUniformTaylor

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Uniform critical-scale quadratic-logarithmic Taylor control for the
actual interior pole regular part, including the source itself. -/
theorem interior_regular_critical_uniform_taylor (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x xp θ R : ℝ,
      |x| ≤ M → |xp| ≤ M → |x-xp| ≤ R → |θ| ≤ R → R ≤ 1 →
      let c := realizationCriticalParameter d
      let s := realizationCriticalHeight d+xp
      let t := realizationCriticalHeight d+x
      let f := interiorPoleRegularPartLift c s
      |f (t,θ)-f (s,0)-fderiv ℝ f (s,0) (t-s,θ)| ≤
        C * R^2 * (2+Real.log (2/R)) := by
  obtain ⟨C₀,hC₀,hzero⟩ := greenZeroLogRegularPart_parameter_uniform_taylor
  obtain ⟨Cr,hCr,hreflected⟩ := reflected_absolute_critical_uniform_taylor M hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let C := C₀+56+80*Real.exp (2*M)+2*Cr
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hreflected,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d href hg hd hdhalf x xp θ R hx hxp hr ha hR c s t f
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have hcHalf : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf.le
  have hcrit : criticality c ≠ 0 := by
    dsimp [c]
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact hd.ne'
  have hsfar : Real.artanh c+1 < s := by simpa [c,s] using (hg xp hxp).1
  have htfar : Real.artanh c+1 < t := by simpa [c,t] using (hg x hx).1
  have hart : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hRp : 0 ≤ R := le_trans (abs_nonneg _) ha
  have hθπ : |θ| ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hlog : 0 ≤ Real.log (2/R) := by
    by_cases hR0 : R = 0
    · rw [hR0]; norm_num
    · apply Real.log_nonneg
      apply (le_div_iff₀ (lt_of_le_of_ne hRp (Ne.symm hR0))).2
      linarith
  let p : ℝ × ℝ := (s,0)
  let q : ℝ × ℝ := (t,θ)
  let v : ℝ × ℝ := (t-s,θ)
  let z := greenZeroLogRegularPart c s
  let m := greenRegularizedHigherMode c 1 s
  let g := greenDirectSeries s
  let r := greenReflectedSeries c s
  let G : ℝ × ℝ → ℝ := fun y => z y + m y + 2*g y - 2*r y
  have hz : DifferentiableAt ℝ z p :=
    (greenZeroLogRegularPart_contDiffAt_two hcrit s s 0 (by simp [Real.pi_pos.le])).differentiableAt (by norm_num)
  have hm : DifferentiableAt ℝ m p :=
    (greenRegularizedHigherMode_contDiff_two hc.1 hc.2 hcrit (n := 1) (by omega) s).differentiable (by norm_num) p
  have hg' : DifferentiableAt ℝ g p := (greenDirectSeries_hasFDerivAt_pole s).differentiableAt
  have hr' : DifferentiableAt ℝ r p := by
    have hh := greenReflectedSeries_joint_contDiffAt hc.1 hc.2 ((s,s),0) hsfar hsfar
    have hmap : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => ((y.1,s),y.2)) p := by fun_prop
    exact ((hh.of_le (by simp)).comp p hmap).differentiableAt (by norm_num)
  have hlocal : f =ᶠ[𝓝 p] G := by
    have hsource : Real.artanh c < s := by linarith
    filter_upwards [(continuous_fst.tendsto p) (Ioi_mem_nhds hsource)] with y hy
    change interiorPoleRegularPartLift c s y = G y
    rw [interiorPoleRegularPartLift_eq_fourier hc.1 hc.2 hsource y hy.le]
    dsimp [G,z,m,g,r,greenFourierPoleRegularPart,greenRegularizedPositiveField]
    rw [greenRegularizedHigherSeries_eq_parts hc.1 hc.2 hsource y hy.le]
    ring
  have hqeq : f q = G q := by
    have hsource : Real.artanh c < s := by linarith
    change interiorPoleRegularPartLift c s q = G q
    rw [interiorPoleRegularPartLift_eq_fourier hc.1 hc.2 hsource q (by dsimp [q]; linarith)]
    dsimp [G,z,m,g,r,greenFourierPoleRegularPart,greenRegularizedPositiveField]
    rw [greenRegularizedHigherSeries_eq_parts hc.1 hc.2 hsource q (by dsimp [q]; linarith)]
    ring
  have hde : fderiv ℝ f p = fderiv ℝ G p := hlocal.fderiv_eq
  have hdeG : fderiv ℝ G p = fderiv ℝ z p + fderiv ℝ m p +
      (2:ℝ) • fderiv ℝ g p - (2:ℝ) • fderiv ℝ r p := by
    change fderiv ℝ ((z+m+(fun y => 2*g y))-(fun y => 2*r y)) p = _
    rw [fderiv_sub ((hz.add hm).add (hg'.const_mul 2)) (hr'.const_mul 2),
      fderiv_add (hz.add hm) (hg'.const_mul 2), fderiv_add hz hm,
      fderiv_const_mul hg' (2:ℝ),fderiv_const_mul hr' (2:ℝ)]
  have hrepr : f q-f p-fderiv ℝ f p v =
      (z q-z p-fderiv ℝ z p v) + (m q-m p-fderiv ℝ m p v) +
      2*(g q-g p-fderiv ℝ g p v) - 2*(r q-r p-fderiv ℝ r p v) := by
    rw [hqeq,hlocal.eq_of_nhds,hde,hdeG]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    dsimp [G]
    ring
  have htr : t-s = x-xp := by dsimp [s,t]; ring
  have hvnorm : ‖v‖ ≤ R := by
    dsimp [v]
    simp only [Prod.norm_def,Real.norm_eq_abs,htr]
    exact max_le hr ha
  have hv2 : ‖v‖^2 ≤ R^2 := (sq_le_sq₀ (norm_nonneg _) hRp).2 hvnorm
  have hrate : R^2 ≤ R^2 * (2+Real.log (2/R)) := by
    nlinarith [sq_nonneg R,mul_nonneg (sq_nonneg R) hlog]
  have hd1 : d ≤ 1 := by linarith
  have hd20 : d^20 ≤ 1 := pow_le_one₀ hd.le hd1
  have hd40 : d^40 ≤ 1 := pow_le_one₀ hd.le hd1
  have hzbound : |z q-z p-fderiv ℝ z p v| ≤ C₀*‖v‖^2 := by
    exact (hzero c hcrit s t θ hs0 ht0 hθπ).1
  have hmbound : |m q-m p-fderiv ℝ m p v| ≤ 56*‖v‖^2 := by
    exact greenRegularizedFirstMode_uniform_taylor hc.1 hcHalf hc.2 hcrit (by linarith) (by linarith)
  have hgbound : |g q-g p-fderiv ℝ g p v| ≤
      40*Real.exp (2*M)*d^20*R^2*(2+Real.log (2/R)) := by
    exact critical_direct_series_taylor_radius M d x xp θ R hd hdhalf.le hx hxp hr ha hR
  have hrbound : |r q-r p-fderiv ℝ r p v| ≤ Cr*d^40*‖v‖^2 := by
    exact href x xp θ hx hxp
  have hzB : |z q-z p-fderiv ℝ z p v| ≤ C₀*(R^2*(2+Real.log (2/R))) :=
    hzbound.trans (mul_le_mul_of_nonneg_left (hv2.trans hrate) hC₀.le)
  have hmB : |m q-m p-fderiv ℝ m p v| ≤ 56*(R^2*(2+Real.log (2/R))) :=
    hmbound.trans (mul_le_mul_of_nonneg_left (hv2.trans hrate) (by norm_num))
  have hBnonneg : 0 ≤ R^2*(2+Real.log (2/R)) := by positivity
  have hgB : |g q-g p-fderiv ℝ g p v| ≤ (40*Real.exp (2*M))*(R^2*(2+Real.log (2/R))) := by
    have hh := mul_le_mul_of_nonneg_left hd20 (show 0 ≤ (40*Real.exp (2*M))*(R^2*(2+Real.log (2/R))) by positivity)
    nlinarith
  have hrB : |r q-r p-fderiv ℝ r p v| ≤ Cr*(R^2*(2+Real.log (2/R))) := by
    have h1 := mul_le_mul_of_nonneg_left hd40 hCr.le
    have h2 := mul_le_mul h1 (hv2.trans hrate) (sq_nonneg _) (by positivity : 0 ≤ Cr * 1)
    nlinarith
  change |f q-f p-fderiv ℝ f p v| ≤ _
  rw [hrepr]
  have hh1 := abs_add_le (z q-z p-fderiv ℝ z p v) (m q-m p-fderiv ℝ m p v)
  have hh2 := abs_add_le ((z q-z p-fderiv ℝ z p v)+(m q-m p-fderiv ℝ m p v))
    (2*(g q-g p-fderiv ℝ g p v))
  have hh3 := abs_sub ((z q-z p-fderiv ℝ z p v)+(m q-m p-fderiv ℝ m p v)+
    2*(g q-g p-fderiv ℝ g p v)) (2*(r q-r p-fderiv ℝ r p v))
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh2 hh3
  dsimp [C]
  nlinarith

end SteklovLean.Realization.Finite.BridgeScale


