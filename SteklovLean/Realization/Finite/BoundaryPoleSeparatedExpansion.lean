module

public import SteklovLean.Realization.Finite.BoundaryPoleCubicRobinAllAngles
public import SteklovLean.Realization.Finite.BoundaryPoleHalfDiskAsymptotics
public import SteklovLean.Realization.Finite.BoundaryRobinLimit
public import SteklovLean.Realization.Finite.BoundarySquareRegularTaylor
public import SteklovLean.Realization.Finite.BridgeRegularTaylor
public import SteklovLean.Realization.Finite.NativeLogCentreJet

@[expose] public section

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The exact logarithm, square-series and cubic-series decomposition of the
actual boundary pole extends to every non-pole point of the boundary. -/
theorem boundaryPolePullback_twoVariable_series_decomposition_closed {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 ≤ h)
    (hne : h ≠ 0 ∨ (φ : Real.Angle) ≠ 0) (v : AddCircle (2*Real.pi)) :
    boundaryCylinderPolePullback c v (Real.artanh c+h) φ =
      radialW (Real.artanh c+h)/(2*criticality c) + dampedLogKernel h φ +
      (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ +
      boundaryPoleCubicSeries c h φ := by
  rcases hh.eq_or_lt with hz | hp
  · subst h
    have hφ : (φ : Real.Angle) ≠ 0 := by simpa using hne
    have hfield : ContinuousWithinAt (fun h : ℝ => boundaryCylinderPolePullback c v
        (Real.artanh c+h) φ) (Ici 0) 0 := by
      have hf := boundaryCylinderPolePullback_continuousWithinAt (show 0 < c by linarith) hc1 v hφ
      have hg : ContinuousOn (fun h : ℝ => Real.artanh c+h) (Ici 0) := by fun_prop
      have hm : MapsTo (fun h : ℝ => Real.artanh c+h) (Ici 0) (Ici (Real.artanh c)) := by
        intro h hh
        change 0 ≤ h at hh
        change Real.artanh c ≤ Real.artanh c+h
        linarith
      have hf' : ContinuousWithinAt (fun t => boundaryCylinderPolePullback c v t φ)
          (Ici (Real.artanh c)) ((fun h : ℝ => Real.artanh c+h) 0) := by simpa using hf
      exact hf'.comp (hg 0 (by simp)) hm
    have hsquare : ContinuousWithinAt (fun h : ℝ => boundaryDampedSquareSeries h φ) (Ici 0) 0 := by
      have hS : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
          {q : ℝ × ℝ | 0 ≤ q.1} := by
        intro q hq
        exact boundaryDampedSquareSeries_continuousWithinAt hq
      have hm : MapsTo (fun h : ℝ => (h,φ)) (Ici 0) {q : ℝ × ℝ | 0 ≤ q.1} := by
        intro h hh
        exact hh
      have h := hS.comp (show ContinuousOn (fun h : ℝ => (h,φ)) (Ici 0) by fun_prop) hm
      exact h 0 (by simp)
    have hcub := (boundaryPoleCubicSeries_hasDerivWithinAt_boundary hc hc1 φ).continuousWithinAt
    have hkernel : Continuous (fun h : ℝ => 2*c-radialW (Real.artanh c+h)) := by fun_prop
    have hk : ContinuousAt (fun h : ℝ => dampedLogKernel h φ) 0 := by
      exact (dampedLogKernel_contDiffAt_boundary_regular hφ).continuousAt.comp
        (x := (0:ℝ)) (f := fun h : ℝ => (h,φ)) (by fun_prop)
    have hw : Continuous (fun h : ℝ => radialW (Real.artanh c+h)/(2*criticality c)) := by fun_prop
    have hright := ((hw.continuousAt.continuousWithinAt.add hk.continuousWithinAt).add
      (hkernel.continuousAt.continuousWithinAt.mul hsquare)).add hcub
    have hL := hfield.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hR := hright.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have he : (fun h : ℝ => boundaryCylinderPolePullback c v (Real.artanh c+h) φ) =ᶠ[𝓝[>] (0:ℝ)]
        (fun h => radialW (Real.artanh c+h)/(2*criticality c) + dampedLogKernel h φ +
          (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ +
          boundaryPoleCubicSeries c h φ) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact boundaryPolePullback_twoVariable_series_decomposition hc hc1 hh v φ
    have hEq := tendsto_nhds_unique (hL.congr' he) hR
    simpa using hEq
  · exact boundaryPolePullback_twoVariable_series_decomposition hc hc1 hp v φ

/-- Smooth first-order model for the original boundary pole, centered at
an angle separated from its source. The square and cubic jets are the actual
Fourier-series jets. -/
def boundaryPoleSeparatedSmoothModel (c ψ : ℝ) (w : ℝ × ℝ) : ℝ :=
  radialW (Real.artanh c+w.1)/(2*criticality c) + dampedLogKernel w.1 (ψ+w.2) +
  (2*c-radialW (Real.artanh c+w.1)) *
    (boundaryDampedSquareSeries 0 ψ + w.1*dampedLogKernel 0 ψ +
      (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*w.2) +
  (boundaryPoleCubicSeries c 0 ψ +
    w.1*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k) +
    deriv (boundaryPoleCubicSeries c 0) ψ*w.2)

/-- The explicit comparison model has all derivatives near its center. -/
theorem boundaryPoleSeparatedSmoothModel_contDiffAt {c ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) :
    ContDiffAt ℝ ∞ (boundaryPoleSeparatedSmoothModel c ψ) (0,0) := by
  have hk : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => dampedLogKernel w.1 (ψ+w.2)) (0,0) := by
    have hq : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (w.1,ψ+w.2)) (0,0) := by fun_prop
    have hb : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2)
        ((fun w : ℝ × ℝ => (w.1,ψ+w.2)) (0,0)) := by
      simpa using dampedLogKernel_contDiffAt_boundary_regular hψ
    change ContDiffAt ℝ ∞ ((fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) ∘
      (fun w : ℝ × ℝ => (w.1,ψ+w.2))) (0,0)
    exact hb.comp (0,0) hq
  have hw : ContDiff ℝ ∞ (fun w : ℝ × ℝ => radialW (Real.artanh c+w.1)) :=
    radialW_contDiff.comp (contDiff_const.add contDiff_fst)
  unfold boundaryPoleSeparatedSmoothModel
  exact ((hw.contDiffAt.div_const _).add hk).add
    ((contDiffAt_const.sub hw.contDiffAt).mul (by fun_prop)) |>.add (by fun_prop)

/-- The genuine boundary pole differs from its smooth comparison model by
at most a quadratic-logarithmic term, on the closed native half-disk around
each fixed separated boundary angle. -/
theorem boundaryPolePullback_separated_model_quadratic_log {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ (v : AddCircle (2*Real.pi)) (w : ℝ × ℝ),
      0 ≤ w.1 → ‖w‖ < ε →
      |boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2) -
        boundaryPoleSeparatedSmoothModel c ψ w| ≤
        C*(1+|Real.log ‖w‖|)*‖w‖^2 := by
  obtain ⟨ε,C,hε,hC,hSquare⟩ := boundaryDampedSquareSeries_joint_taylor_local hψ hψstrip
  obtain ⟨D,hD,hCubic⟩ := boundaryPoleCubicSeries_joint_taylor_quadratic_log
  have hn : {φ : ℝ | (φ : Real.Angle) ≠ 0} ∈ 𝓝 ψ := by
    have hopen : IsOpen {a : Real.Angle | a ≠ 0} := isOpen_compl_singleton
    exact Real.Angle.continuous_coe.continuousAt (hopen.mem_nhds hψ)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε (min δ (min 1 (2*Real.pi-|ψ|))), 6*C+4*D+1,
    lt_min hε (lt_min hδ (lt_min (by norm_num) (by linarith))),by positivity,?_⟩
  intro c hc hc1 v w hw hsmall
  let r := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hw1 : w.1 ≤ r := by
    have hh := norm_fst_le w
    rw [Real.norm_eq_abs,abs_of_nonneg hw] at hh
    exact hh
  have hw2 : |w.2| ≤ r := by simpa only [Real.norm_eq_abs] using norm_snd_le w
  have hrε : r < ε := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hrδ : r < δ := lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r < 1 := lt_of_lt_of_le hsmall ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrs : r < 2*Real.pi-|ψ| := lt_of_lt_of_le hsmall ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hangle : ((ψ+w.2 : ℝ) : Real.Angle) ≠ 0 := hball (by
    have hh : |ψ+w.2-ψ| < δ := by simpa using lt_of_le_of_lt hw2 hrδ
    simpa [Metric.mem_ball,Real.dist_eq] using hh)
  have hstrip : |ψ+w.2| ≤ 2*Real.pi := by
    have hh := abs_add_le ψ w.2
    linarith
  have hs := hSquare w.1 (ψ+w.2) hw (lt_of_le_of_lt hw1 hrε)
    (by simpa using lt_of_le_of_lt hw2 hrε)
  simp only [add_sub_cancel_left] at hs
  have ht := hCubic c w.1 (ψ+w.2) ψ hc hc1 hw (hw1.trans hr1.le)
    (le_trans (by simpa using hw2) hr1.le) hstrip hψstrip.le
  simp only [add_sub_cancel_left] at ht
  have hrad := quadratic_log_coordinate_le hw hw1 hr1.le
  have hang := quadratic_log_coordinate_le (abs_nonneg w.2) hw2 hr1.le
  rw [Real.log_abs,sq_abs] at hang
  have hw1s : w.1^2 ≤ r^2 := (sq_le_sq₀ hw hr0).2 hw1
  have hw2s : w.2^2 ≤ r^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w.2) hr0).2 hw2
  have hsq : w.1^2+w.2^2 ≤ 2*r^2 := by linarith
  have hweight : 0 ≤ (1+|Real.log r|)*r^2 := by positivity
  have hdom : r^2 ≤ (1+|Real.log r|)*r^2 := by
    nlinarith [mul_nonneg (abs_nonneg (Real.log r)) (sq_nonneg r)]
  have hsb : |boundaryDampedSquareSeries w.1 (ψ+w.2)-boundaryDampedSquareSeries 0 ψ-
      w.1*dampedLogKernel 0 ψ-
      (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*w.2| ≤
      2*C*((1+|Real.log r|)*r^2) := by
    have hh := mul_le_mul_of_nonneg_left hsq hC.le
    have hh' := mul_le_mul_of_nonneg_left hdom (show 0 ≤ 2*C by positivity)
    nlinarith
  have htb : |boundaryPoleCubicSeries c w.1 (ψ+w.2)-boundaryPoleCubicSeries c 0 ψ-
      w.1*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k)-
      deriv (boundaryPoleCubicSeries c 0) ψ*w.2| ≤
      4*D*((1+|Real.log r|)*r^2) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hrad hang) hD.le
    nlinarith
  have hA : |2*c-radialW (Real.artanh c+w.1)| ≤ 3 := by
    have hwbound := abs_le.mp (radialW_abs_le_one (Real.artanh c+w.1))
    rw [abs_le]
    constructor <;> linarith
  have hpole := boundaryPolePullback_twoVariable_series_decomposition_closed hc hc1 hw (Or.inr hangle) v
  have heq : boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2) -
      boundaryPoleSeparatedSmoothModel c ψ w =
      (2*c-radialW (Real.artanh c+w.1))*
        (boundaryDampedSquareSeries w.1 (ψ+w.2)-boundaryDampedSquareSeries 0 ψ-
          w.1*dampedLogKernel 0 ψ-
          (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*w.2) +
      (boundaryPoleCubicSeries c w.1 (ψ+w.2)-boundaryPoleCubicSeries c 0 ψ-
        w.1*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k)-
        deriv (boundaryPoleCubicSeries c 0) ψ*w.2) := by
    rw [hpole]
    dsimp [boundaryPoleSeparatedSmoothModel]
    ring
  rw [heq]
  have htri := abs_add_le ((2*c-radialW (Real.artanh c+w.1))*
        (boundaryDampedSquareSeries w.1 (ψ+w.2)-boundaryDampedSquareSeries 0 ψ-
          w.1*dampedLogKernel 0 ψ-
          (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*w.2))
      (boundaryPoleCubicSeries c w.1 (ψ+w.2)-boundaryPoleCubicSeries c 0 ψ-
        w.1*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 ψ k)-
        deriv (boundaryPoleCubicSeries c 0) ψ*w.2)
  rw [abs_mul] at htri
  have hm := mul_le_mul hA hsb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  dsimp [r] at *
  nlinarith

/-- The complete separated boundary pole has a genuine first-order Taylor
expansion on the closed half-disk with quadratic-logarithmic remainder. Its
linear map is the derivative of the explicitly constructed smooth model. -/
theorem boundaryPolePullback_separated_first_order_quadratic_log {c ψ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi)
    (v : AddCircle (2*Real.pi)) :
    let F : ℝ × ℝ → ℝ := fun w =>
      boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2)
    let M := boundaryPoleSeparatedSmoothModel c ψ
    (fun w => F w-F 0-fderiv ℝ M 0 w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
      (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
  dsimp only
  let F : ℝ × ℝ → ℝ := fun w => boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2)
  let M := boundaryPoleSeparatedSmoothModel c ψ
  let W : ℝ × ℝ → ℝ := fun w => (1+|Real.log ‖w‖|)*‖w‖^2
  obtain ⟨ε,C,hε,hC,hbound⟩ := boundaryPolePullback_separated_model_quadratic_log hψ hψstrip
  have hzero : F 0 = M 0 := by
    have hb := hbound c hc hc1 v (0,0) (by norm_num) (by simpa using hε)
    have hprod : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    rw [hprod] at hb
    have hh : F 0-M 0 = 0 := by simpa [F,M] using hb
    exact sub_eq_zero.mp hh
  have hFM : (fun w => F w-M w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [(show ∀ᶠ w in 𝓝 (0:ℝ × ℝ), w ∈ Metric.ball (0:ℝ × ℝ) ε from Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hwside
    have hw' : ‖w‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using hw
    have hb := hbound c hc hc1 v w hwside hw'
    simpa [F,M,W,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (1+|Real.log ‖w‖|)*‖w‖^2 by positivity), abs_of_nonneg (show 0 ≤ 1+|Real.log ‖w‖| by positivity),mul_assoc] using hb
  have hdom : (fun w : ℝ × ℝ => ‖w-(0:ℝ × ℝ)‖^2) =O[𝓝 (0:ℝ × ℝ)] W := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with w
    have hh : ‖w‖^2 ≤ (1+|Real.log ‖w‖|)*‖w‖^2 := by
      nlinarith [mul_nonneg (abs_nonneg (Real.log ‖w‖)) (sq_nonneg ‖w‖)]
    simpa [W,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (1+|Real.log ‖w‖|)*‖w‖^2 by positivity), abs_of_nonneg (show 0 ≤ 1+|Real.log ‖w‖| by positivity)] using hh
  have hM := ((BridgeScale.chart_quadratic_taylor
    ((boundaryPoleSeparatedSmoothModel_contDiffAt (c := c) hψ).of_le (by simp))).trans hdom).mono (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds)
  have hadd := hFM.add hM
  apply hadd.congr_left
  intro w
  dsimp [F,M] at hzero ⊢
  rw [hzero]
  have hprod : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
  rw [hprod,sub_zero]
  ring

/-- The linear map in the quadratic-logarithmic expansion is the genuine
one-sided Fréchet derivative of the original pole in the native half-chart. -/
theorem boundaryPolePullback_separated_hasFDerivWithinAt {c ψ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi)
    (v : AddCircle (2*Real.pi)) :
    HasFDerivWithinAt (fun w : ℝ × ℝ =>
      boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2))
      (fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0)
      {w : ℝ × ℝ | 0 ≤ w.1} 0 := by
  let W : ℝ × ℝ → ℝ := fun w => (1+|Real.log ‖w‖|)*‖w‖^2
  have hw0 : W 0 = 0 := by simp [W]
  have hb : ∀ᶠ w : ℝ × ℝ in 𝓝 0, |W w| ≤ (1:ℝ)*(1+|Real.log ‖w-0‖|)*‖w-0‖^2 := by
    filter_upwards [] with w
    have hw : 0 ≤ W w := by dsimp [W]; positivity
    simp [W,abs_of_nonneg hw]
  have hd := hasFDerivAt_zero_of_quadratic_log_bound (show (0:ℝ) ≤ 1 by norm_num) hw0 hb
  have hl : W =o[𝓝 (0:ℝ × ℝ)] (fun w => w) := by
    simpa only [hw0,sub_zero,zero_apply] using hd.isLittleO
  have hlog := hl.mono (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds)
  have ht := (boundaryPolePullback_separated_first_order_quadratic_log hc hc1 hψ hψstrip v).trans_isLittleO hlog
  have hprod : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
  rw [hprod] at ht
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  simpa only [sub_zero] using ht

/-- The normal component of the actual separated-pole jet is exactly its
Robin boundary value. -/
theorem boundaryPoleSeparatedSmoothModel_normal_robin {c ψ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi)
    (v : AddCircle (2*Real.pi)) :
    fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0 (1,0) =
      c*boundaryCylinderPolePullback c v (Real.artanh c) ψ := by
  let F : ℝ × ℝ → ℝ := fun w => boundaryCylinderPolePullback c v (Real.artanh c+w.1) (ψ+w.2)
  let L := fderiv ℝ (boundaryPoleSeparatedSmoothModel c ψ) 0
  have hF := boundaryPolePullback_separated_hasFDerivWithinAt hc hc1 hψ hψstrip v
  change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} 0 at hF
  have hline : HasDerivWithinAt (fun t : ℝ => ((t,0):ℝ × ℝ)) (1,0) (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((t,0):ℝ × ℝ)) (Ici 0) {w : ℝ × ℝ | 0 ≤ w.1} := by
    intro t ht
    exact ht
  have hF' : HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} ((fun t : ℝ => ((t,0):ℝ × ℝ)) 0) := by
    have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} (0,0)
    rw [hp]
    exact hF
  have hcurve := hF'.comp_hasDerivWithinAt (f := fun t : ℝ => ((t,0):ℝ × ℝ)) 0 hline hm
  have hp := angle_coe_ne_zero_implies_phase_ne_one hψ
  have hR := boundaryCylinderPolePullback_hasDerivWithinAt_robin hc hc1 hd v hp
  have hshift : HasDerivWithinAt (fun t : ℝ => Real.artanh c+t) 1 (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add (Real.artanh c)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => Real.artanh c+t) (Ici 0) (Ici (Real.artanh c)) := by
    intro t ht
    change 0 ≤ t at ht
    change Real.artanh c ≤ Real.artanh c+t
    linarith
  have hR' : HasDerivWithinAt (fun t => boundaryCylinderPolePullback c v t ψ)
      (c*boundaryCylinderPolePullback c v (Real.artanh c) ψ) (Ici (Real.artanh c))
      ((fun t : ℝ => Real.artanh c+t) 0) := by simpa using hR
  have hcurveR := hR'.comp 0 hshift hmaps
  have h1 := hcurve.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))
  have h2 := hcurveR.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))
  dsimp [F,L,Function.comp_def] at h1 h2
  simp only [add_zero,mul_one] at h1 h2
  exact h1.symm.trans h2

end SteklovLean.Realization.Finite


