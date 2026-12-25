module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareTwoVariable
public import SteklovLean.Realization.Finite.BoundaryPoleCubicRadialDerivative
public import SteklovLean.Realization.Finite.BoundaryPoleRegularPart
public import SteklovLean.Realization.Finite.NativeBoundaryPoleClosedExpansion

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The exact boundary Robin relation holds mode by mode for the cubic
remainder, including the exceptional first frequency. -/
theorem boundaryPoleCubicRadialModeDerivative_diagonal_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (k : ℕ) :
    boundaryPoleCubicRadialModeDerivative c 0 0 k =
      c*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c) +
      1/(((k+1:ℕ):ℝ)^2) := by
  have hc0 : 0 < c := by linarith
  have hn : (0:ℝ) < (((k+1:ℕ):ℝ)) := by positivity
  have hnu := (greenModeNu_pos hc0 (show 1 ≤ k+1 by omega)).ne'
  have hw := radialW_boundary hc0 hc1
  unfold boundaryPoleCubicRadialModeDerivative boundaryPoleCubicCoefficient
  simp only [mul_zero,neg_zero,Real.exp_zero,Real.cos_zero,one_mul,add_zero]
  rw [hw]
  field_simp
  dsimp [greenModeNu,criticality]
  ring

/-- The true radial jet of the full cubic series is the Robin multiple of
its diagonal value plus the complete square-series diagonal. -/
theorem boundaryPoleCubicSeries_radial_diagonal_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) =
      c*boundaryPoleCubicSeries c 0 0 + boundaryDampedSquareSeries 0 0 := by
  have hd := boundaryPoleCubicRadialModeDerivative_summable hc hc1 (show (0:ℝ) ≤ 0 by norm_num) 0
  have hcub := (boundaryPole_twoVariable_series_summable hc hc1 (show (0:ℝ) ≤ 0 by norm_num) 0).2
  have hsq : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have he : (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) =
      ∑' k : ℕ, (c*boundaryPoleCubicCoefficient c (k+1) (Real.artanh c) + 1/(((k+1:ℕ):ℝ)^2)) := by
    apply tsum_congr
    intro k
    exact boundaryPoleCubicRadialModeDerivative_diagonal_identity hc hc1 k
  have hcub' : Summable (fun k : ℕ => boundaryPoleCubicCoefficient c (k+1) (Real.artanh c)) := by
    simpa using hcub
  rw [he,(hcub'.mul_left c).tsum_add hsq,tsum_mul_left]
  simp [boundaryPoleCubicSeries,boundaryDampedSquareSeries]

/-- The complete Green remainder equals the square and cubic mode sums
on the physical interior. -/
theorem greenPositiveRemainderSum_twoVariable_decomposition {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hh : 0 < h) (hsmall : |φ| ≤ 1)
    (v : AddCircle (2*Real.pi)) :
    greenPositiveRemainderSum c (Real.artanh c+h) (Real.artanh c) φ =
      (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ +
        boundaryPoleCubicSeries c h φ := by
  have he := boundaryPolePullback_twoVariable_series_decomposition hc hc1 hh v φ
  have hs := boundaryCylinderPolePullback_log_smooth_decomposition_closed (by linarith) hc1 v hh.le
    (show |φ| ≤ Real.pi by linarith [Real.pi_gt_three]) (Or.inl hh.ne')
  have hk := dampedLogKernel_radius_exact hh.le hsmall
  linarith

/-- The same decomposition extends to the boundary, including the pole
itself; all three terms are their actual absolutely convergent series. -/
theorem greenPositiveRemainderSum_boundary_decomposition {c φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hsmall : |φ| ≤ 1)
    (v : AddCircle (2*Real.pi)) :
    greenPositiveRemainderSum c (Real.artanh c) (Real.artanh c) φ =
      c*boundaryDampedSquareSeries 0 φ + boundaryPoleCubicSeries c 0 φ := by
  have hc0 : 0 < c := by linarith
  have hgreen : ContinuousWithinAt (fun h : ℝ => greenPositiveRemainderSum c
      (Real.artanh c+h) (Real.artanh c) φ) (Ici 0) 0 := by
    have hS := greenPositiveRemainderSum_continuousOn hc0 hc1 (s := Real.artanh c) le_rfl
    have hm : MapsTo (fun h : ℝ => (Real.artanh c+h,φ)) (Ici 0)
        {x : ℝ × ℝ | Real.artanh c ≤ x.1} := by
      intro h hh
      change 0 ≤ h at hh
      change Real.artanh c ≤ Real.artanh c+h
      linarith
    have hh := hS.comp (show ContinuousOn (fun h : ℝ => (Real.artanh c+h,φ)) (Ici 0) by fun_prop) hm
    exact hh 0 (by simp)
  have hsquare : ContinuousWithinAt (fun h : ℝ => boundaryDampedSquareSeries h φ) (Ici 0) 0 := by
    have hS : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
        {q : ℝ × ℝ | 0 ≤ q.1} := by
      intro q hq
      exact boundaryDampedSquareSeries_continuousWithinAt hq
    have hm : MapsTo (fun h : ℝ => (h,φ)) (Ici 0) {q : ℝ × ℝ | 0 ≤ q.1} := by
      intro h hh
      exact hh
    have hh := hS.comp (show ContinuousOn (fun h : ℝ => (h,φ)) (Ici 0) by fun_prop) hm
    exact hh 0 (by simp)
  have hcub := (boundaryPoleCubicSeries_hasDerivWithinAt_boundary hc hc1 φ).continuousWithinAt
  have hw : Continuous (fun h : ℝ => 2*c-radialW (Real.artanh c+h)) := by fun_prop
  have hright := (hw.continuousAt.continuousWithinAt.mul hsquare).add hcub
  have hL := hgreen.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hR := hright.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have he : (fun h : ℝ => greenPositiveRemainderSum c (Real.artanh c+h) (Real.artanh c) φ) =ᶠ[𝓝[>] (0:ℝ)]
      (fun h => (2*c-radialW (Real.artanh c+h))*boundaryDampedSquareSeries h φ + boundaryPoleCubicSeries c h φ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact greenPositiveRemainderSum_twoVariable_decomposition hc hc1 hh hsmall v
  have hEq := tendsto_nhds_unique (hL.congr' he) hR
  have hw0 := radialW_boundary hc0 hc1
  change greenPositiveRemainderSum c (Real.artanh c+0) (Real.artanh c) φ =
    (2*c-radialW (Real.artanh c+0))*boundaryDampedSquareSeries 0 φ + boundaryPoleCubicSeries c 0 φ at hEq
  simpa only [add_zero,hw0,show 2*c-c = c by ring] using hEq

/-- The diagonal regular value of the actual boundary pole is exactly the
zero mode plus the complete square and cubic Fourier contributions. -/
theorem boundaryCylinderPoleRegularPart_diagonal_series_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (v : AddCircle (2*Real.pi)) :
    boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v) =
      c/(2*criticality c) + c*boundaryDampedSquareSeries 0 0 + boundaryPoleCubicSeries c 0 0 := by
  have hh := greenPositiveRemainderSum_boundary_decomposition hc hc1
    (show |(0:ℝ)| ≤ 1 by norm_num) v
  have hw := radialW_boundary (show 0 < c by linarith) hc1
  simp [boundaryCylinderPoleRegularPart,cylinderPoleCoordinates_self,
    logarithmicPoleCorrection_zero,boundaryCylinderPoint,hw,hh]
  ring

/-- Exact cancellation of the linear radial terms in the gauged pole:
the linear coefficient before gauging is the Robin multiple of the
actual diagonal regular value. -/
theorem boundaryPole_diagonal_linear_jet_identity {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (v : AddCircle (2*Real.pi)) :
    (1-c^2)/(2*criticality c)-1/2-(1-c^2)*boundaryDampedSquareSeries 0 0 +
      (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) =
      c*boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v) := by
  rw [boundaryPoleCubicSeries_radial_diagonal_identity hc hc1,
    boundaryCylinderPoleRegularPart_diagonal_series_identity hc hc1 v]
  have he : 2*criticality c ≠ 0 := mul_ne_zero (by norm_num) hd
  field_simp
  unfold criticality
  ring

/-- Exact assembly of the entire singular pole through its true first jet.
The displayed remainder consists solely of the smooth logarithmic term,
the Taylor remainder of the radial profile, and the actual square and cubic
series remainders. -/
theorem boundaryPolePullback_first_jet_exact {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hh : 0 < h) (hsmall : |φ| ≤ 1) (v : AddCircle (2*Real.pi)) :
    let W := radialW (Real.artanh c+h)
    let L := Real.log (Real.sqrt (h^2+φ^2))
    let T := boundaryPoleNativeHalfTail 1 (h,φ)
    let S₀ := boundaryDampedSquareSeries 0 0
    let S := boundaryDampedSquareSeries h φ
    let R₀ := boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
    let D := ∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k
    boundaryCylinderPolePullback c v (Real.artanh c+h) φ =
      L + R₀ + c*h*L+c*T+c*h*R₀ +
      (smoothLogarithmicPoleCorrection (h,φ) +
       (1/(2*criticality c)-S₀)*(W-c-(1-c^2)*h) +
       (c-W)*(h*L+T) +
       (2*c-W)*(S-S₀-h*L-T) +
       (boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 0-h*D)) := by
  dsimp only
  rw [boundaryPolePullback_twoVariable_series_decomposition hc hc1 hh v φ,
    dampedLogKernel_radius_exact hh.le hsmall,
    boundaryCylinderPoleRegularPart_diagonal_series_identity hc hc1 v,
    boundaryPoleCubicSeries_radial_diagonal_identity hc hc1]
  have he : 2*criticality c ≠ 0 := mul_ne_zero (by norm_num) hd
  field_simp
  unfold criticality
  ring

/-- After the actual Neumann gauge, the first radial jet cancels exactly.
This identity retains the literal half-tail and every original Fourier mode. -/
theorem boundaryPole_gauged_halfTail_remainder_exact {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hh : 0 < h) (hsmall : |φ| ≤ 1) (v : AddCircle (2*Real.pi)) :
    let W := radialW (Real.artanh c+h)
    let L := Real.log (Real.sqrt (h^2+φ^2))
    let T := boundaryPoleNativeHalfTail 1 (h,φ)
    let S₀ := boundaryDampedSquareSeries 0 0
    let S := boundaryDampedSquareSeries h φ
    let R₀ := boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
    let D := ∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k
    let E := smoothLogarithmicPoleCorrection (h,φ) +
       (1/(2*criticality c)-S₀)*(W-c-(1-c^2)*h) +
       (c-W)*(h*L+T) + (2*c-W)*(S-S₀-h*L-T) +
       (boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 0-h*D)
    Real.exp (-c*h)*boundaryCylinderPolePullback c v (Real.artanh c+h) φ -
      L-boundaryPoleNativeHalfTail c (h,φ)-R₀ =
      Real.exp (-c*h)*E + (Real.exp (-c*h)*(1+c*h)-1)*(L+R₀) +
        (Real.exp (-c*h)-1)*c*T := by
  have htail : boundaryPoleNativeHalfTail c (h,φ) = c*boundaryPoleNativeHalfTail 1 (h,φ) := by
    dsimp [boundaryPoleNativeHalfTail,ArticleHalfCorrectionBoundary.edgeCorrection]
    ring
  dsimp only
  rw [htail,boundaryPolePullback_first_jet_exact hc hc1 hd hh hsmall v]
  ring
end SteklovLean.Realization.Finite


