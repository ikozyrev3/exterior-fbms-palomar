module

public import SteklovLean.Realization.Finite.BoundaryCubicExplicitPhysicalJet
public import SteklovLean.Realization.Finite.BoundaryVerticalPoleRegular

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- At the marked point the regular extension has the actual diagonal
value, and its one-sided differential is purely Robin. -/
theorem boundaryPoleRegularPart_robin_jet {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (v : Real.Angle) :
    let R := boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
    boundaryPoleRegularPart c 0 = R ∧
    HasFDerivWithinAt (boundaryPoleRegularPart c)
      ((c*R) • ContinuousLinearMap.fst ℝ ℝ ℝ) {q : ℝ × ℝ | 0 ≤ q.1} 0 := by
  have hc0 : 0 < c := by linarith
  let S := {q : ℝ × ℝ | 0 ≤ q.1}
  have hz : (0:ℝ × ℝ) ∈ S := by simp [S]
  let F := fun q : ℝ × ℝ => radialW (Real.artanh c+q.1)
  have hF : HasFDerivAt F ((1-c^2) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have hr := (radialW_derivative (Real.artanh c+(0:ℝ × ℝ).1)).comp_hasFDerivAt (0:ℝ × ℝ)
      ((hasFDerivAt_const (𝕜 := ℝ) (Real.artanh c) 0).add (hasFDerivAt_fst (𝕜 := ℝ) (p := 0)))
    simpa [F,Function.comp_def,radialW_boundary hc0 hc1] using hr
  obtain ⟨hs,hs0,hsd⟩ := boundarySquareSingularCancellation_smooth_zero_jet
  have hsq := (hs.differentiable (by simp) 0).hasFDerivAt
  rw [hsd] at hsq
  have hl : HasFDerivAt smoothLogarithmicPoleCorrection (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 :=
    smoothLogarithmicPoleCorrection_hasFDerivAt_zero
  have hlog0 : smoothLogarithmicPoleCorrection 0 = 0 := smoothLogarithmicPoleCorrection_zero
  have hw := (hF.const_sub (2*c)).mul (hsq.const_add (boundaryDampedSquareSeries 0 0))
  have hbase := (hF.mul_const (2*criticality c)⁻¹).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).mul_const 2⁻¹)
  have hgreen := hw.hasFDerivWithinAt.add (boundaryPoleCubicSeries_center_hasFDerivWithinAt hc hc1)
  have he : boundaryGreenModesRegular c =ᶠ[𝓝[S] 0] (fun q =>
      (2*c-F q)*(boundaryDampedSquareSeries 0 0+boundarySquareSingularCancellation q) +
        boundaryPoleCubicSeries c q.1 q.2) := by
    filter_upwards [self_mem_nhdsWithin,boundaryGreenModesRegular_germ.filter_mono
      nhdsWithin_le_nhds] with q hq h
    exact h hq c hc hc1
  have hg := hgreen.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hz)
  have ht := (hbase.hasFDerivWithinAt.add hg).add hl.hasFDerivWithinAt
  constructor
  · rw [boundaryPoleRegularPart,he.eq_of_nhdsWithin hz,
      boundaryCylinderPoleRegularPart_diagonal_series_identity hc hc1 v]
    simp [F,hs0,hlog0,radialW_boundary hc0 hc1]
    ring
  · rw [← boundaryPole_diagonal_linear_jet_identity hc hc1 hd v]
    unfold boundaryPoleRegularPart
    simp only [div_eq_mul_inv]
    convert ht using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [hs0,smul_eq_mul]
    ring

/-- The spherical vertical factor cancels the entire regular first jet. -/
theorem boundaryPoleRegularPart_vertical_zero_jet {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (v : Real.Angle) (θ : ℝ) :
    let P := fun q => nativeBoundaryVerticalDenom c θ q * boundaryPoleRegularPart c q
    P 0 = boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v) ∧
    HasFDerivWithinAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) {q : ℝ × ℝ | 0 ≤ q.1} 0 := by
  obtain ⟨hv,hr⟩ := boundaryPoleRegularPart_robin_jet hc hc1 hd v
  obtain ⟨_,h1,hdv⟩ := nativeBoundaryVerticalDenom_jet (by linarith : 0 < c) hc1 θ
  have hh := hdv.hasFDerivWithinAt.mul hr
  refine ⟨by simp [h1,hv],?_⟩
  convert hh using 1
  apply ContinuousLinearMap.ext
  intro q
  simp [h1,hv,smul_eq_mul]
  ring

/-- Pullback of a zero first derivative only needs a linear bound at
the centre, even when the map is given on a closed half-disk. -/
theorem halfDisk_zero_jet_pullback {P : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℝ × ℝ}
    {T : Set (ℝ × ℝ)} (ht : (0:ℝ × ℝ) ∈ T)
    (hp : HasFDerivWithinAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) {q : ℝ × ℝ | 0 ≤ q.1} 0)
    (hw : ∀ x ∈ T, 0 ≤ (W x).1 ∧ ‖W x‖ ≤ 4*‖x‖) :
    W 0 = 0 ∧ HasFDerivWithinAt (P ∘ W) (0 : (ℝ × ℝ) →L[ℝ] ℝ) T 0 := by
  have hz : W 0 = 0 := norm_le_zero_iff.mp (by simpa using (hw 0 ht).2)
  have hb : W =O[𝓝[T] 0] (fun x => x) := by
    apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hw x hx).2
  have hlim : Tendsto W (𝓝[T] 0) (𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hb.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hw x hx).1
  have hl : (fun q => P q-P 0) =o[𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] 0] (fun q => q) := by
    simpa only [sub_zero,zero_apply] using hp.isLittleO
  refine ⟨hz,hasFDerivWithinAt_iff_isLittleO.mpr ?_⟩
  simpa only [Function.comp_def,hz,sub_zero,zero_apply] using
    (hl.comp_tendsto hlim).trans_isBigO hb

/-- In physical coordinates the regular part requires subtraction of
exactly the diagonal constant, with no affine correction. -/
theorem criticalBranch_verticalPoleRegular_diagonal_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t B K : ℝ, 0 < t ∧ 0 < B ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ a : ℝ,
      let P := fun x => a * (nativeBoundaryVerticalDenom c φ.toReal (W x) *
          boundaryPoleRegularPart c (W x))
      let R := boundaryCylinderPoleRegularPart c φ (boundaryCylinderPoint c φ)
      let Q := fun z : ℂ => P (z.re,z.im) - a * R
      P 0 = a * R ∧ HasFDerivWithinAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) T 0 ∧
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
          |a| * (B/(2*d)+K)*r^2*(1+|Real.log r|) := by
  obtain ⟨t,B,K,ht,hB,hK,hh⟩ := criticalBranch_verticalPoleRegular_on_inverse hα hα1
  obtain ⟨ε,hε,hside⟩ := criticalBranch_nativeBoundary_uniform_sides
  refine ⟨min t (ε/8),B,K,by positivity,hB,hK,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c T hw a P R Q
  obtain ⟨hle,hsmall⟩ := le_min_iff.mp hdt
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  obtain ⟨hv,hp⟩ := boundaryPoleRegularPart_vertical_zero_jet hc hc1
    (by rw [hcrit]; exact hd.ne') φ φ.toReal
  have h0 : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have hm : ∀ x ∈ T, 0 ≤ (W x).1 ∧ ‖W x‖ ≤ 4*‖x‖ := by
    intro x hx
    obtain ⟨he,hn⟩ := hw x hx
    have hx' : ‖x‖ ≤ δ := by simpa [mem_closedBall,dist_zero_right] using hx.1
    have hb : W x ∈ Metric.ball 0 ε := by rw [mem_ball,dist_zero_right]; linarith
    refine ⟨(hside d hd hdhalf φ (W x) hb).1.mp ?_,hn⟩
    change 0 ≤ (nativeBoundaryHorizontal c φ.toReal (W x)).1
    rw [he]
    exact hx.2
  obtain ⟨hw0,hder⟩ := halfDisk_zero_jet_pullback h0 hp hm
  have hP : P 0 = a * R := by
    dsimp only [P]
    rw [hw0]
    exact congrArg (a * ·) hv
  have hP' : HasFDerivWithinAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) T 0 := by
    have h := hder.const_mul a
    rw [smul_zero] at h
    exact h
  have hL := hP'.fderivWithin (nativeClosedHalfDisk_uniqueDiffOn hδ 0 h0)
  have hest : PhysicalCenteredEstimate δ (|a| * (B/(2*d)+K)) α P :=
    hh d hd hdhalf φ δ hδ hle W hw a
  refine ⟨hP,hP',?_⟩
  simpa only [Q,T,hP,hL,zero_apply,add_zero] using hest.2


end SteklovLean.Realization.Finite
