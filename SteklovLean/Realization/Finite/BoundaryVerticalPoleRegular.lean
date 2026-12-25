module

public import SteklovLean.Realization.Finite.BoundaryVerticalGreenModes

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem verticalModeWeight_smooth_on_inverse
    (A : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => A y.1 y.2))
    (F : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 5 F)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1},
        nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      PhysicalCenteredEstimate δ K α (fun x => verticalModeWeight A d φ (W x) * F (W x)) := by
  obtain ⟨R,b,B,_,hb,hB,hs⟩ := verticalModeWeight_smooth_centered_holder A ha F hf hα hα1
  obtain ⟨ε,hε,huniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min b (ε/2),B,by positivity,hB,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c hw
  obtain ⟨hdb,hde⟩ := le_min_iff.mp hdt
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let Y := fun x => verticalModeWeight A d φ (V x) * F (V x)
  obtain ⟨hv,hY,hbound⟩ := hs d hd hdhalf φ
  have hy : PhysicalCenteredEstimate b B α Y := by
    refine ⟨((hY 0 (by simp [hb.le])).differentiableWithinAt (by norm_num)).hasFDerivWithinAt,?_⟩
    intro r hr hrb
    have hh := hbound r hr hrb
    exact ⟨hh.1,hh.2.trans (le_mul_of_one_le_right (by positivity) (by simp))⟩
  apply hy.restrict hδ hdb
  intro x hx
  have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
  have h1 := hw x hx
  have h2 := hv x (closedBall_subset_closedBall hdb hx.1)
  have he : W x = V x := huniq d hd hdhalf φ x (W x) (V x) (by linarith)
    h1.2 h2.2.1 h1.1 h2.1
  exact congrArg (fun q => verticalModeWeight A d φ q * F q) he

/-- Regular part with its continuous value at the pole. -/
def boundaryPoleRegularPart (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  radialW (Real.artanh c+q.1)/(2*criticality c) - q.1/2 +
    boundaryGreenModesRegular c q + smoothLogarithmicPoleCorrection q

theorem boundaryPoleRegularPart_identity {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (v : Real.Angle) (q : ℝ × ℝ) (hh : 0 ≤ q.1) (hφ : |q.2| ≤ Real.pi)
    (hne : q.1 ≠ 0 ∨ (q.2 : Real.Angle) ≠ 0) :
    boundaryCylinderPolePullback c v (Real.artanh c+q.1) q.2 =
      Real.log (Real.sqrt (q.1^2+q.2^2)) +
      (2*c-radialW (Real.artanh c+q.1)) *
        (q.1*Real.log (Real.sqrt (q.1^2+q.2^2)) + boundaryPoleNativeHalfTail 1 q) +
      boundaryPoleRegularPart c q := by
  rw [boundaryCylinderPolePullback_log_smooth_decomposition_closed hc hc1 v hh hφ hne,
    boundaryPoleRegularPart,boundaryGreenModesRegular]
  simp only [Prod.mk.eta]
  ring

/-- Only the zero mode carries an inverse criticality loss. -/
theorem criticalBranch_verticalPoleRegular_on_inverse
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t B K : ℝ, 0 < t ∧ 0 < B ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1},
        nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ a : ℝ, PhysicalCenteredEstimate δ (|a| * (B/(2*d)+K)) α
        (fun x => a * (nativeBoundaryVerticalDenom c φ.toReal (W x) *
          boundaryPoleRegularPart c (W x))) := by
  obtain ⟨s,B,hs,hB,hz⟩ := verticalModeWeight_smooth_on_inverse
    (fun _ t => radialW t) (by fun_prop) (fun _ => 1) contDiff_const hα hα1
  let F : ℝ × ℝ → ℝ := fun q => boundarySquareCorrectionCutoff q - q.1/2
  have hf : ContDiff ℝ 5 F :=
    (boundarySquareCorrectionCutoff_smooth.of_le (by simp)).sub (contDiff_fst.div_const 2)
  obtain ⟨t,C,ht,hC,hr⟩ := verticalModeWeight_smooth_on_inverse
    (fun _ _ => 1) contDiff_const F hf hα hα1
  obtain ⟨u,L,hu,hL,hg⟩ := criticalBranch_verticalGreenModes_weighted_on_inverse hα hα1
  refine ⟨min (min s t) (min u (1/4)),B,C+L,by positivity,hB,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c hw a
  obtain ⟨⟨hds,hdt'⟩,hdu,hd4⟩ := (show (δ ≤ s ∧ δ ≤ t) ∧ δ ≤ u ∧ δ ≤ 1/4 by
    simpa only [le_min_iff] using hdt)
  have h0 := (hz d hd hdhalf φ δ hδ hds W hw).smul hδ (1/(2*d))
  rw [abs_of_pos (by positivity : 0 < 1/(2*d)),show 1/(2*d)*B = B/(2*d) by ring] at h0
  have h1 := hr d hd hdhalf φ δ hδ hdt' W hw
  have h2 := hg d hd hdhalf φ δ hδ hdu W hw 1
  simp only [abs_one,one_mul] at h2
  apply ((h0.add (h1.add h2 hδ) hδ).smul hδ a).restrict hδ le_rfl
  intro x hx
  have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
  have hn : |(W x).2| ≤ 1 := by
    have hn := (hw x hx).2
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hn
    linarith [le_max_right |(W x).1| |(W x).2|]
  have he : boundarySquareCorrectionCutoff (W x) = smoothLogarithmicPoleCorrection (W x) := by
    let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    have hb : b (W x).2 = 1 := b.one_of_mem_closedBall (by
      simpa [b,mem_closedBall,Real.dist_eq] using hn)
    simp [boundarySquareCorrectionCutoff,b,hb]
  have hc : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,verticalModeWeight,F,he,
    boundaryPoleRegularPart,hc]
  dsimp only [c]
  ring


end SteklovLean.Realization.Finite
