module

public import SteklovLean.Realization.Finite.BoundarySquareSmoothPhysicalHolder
public import SteklovLean.Realization.Finite.BoundaryVerticalCubicAssembly

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Remove the two explicit singular terms of the positive Green modes,
retaining the full radial coefficient at the evaluation point. -/
def boundaryGreenModesRegular (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  greenPositiveRemainderSum c (Real.artanh c+q.1) (Real.artanh c) q.2 -
    (2*c-radialW (Real.artanh c+q.1)) *
      (q.1*Real.log (Real.sqrt (q.1^2+q.2^2)) + boundaryPoleNativeHalfTail 1 q)

/-- The same neighbourhood works for all critical parameters, including
the edge and the centre of the chart. -/
theorem boundaryGreenModesRegular_germ :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 → ∀ c : ℝ, 1/2 ≤ c → c < 1 →
      boundaryGreenModesRegular c q =
        (2*c-radialW (Real.artanh c+q.1)) *
          (boundaryDampedSquareSeries 0 0 + boundarySquareSingularCancellation q) +
        boundaryPoleCubicSeries c q.1 q.2 := by
  have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 0, |q.2| < 1 :=
    (continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simp)))
  filter_upwards [boundarySquareSingularCancellation_actual_germ,hn] with q hq hn hside c hc hc1
  have hg : greenPositiveRemainderSum c (Real.artanh c+q.1) (Real.artanh c) q.2 =
      (2*c-radialW (Real.artanh c+q.1))*boundaryDampedSquareSeries q.1 q.2 +
        boundaryPoleCubicSeries c q.1 q.2 := by
    rcases hside.eq_or_lt with he|hp
    · rw [← he,add_zero,radialW_boundary (by linarith : 0 < c) hc1,
        show 2*c-c = c by ring]
      exact greenPositiveRemainderSum_boundary_decomposition hc hc1 hn.le 0
    exact greenPositiveRemainderSum_twoVariable_decomposition hc hc1 hp hn.le 0
  rw [boundaryGreenModesRegular,hg,hq hside]
  ring

/-- Uniform physical estimate for the actual positive remainder sum
after the explicit square singularity has been removed. -/
theorem criticalBranch_verticalGreenModes_weighted_on_inverse
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1},
        nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ a : ℝ, PhysicalCenteredEstimate δ (|a| * K) α
        (fun x => a * (nativeBoundaryVerticalDenom c φ.toReal (W x) *
          boundaryGreenModesRegular c (W x))) := by
  let A := fun c u : ℝ => 2*c-radialW u
  let F := fun q => boundaryDampedSquareSeries 0 0 + boundarySquareSingularCancellation q
  have hf : ContDiff ℝ 5 F := contDiff_const.add
    (boundarySquareSingularCancellation_smooth_zero_jet.1.of_le (by simp))
  obtain ⟨R,b,B,_,hb,hB,hs⟩ := verticalModeWeight_smooth_centered_holder A
    (by unfold A; fun_prop) F hf hα hα1
  obtain ⟨u,C,hu,hC,hcubic⟩ := criticalBranch_verticalCubic_weighted_on_inverse hα hα1
  obtain ⟨ε,hε,huniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  obtain ⟨η,hη,hg⟩ := Metric.eventually_nhds_iff.mp boundaryGreenModesRegular_germ
  refine ⟨min (min b u) (min (ε/2) (η/8)),B+C,by positivity,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c hw a
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  obtain ⟨⟨hdb,hdu⟩,hde,hdη⟩ := (show (δ ≤ b ∧ δ ≤ u) ∧ δ ≤ ε/2 ∧ δ ≤ η/8 by
    simpa only [le_min_iff] using hdt)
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
  have hy' : PhysicalCenteredEstimate δ B α Y := hy.restrict hδ hdb (fun _ _ => rfl)
  have hz := hcubic d hd hdhalf φ δ hδ hdu W hw 1
  simp only [abs_one,one_mul] at hz
  apply ((hy'.add hz hδ).smul hδ a).restrict hδ le_rfl
  intro x hx
  have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
  have h1 := hw x hx
  have h2 := hv x (closedBall_subset_closedBall hdb hx.1)
  have he : W x = V x := huniq d hd hdhalf φ x (W x) (V x) (by linarith)
    h1.2 h2.2.1 h1.1 h2.1
  have hn : dist (W x) 0 < η := by rw [dist_zero_right]; linarith [h1.2]
  have hside : 0 ≤ (W x).1 := by rw [he]; exact h2.2.2.2.mpr hx.2
  change a * (nativeBoundaryVerticalDenom c φ.toReal (W x) * boundaryGreenModesRegular c (W x)) =
    a * (nativeBoundaryVerticalDenom c φ.toReal (V x) * A c (Real.artanh c+(V x).1) * F (V x) +
      nativeBoundaryVerticalDenom c φ.toReal (W x) * boundaryPoleCubicSeries c (W x).1 (W x).2)
  rw [hg hn hside c hc hc1,he]
  dsimp only [A,F]
  ring


end SteklovLean.Realization.Finite
