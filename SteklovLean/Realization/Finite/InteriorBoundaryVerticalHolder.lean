module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundaryVerticalStrip
public import SteklovLean.Realization.Finite.InteriorBoundarySumJets

@[expose] public section

noncomputable section
open Set Filter Metric Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- All far interior sources, in the physical chart of the selected
boundary point. The exact tangential trace derivative is subtracted.
The estimate holds for any controlled inverse, including the matched one. -/
theorem criticalBranch_verticalInteriorSum_physical_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ θ : AddCircle (2*Real.pi),
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c (Real.Angle.toReal θ) (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ {I : Type} [Fintype I] (p : I → InteriorCylinderPole c) (z : I → ℝ),
      (∀ i, Real.artanh c+1 ≤ ((p i).1.1 : ℝ)) →
      let F := nativeInteriorBoundarySum (c := c) θ p z
      let β := ∑ i, z i*deriv (fun y => interiorCylinderPolePullback c (p i) (Real.artanh c) y)
        (Real.Angle.toReal ((θ : AddCircle (2*Real.pi))-(p i).1.2))
      let mass := ∑ i, |z i| * Real.exp (-(((p i).1.1 : ℝ)-Real.artanh c))
      let Q := fun ξ : ℂ => nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) (W (ξ.re,ξ.im))*
        F (W (ξ.re,ξ.im))-(F 0+(c⁻¹*β)*ξ.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ C*mass*r^2 := by
  obtain ⟨R,s,K,_,hs,hK,hvert⟩ := criticalBranch_verticalRobin_strip_holder hα hα1
  obtain ⟨A,hA,hsum⟩ := nativeInteriorBoundarySum_far_strip_jets 5
  obtain ⟨ε,hε,hu⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min s ε,K*A,by positivity,by positivity,?_⟩
  intro d hd hd' θ δ hδ ht W c T hw I _ p z hfar F β mass Q r hr hr'
  have hc := realizationCriticalParameter_ge_half hd'
  have hc' := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hs',hε'⟩ := le_min_iff.mp ht
  let H := nativeBoundaryHorizontal c (Real.Angle.toReal θ)
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let P := fun ξ : ℂ => nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) (V (ξ.re,ξ.im))*
    F (V (ξ.re,ξ.im))-(F 0+(c⁻¹*β)*ξ.im)
  let S := complexHalfAnnulus r (2*r)
  obtain ⟨hv,hvbound⟩ := hvert d hd hd' θ
  obtain ⟨hF,hFb⟩ := hsum c hc hc'.2 θ p z hfar
  have heq : EqOn P Q S := by
    intro ξ hξ
    let x := (ξ.re,ξ.im)
    have hx : ‖x‖ ≤ ‖ξ‖ := by
      simpa [x,Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm ξ) (Complex.abs_im_le_norm ξ))
    have hxδ : ‖x‖ < δ := by linarith [hξ.1.2]
    have hmem : x ∈ Metric.closedBall 0 δ := by simpa [Metric.mem_closedBall] using hxδ.le
    have hh := hw x ⟨hmem,hξ.2⟩
    have hg := hv x (closedBall_subset_closedBall hs' hmem)
    have he := hu d hd hd' θ x (V x) (W x) (hxδ.trans_le hε') hg.2 hh.2 hg.1 hh.1
    dsimp only [x] at he
    dsimp only [P,Q]
    rw [he]
  have hdom : (fun w : ℝ × ℝ => ‖w‖^2) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
      (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with w
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ 1+|Real.log ‖w‖| by simp) (sq_nonneg ‖w‖)
    simpa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+|Real.log ‖w‖| by positivity)] using hh
  have hjet := (nativeInteriorBoundarySum_explicit_quadratic hc'.1 hc'.2 θ p z).trans hdom
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => by positivity
  have hest (e : ℝ) (he : 0 < e) :
      MemScaledHolder S 4 α r P ∧ scaledHolderNorm S 4 α r P ≤ K*(A*mass+e)*r^2 :=
    hvbound F β (A*mass+e) (by positivity) hF
      (fun q hq i hi => (hFb q hq i hi).trans (le_add_of_nonneg_right he.le))
      hjet r hr (by linarith)
  refine ⟨(hest 1 one_pos).1.congr heq,?_⟩
  have hn : scaledHolderNorm S 4 α r P = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r heq)
  rw [← hn,mul_assoc K A mass]
  have htend : Tendsto (fun e : ℝ => K*(A*mass+e)*r^2) (𝓝[>] 0) (𝓝 (K*(A*mass)*r^2)) := by
    simpa using (show Continuous (fun e : ℝ => K*(A*mass+e)*r^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact ge_of_tendsto htend (eventually_mem_nhdsWithin.mono (fun e he => (hest e he).2))


end SteklovLean.Realization.Finite
