module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundarySeparatedSumJets
public import SteklovLean.Realization.Finite.BoundaryVerticalStrip

@[expose] public section

noncomputable section
open Set Filter Metric Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- All separated boundary sources, in the physical chart of the selected
boundary point. The exact tangential trace derivative is subtracted.
The estimate holds for any controlled inverse, including the matched one. -/
theorem criticalBranch_verticalSeparatedSum_physical_holder
    {a b : ℝ} (ha : 0 < a) (hb : b < 2*Real.pi)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ θ : AddCircle (2*Real.pi),
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c (Real.Angle.toReal θ) (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ {I : Type} [Fintype I] (v : I → AddCircle (2*Real.pi)) (ψ z : I → ℝ),
      (∀ i, v i+(ψ i : AddCircle (2*Real.pi)) = θ) → (∀ i, ψ i ∈ Icc a b) →
      let F := nativeSeparatedBoundarySum (c := c) θ v z
      let β := ∑ i, z i*deriv (fun y => boundaryCylinderPolePullback c (v i) (Real.artanh c) y) (ψ i)
      let mass := ∑ i, |z i|
      let Q := fun ξ : ℂ => nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) (W (ξ.re,ξ.im))*
        F (W (ξ.re,ξ.im))-(F 0+(c⁻¹*β)*ξ.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ C/d*mass*r^2 := by
  obtain ⟨ρ,A,hρ,hA,hsum⟩ := nativeSeparatedBoundarySum_uniform_disk_jets ha hb
  obtain ⟨R,s,K,_,hs,hK,hvert⟩ := criticalBranch_verticalRobin_disk_holder hα hα1 hρ
  obtain ⟨ε,hε,hu⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min s ε,K*A,by positivity,by positivity,?_⟩
  intro d hd hd' θ δ hδ ht W c T hw I _ v ψ z hphase hsep F β mass Q r hr hr'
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
  obtain ⟨hF,hFb⟩ := hsum d hd hd' θ v ψ z hphase hsep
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
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  have hjet := nativeSeparatedBoundarySum_explicit_quadratic_log hc hc'.2
    (hcrit.trans_ne hd.ne') θ v ψ z hphase
    (fun i => separatedAngle_nonzero ha hb (hsep i)) (fun i => by
      rw [abs_of_pos (ha.trans_le (hsep i).1)]
      exact (hsep i).2.trans_lt hb)
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => by positivity
  have hest (e : ℝ) (he : 0 < e) :
      MemScaledHolder S 4 α r P ∧ scaledHolderNorm S 4 α r P ≤ K*(A/d*mass+e)*r^2 :=
    hvbound F β (A/d*mass+e) (by positivity) hF
      (fun q hq i hi => (hFb q hq i hi).trans (le_add_of_nonneg_right he.le))
      hjet r hr (by linarith)
  refine ⟨(hest 1 one_pos).1.congr heq,?_⟩
  have hn : scaledHolderNorm S 4 α r P = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r heq)
  rw [← hn,show K*A/d*mass = K*(A/d*mass) by ring]
  have htend : Tendsto (fun e : ℝ => K*(A/d*mass+e)*r^2) (𝓝[>] 0) (𝓝 (K*(A/d*mass)*r^2)) := by
    simpa using (show Continuous (fun e : ℝ => K*(A/d*mass+e)*r^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact ge_of_tendsto htend (eventually_mem_nhdsWithin.mono (fun e he => (hest e he).2))


end SteklovLean.Realization.Finite
