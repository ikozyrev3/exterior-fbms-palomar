module

public import SteklovLean.Realization.Finite.BoundaryBackgroundAnyInverse
public import SteklovLean.Realization.Finite.BoundaryForceBallArticleLogScale
public import SteklovLean.Realization.Finite.BoundaryForceBallSeparation
public import SteklovLean.Realization.Finite.BoundaryFourRemainderBound
public import SteklovLean.Realization.Finite.BoundaryMatchedHolderIdentity
public import SteklovLean.Realization.Finite.BoundarySeparatedVerticalHolder
public import SteklovLean.Realization.Finite.InteriorBoundaryVerticalHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Uniform boundary expansion from the height equations, separation
and mass bounds. The interior index type may be empty. -/
theorem matchedBoundaryPhysicalHalfGap_holder
    {α L Γ l₀ bnd : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hL : 0 < L) (hΓ : 0 < Γ) (hl : 0 < l₀) (hb : bnd < 2*Real.pi) :
    ∃ R δ C : ℝ, 0 < R ∧ 0 < δ ∧ 0 < C ∧
      ∀ {I : Type} [Fintype I] {b : ℕ} [NeZero b] {d τ τ₀ : ℝ},
        0 < d → d < 1/2 → 0 < τ → Γ/2 ≤ d*|Real.log τ₀| →
        ∀ A : FiniteDoublingData (realizationCriticalParameter d) I (ZMod b),
        ((∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) ∧
        |A.background| ≤ L ∧ Function.Injective A.boundaryAngle ∧
        (∀ j, finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0) ∧
        (∀ j : ZMod b, (1/4:ℝ) ≤ A.boundaryWeight j ∧ A.boundaryWeight j ≤ 2 ∧
          |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
          (|A.boundaryWeight j|+|A.boundaryWeight j*finiteDoublingBoundaryForce d A j|+
            (∑ l ∈ Finset.univ.erase j, |A.boundaryWeight l|)+
            (∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-
              Real.artanh (realizationCriticalParameter d)))) ≤ 4+2*L) ∧
          ∃ angles : ZMod b → ℝ, ∀ l ∈ Finset.univ.erase j,
            (angles l : Real.Angle) = A.boundaryAngle j-A.boundaryAngle l ∧
            angles l ∈ Icc l₀ bnd)) →
        ∀ j : ZMod b,
        let c := realizationCriticalParameter d
        let θ := A.boundaryAngle j
        let a := τ*A.boundaryWeight j
        let H := nativeBoundaryHorizontal c (Real.Angle.toReal θ)
        let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
        let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
        let Q := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
            τ d A (W (ξ.re,ξ.im)) -
          a*Real.log (2*physicalRadiusFlatDisplacement (ξ.re,ξ.im)/a) -
          a*boundaryPoleNativeHalfTail 1 (ξ.re,ξ.im) -
          (a*c⁻¹*finiteDoublingBoundaryForce d A j)*ξ.im
        0 < a ∧ |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
        (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, 0 ≤ x.1 →
          H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
        ∀ r : ℝ, 0 < r → r < δ/8 →
          MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
            a*(C*(1+|Real.log τ₀|)*r^2*(1+|Real.log r|)) := by
  classical
  obtain ⟨R,s,_,hR,hs,_,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets 0
  obtain ⟨t,B,K,ht,hB,hK,hpole⟩ := criticalBranch_verticalPolePhysical_holder hα hα1
  obtain ⟨u,J₀,hu,hJ,hbg⟩ := criticalBranch_verticalBackground_any_inverse_holder hα hα1
  obtain ⟨v₀,D₀,hv₀,hD,hsep⟩ := criticalBranch_verticalSeparatedSum_physical_holder hl hb hα hα1
  obtain ⟨w₀,E,hw₀,hE,hint⟩ := criticalBranch_verticalInteriorSum_physical_holder hα hα1
  let δ := min s (min t (min u (min v₀ w₀)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hδs,hδt,hδu,hδv,hδw⟩ :
      δ ≤ s ∧ δ ≤ t ∧ δ ≤ u ∧ δ ≤ v₀ ∧ δ ≤ w₀ := by simp [δ]
  let M := 4+2*L
  have hM : 0 < M := by unfold M; positivity
  let C₀ := B+K+4*M*(J₀+D₀+E)
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  refine ⟨R,δ,C₀*(1+2/Γ),hR,hδ,by positivity,?_⟩
  intro I instI b instb d τ τ₀ hdpos hdhalf hτ hbase A hdata j c θ a H D W Q
  obtain ⟨hfar,hMbg,hinj,hheight,hbranch⟩ := hdata
  obtain ⟨hweight,_,hforce,hm,angles,hangles⟩ := hbranch j
  have hwgt : 0 < A.boundaryWeight j := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hweight
  have ha : 0 < a := mul_pos hτ hwgt
  have hτa : τ ≤ 4*a := by
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_left hweight hτ.le]
  have hw (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 δ) (hside : 0 ≤ x.1) :
      H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1 := by
    have h := hW d hdpos hdhalf.le θ x (closedBall_subset_closedBall hδs hx)
    exact ⟨h.1,h.2.2.2.2.1,h.2.2.1.mpr hside⟩
  refine ⟨ha,hforce,hw,?_⟩
  intro r hr hrd
  let S := complexHalfAnnulus r (2*r)
  have hS : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hmap (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall (0:ℝ × ℝ) δ ∩ {q : ℝ × ℝ | 0 ≤ q.1}) :
      H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ :=
    ⟨(hw x hx.1 hx.2).1,(hw x hx.1 hx.2).2.1⟩
  let J := {l : ZMod b // l ≠ j}
  let v : J → AddCircle (2*Real.pi) := fun l => A.boundaryAngle l.1
  let ψ : J → ℝ := fun l => angles l.1
  let wt : J → ℝ := fun l => A.boundaryWeight l.1
  have hphase0 (l : J) : v l+(ψ l : AddCircle (2*Real.pi)) = θ := by
    have hl : l.1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨l.2,Finset.mem_univ _⟩
    have he := (hangles l.1 hl).1
    change (angles l.1 : AddCircle (2*Real.pi)) = A.boundaryAngle j-A.boundaryAngle l.1 at he
    change A.boundaryAngle l.1+(angles l.1 : AddCircle (2*Real.pi)) = A.boundaryAngle j
    rw [he]
    abel
  have hsep0 (l : J) : ψ l ∈ Icc l₀ bnd := by
    have hl : l.1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨l.2,Finset.mem_univ _⟩
    exact (hangles l.1 hl).2
  have hsum : (∑ l : J, |wt l|) = ∑ l ∈ Finset.univ.erase j, |A.boundaryWeight l| := by
    symm
    exact Finset.sum_subtype (s := Finset.univ.erase j) (p := fun l : ZMod b => l ≠ j)
      (F := inferInstance) (by intro l; simp) _
  have hSb : (∑ l : J, |wt l|) ≤ 4+2*L := by
    rw [hsum]
    have hi : 0 ≤ ∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-Real.artanh c)) := by positivity
    linarith [abs_nonneg (A.boundaryWeight j),abs_nonneg (A.boundaryWeight j*finiteDoublingBoundaryForce d A j)]
  let mi := ∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-Real.artanh c))
  have hSi : mi ≤ M := (le_add_of_nonneg_left (by positivity)).trans hm
  have hp := hpole d hdpos hdhalf.le θ δ hδ hδt W hmap r hr hrd
  have hg := hbg d hdpos hdhalf.le θ δ hδ hδu W hmap r hr hrd
  have hv := hsep d hdpos hdhalf.le θ δ hδ hδv W hmap v ψ wt hphase0 hsep0 r hr hrd
  have hi := hint d hdpos hdhalf.le θ δ hδ hδw W hmap A.fullPole A.fullWeight hfar r hr hrd
  let P := fun ξ : ℂ => verticalPolePhysicalRemainder c θ (ξ.re,ξ.im) (W (ξ.re,ξ.im))
  let N := fun ξ : ℂ => nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) (W (ξ.re,ξ.im))
  let U := fun ξ : ℂ => N ξ * upsilon c (Real.artanh c+(W (ξ.re,ξ.im)).1)-1
  let Vb := nativeSeparatedBoundarySum (c := c) θ v wt
  let Vi := nativeInteriorBoundarySum θ A.fullPole A.fullWeight
  let Tb := ∑ k, wt k*deriv (fun y => boundaryCylinderPolePullback c (v k) (Real.artanh c) y) (ψ k)
  let Ti := ∑ i, A.fullWeight i*deriv (fun y =>
    interiorCylinderPolePullback c (A.fullPole i) (Real.artanh c) y)
    (Real.Angle.toReal (θ-(A.fullPole i).1.2))
  let V := fun ξ : ℂ => N ξ*Vb (W (ξ.re,ξ.im))-(Vb 0+(c⁻¹*Tb)*ξ.im)
  let Irem := fun ξ : ℂ => N ξ*Vi (W (ξ.re,ξ.im))-(Vi 0+(c⁻¹*Ti)*ξ.im)
  let Q' := a • P + (τ*(A.background/d)) • U + τ • V + τ • Irem
  have hbg' : |A.background| ≤ M := hMbg.trans (by unfold M; linarith)
  change MemScaledHolder S 4 α r V ∧ scaledHolderNorm S 4 α r V ≤ D₀/d*(∑ k, |wt k|)*r^2 at hv
  change MemScaledHolder S 4 α r Irem ∧ scaledHolderNorm S 4 α r Irem ≤ E*mi*r^2 at hi
  have hh := verticalFourRemainders_bound (α := α) hr ha hτ hτa hdpos hM hbg'
    hB hK hJ hD hE P U V Irem S hS hp hg
    ⟨hv.1,hv.2.trans (by unfold M; gcongr)⟩ ⟨hi.1,hi.2.trans (by gcongr)⟩
  have he : EqOn Q' Q S := by
    intro ξ hξ
    let x := (ξ.re,ξ.im)
    have hx : ‖x‖ ≤ ‖ξ‖ := by
      simpa [x,Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm ξ) (Complex.abs_im_le_norm ξ))
    have hxδ : x ∈ Metric.closedBall 0 δ := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [hξ.1.2]
    have hx0 : x ≠ 0 := by
      intro h
      have h0 : ξ = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      have hpos : 0 < ‖ξ‖ := hr.trans_le hξ.1.1
      simp [h0] at hpos
    have hc1 := (realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0:ℝ) 1 from ⟨hdpos,by linarith⟩)).2
    exact (finiteDoublingVerticalHalfGap_four_remainders (realizationCriticalParameter_ge_half hdhalf.le)
      hc1 hτ hdpos.ne' A j hwgt (hheight j) hinj hfar ψ hphase0 x (W x)
      (hw x hxδ hξ.2).2.2 hx0).symm
  refine ⟨hh.1.congr he,?_⟩
  have hn : scaledHolderNorm S 4 α r Q' = scaledHolderNorm S 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r he)
  have hconv := inverseParameter_le_logScale hΓ hdpos (abs_nonneg _) hbase
  rw [← hn,mul_assoc C₀]
  apply hh.2.trans
  change a*(C₀*(1+d⁻¹)*r^2*(1+|Real.log r|)) ≤ _
  gcongr

/-- The complete physical half-gap expansion at every boundary centre of
the matched doubling family. The same inverse works for all four fields,
every radius, and both straight edges of each closed half-annulus. -/
theorem forceBall_matchedPhysicalHalfGap_holder_with_limit
    (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ R δ C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < R ∧ 0 < δ ∧ 0 < C ∧
      Tendsto (fun d => ForceBallField.waist γ b r₀ d 0) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = ForceBallField.input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := criticalFiniteDoublingData d z.1 z.2.2.2
        let τ := ForceBallField.waist γ b r₀ d F
        let τ₀ := ForceBallField.waist γ b r₀ d 0
        ∀ j : ZMod b,
        let c := realizationCriticalParameter d
        let θ := A.boundaryAngle j
        let a := τ*A.boundaryWeight j
        let H := nativeBoundaryHorizontal c (Real.Angle.toReal θ)
        let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
        let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
        let Q := fun ξ : ℂ => finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal θ)
            τ d A (W (ξ.re,ξ.im)) -
          a*Real.log (2*physicalRadiusFlatDisplacement (ξ.re,ξ.im)/a) -
          a*boundaryPoleNativeHalfTail 1 (ξ.re,ξ.im) -
          (a*c⁻¹*finiteDoublingBoundaryForce d A j)*ξ.im
        0 < a ∧ |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
        (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, 0 ≤ x.1 →
          H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) ∧
        ∀ r : ℝ, 0 < r → r < δ/8 →
          MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤
            a*(C*(1+|Real.log τ₀|)*r^2*(1+|Real.log r|)) := by
  classical
  obtain ⟨r₀,L,ε,l₀,bnd,hr₀,hchosen,hL,_,hl,hb,hlim,hfamily⟩ := forceBall_boundary_uniform_angle_separation_with_limit γ b
  let Γ := doublingSourceGamma γ b
  have hΓ : 0 < Γ := doublingSourceGamma_pos γ b
  obtain ⟨R,δ,C,hR,hδ,hC,hbound⟩ :=
    matchedBoundaryPhysicalHalfGap_holder hα hα1 hL hΓ hl hb
  refine ⟨r₀,R,δ,C,hr₀,hchosen,hR,hδ,hC,hlim,?_⟩
  filter_upwards [hfamily,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hf hd hdhalf F hF
  have hdpos : 0 < d := hd
  obtain ⟨z,hz,hres,_,hfar,hMbg,hinj,hheight,hbranch⟩ := hf F hF
  have hzero : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d^2 := by simpa using sq_nonneg d
  obtain ⟨z₀,_,_,hscale₀,_⟩ := hf 0 hzero
  refine ⟨z,hz,hres,?_⟩
  intro A τ τ₀
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hbase : Γ/2 ≤ d*|Real.log τ₀| := by
    simpa [Γ,τ₀,ForceBallField.scale,ForceBallField.waist] using hscale₀.1
  apply hbound hdpos hdhalf hτ hbase A
  refine ⟨hfar,hMbg,hinj,hheight,?_⟩
  intro j
  obtain ⟨hlo,hhi,_,hf,hm,angles,hangles⟩ := hbranch j
  exact ⟨hlo,hhi,hf,hm,angles,fun l hl => ⟨(hangles l hl).1,(hangles l hl).2.1⟩⟩


end SteklovLean.Realization.Finite
