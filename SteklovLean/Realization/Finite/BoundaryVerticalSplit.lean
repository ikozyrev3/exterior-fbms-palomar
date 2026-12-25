module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalCoefficient
public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalJets
public import SteklovLean.Realization.Finite.BoundaryPowerPhysicalCoefficient
public import SteklovLean.Realization.Finite.BoundaryVerticalCentered

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Centering the signed vertical product uses the actual derivative of
the smooth part, since the remaining term has zero first jet. -/
theorem verticalModeWeight_split_centered_holder
    (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2))
    (F E A : ℝ × ℝ → ℝ) (he : ∀ q, F q = E q + A q)
    (hA : ContDiff ℝ 5 A) (hj : NativeQuadraticJets E) (hs : NativePuncturedSmooth E)
    (h0 : E 0 = 0) (hdE : HasFDerivWithinAt E (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      {q | 0 ≤ q.1} 0) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun x => verticalModeWeight a d φ (W x) * F (W x)
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let L := fderivWithin ℝ P T 0
      let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      HasFDerivWithinAt P L T 0 ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2*(1+|Real.log r|) := by
  obtain ⟨R,b,B,hR,hb,hB,hg⟩ := verticalModeWeight_smooth_centered_holder a ha A hA hα hα1
  obtain ⟨R',e,C,_,he',hC,hu⟩ := verticalModeWeight_mul_closed_holder a ha E hj hs 4 hα hα1
  obtain ⟨ε,hε,huni⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  let δ := min b (min e ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδb : δ ≤ b := min_le_left _ _
  have hδe : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,δ,C+B,hR,hδ,by positivity,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let W' := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R') (c⁻¹ • x)
  let V := verticalModeWeight a d φ
  let P := fun x => V (W x)*F (W x)
  let G := fun x => V (W x)*A (W x)
  let Y := fun x => V (W x)*E (W x)
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
  let S := Metric.closedBall (0:ℝ × ℝ) b ∩ {x | 0 ≤ x.1}
  let L := fderivWithin ℝ G S 0
  obtain ⟨hw,hG,hgb⟩ := hg d hd hdhalf φ
  obtain ⟨hw',hub⟩ := hu d hd hdhalf φ
  have ht : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have ht0 : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have hsub : T ⊆ S := fun _ hx => ⟨Metric.closedBall_subset_closedBall hδb hx.1,hx.2⟩
  have hw0 := hw 0 (hsub ht0).1
  have hz : W 0 = 0 := norm_le_zero_iff.mp (by simpa only [norm_zero,mul_zero] using hw0.2.1)
  have hdw : DifferentiableAt ℝ W 0 := hw0.2.2.1.differentiableAt (by norm_num)
  have hmap : MapsTo W T {q | 0 ≤ q.1} := fun x hx => (hw x (hsub hx).1).2.2.2.mpr hx.2
  have hde : HasFDerivWithinAt E (0 : (ℝ × ℝ) →L[ℝ] ℝ) {q | 0 ≤ q.1} (W 0) := by
    rw [hz]; exact hdE
  have hcomp := hde.comp 0 hdw.hasFDerivAt.hasFDerivWithinAt hmap
  obtain ⟨η,M,hη,_,hv⟩ := verticalModeWeight_uniform_through a ha 1
  have hdv : DifferentiableAt ℝ V (W 0) := by
    rw [hz]
    exact (hv 0 (mem_ball_self hη) d hd hdhalf φ).1.differentiableAt (by norm_num)
  have hy : HasFDerivWithinAt Y (0 : (ℝ × ℝ) →L[ℝ] ℝ) T 0 := by
    have hh := (hdv.comp 0 hdw).hasFDerivAt.hasFDerivWithinAt.mul hcomp
    convert hh using 1 <;> ext <;> simp [Y,Function.comp_def,hz,h0]
  have hg0 : HasFDerivWithinAt G L T 0 :=
    ((hG 0 (hsub ht0)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.mono hsub
  have hp : P = Y + G := by funext x; simp [P,Y,G,he,mul_add]
  have hdP : HasFDerivWithinAt P L T 0 := by rw [hp]; simpa using hy.add hg0
  have hL := hdP.fderivWithin (ht 0 ht0)
  refine ⟨fun x hx => ⟨(hw x (Metric.closedBall_subset_closedBall hδb hx)).1,
    (hw x (Metric.closedBall_subset_closedBall hδb hx)).2.1⟩,hdP.differentiableWithinAt.hasFDerivWithinAt,?_⟩
  intro r hr hrδ
  let U := complexHalfAnnulus r (2*r)
  let X := fun z : ℂ => V (W' (z.re,z.im))*E (W' (z.re,z.im))
  let Z := fun z : ℂ => G (z.re,z.im)-(G 0+L (z.re,z.im))
  let Q := fun z : ℂ => P (z.re,z.im)-(P 0+fderivWithin ℝ P T 0 (z.re,z.im))
  have hEq : EqOn (X+Z) Q U := by
    intro z hzU
    let x := (z.re,z.im)
    have hx : ‖x‖ ≤ ‖z‖ := by
      simpa [x,Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    have hxb : x ∈ Metric.closedBall (0:ℝ × ℝ) b := by
      rw [Metric.mem_closedBall,dist_zero_right]; linarith [hzU.1.2]
    have hxe : x ∈ Metric.closedBall (0:ℝ × ℝ) e := by
      rw [Metric.mem_closedBall,dist_zero_right]; linarith [hzU.1.2]
    have hwe : W' x = W x := huni d hd hdhalf φ x _ _ (by linarith [hzU.1.2])
      (hw' x hxe).2 (hw x hxb).2.1 (hw' x hxe).1 (hw x hxb).1
    change V (W' x)*E (W' x)+(G x-(G 0+L x)) = P x-(P 0+fderivWithin ℝ P T 0 x)
    rw [hwe,hL,hp]
    simp [Y,hz,h0]
    ring
  have h1 := hub r hr (by linarith)
  have h2 := hgb r hr (by linarith)
  have hU : UniqueDiffOn ℝ U := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  refine ⟨(h1.1.add h2.1 hU).congr hEq,?_⟩
  change scaledHolderNorm U 4 α r Q ≤ _
  have heq : scaledHolderNorm U 4 α r (X+Z) = scaledHolderNorm U 4 α r Q :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr U 4 α r hEq)
  rw [← heq]
  exact (scaledHolderNorm_add_le hU h1.1 h2.1).trans ((add_le_add h1.2 h2.2).trans
    (by nlinarith [mul_nonneg (mul_nonneg hB.le (sq_nonneg r)) (abs_nonneg (Real.log r))]))

/-- All four principal modes with their signed radial coefficients and
vertical factor, centered after multiplication and physical pullback. -/
theorem signedCubicMode_physical_centered_holder {m : ℕ} (hm : 1 ≤ m) (_hm4 : m ≤ 4)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun x => verticalModeWeight (signedCubicModeWeight m) d φ (W x) *
        boundaryDampedCosinePowerSeries (m+2) (W x).1 (W x).2
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let L := fderivWithin ℝ P T 0
      let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      HasFDerivWithinAt P L T 0 ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2*(1+|Real.log r|) := by
  by_cases h : m = 1
  · subst m
    apply verticalModeWeight_split_centered_holder _ (signedCubicModeWeight_smooth 1)
      (fun q => boundaryDampedCosinePowerSeries 3 q.1 q.2)
      boundaryCubicCenteredPrincipal
      (fun q => boundaryDampedCosinePowerSeries 3 0 0 - boundaryDampedSquareSeries 0 0*q.1)
      _ _ boundaryCubicCenteredPrincipal_open_weighted_jets
      boundaryCubicCenteredPrincipal_punctured_halfPlane_contDiffWithin _
      boundaryCubicCenteredPrincipal_center_hasFDerivWithinAt hα hα1
    · intro q; dsimp [boundaryCubicCenteredPrincipal]; ring
    · fun_prop
    · simp [boundaryCubicCenteredPrincipal]
  · have hm2 : 2 ≤ m := by omega
    let F := fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
    let L := fderivWithin ℝ F {x | 0 ≤ x.1} 0
    obtain ⟨hj,_,hs,_⟩ := boundaryPowerCentered_native_quadratic_jets hm2
    apply verticalModeWeight_split_centered_holder _ (signedCubicModeWeight_smooth m)
      F (boundaryPowerCenteredCosine m) (fun q => F 0 + L q) _
      (contDiff_const.add L.contDiff) hj hs _
      (boundaryPowerCenteredCosine_center_hasFDerivWithinAt hm2) hα hα1
    · intro q
      change F q = F q - (F 0 + L q) + (F 0 + L q)
      ring
    · simp [boundaryPowerCenteredCosine,nativeCenteredAffine]


end SteklovLean.Realization.Finite
