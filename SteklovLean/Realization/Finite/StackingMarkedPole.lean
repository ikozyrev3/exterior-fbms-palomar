module

public import SteklovLean.Realization.Finite.BoundaryChordPhysicalJets
public import SteklovLean.Realization.Finite.BoundaryHalfTailPhysicalHolder
public import SteklovLean.Realization.Finite.BoundaryInverseChartUniqueness
public import SteklovLean.Realization.Finite.BoundaryVerticalPhysicalPole
public import SteklovLean.Realization.Finite.StackingChartRotation

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The native field including its assigned value at the pole is invariant
under simultaneous rotation of the observation point and source. -/
theorem boundaryCylinderPolePullback_rotate (c : ℝ) (v : Real.Angle) (t ψ : ℝ) :
    boundaryCylinderPolePullback c v t ψ = boundaryCylinderPolePullback c 0 t ψ := by
  classical
  unfold boundaryCylinderPolePullback
  split
  · simp only [boundaryCylinderPoleFieldExtension,boundaryCylinderPoint,Prod.mk.injEq,
      Subtype.mk.injEq,add_eq_left,zero_add]
    split <;> simp [boundaryCylinderPoleField,add_sub_cancel_left]
  · rfl

theorem verticalPolePhysicalRemainder_rotate {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (v : Real.Angle) (x w : ℝ × ℝ) :
    verticalPolePhysicalRemainder c v x w = verticalPolePhysicalRemainder c 0 x w := by
  simp only [verticalPolePhysicalRemainder,nativeBoundaryVerticalDenom_rotate,
    boundaryCylinderPolePullback_rotate,boundaryCylinderPoleRegularPart_self_eq hc hc1]

/-- At a fixed noncritical annulus the marked pole estimate on the
zero meridian holds for any local physical inverse fixing the centre. -/
theorem fixedAnnulus_markedPole_germ {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (W : ℝ × ℝ → ℝ × ℝ)
    (hw : ContinuousAt W 0) (hw0 : W 0 = 0)
    (hinv : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), nativeBoundaryHorizontal c 0 (W x) = x)
    (k : ℕ) (hk : k ≤ 4) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalQuadraticLogHolder k α (fun z : ℂ =>
      verticalPolePhysicalRemainder c 0 (z.re,z.im) (W (z.re,z.im))) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨g,hg,hg0,hgeom,hpole⟩ :=
    boundaryPole_vertical_projectedRadius_closed_holder hc hc1 hd 0 0
  let f := fun y : (ℝ × ℝ) × (ℝ × ℝ) => W y.2 + (Real.artanh c,(0:ℝ))
  have he : nativeBoundaryPhysicalInverse c 0 f = W := by
    funext x
    simp [nativeBoundaryPhysicalInverse,f]
  have heq : nativeBoundaryPhysicalInverse c 0 g =ᶠ[𝓝 0] W := by
    rw [← he]
    exact nativeBoundaryPhysicalInverse_eventuallyEq hc0 hc1 0 g f hg.continuousAt
      (by rw [he]; exact hw) hg0 (by rw [he]; exact hw0)
      (hgeom.mono fun _ h => h.1) (by rw [he]; exact hinv)
  have hp := hpole k hk α hα hα1
  have hch := nativeChord_sub_projected_fixedPhysical_closed_holder hc hc1 0 (Real.artanh c)
    g hg hg0 hgeom k hα hα1
  have hhor := nativeBoundary_chord_horizontal_fixedPhysical_closed_holder hc hc1 0 g hg hg0
    hgeom k hα hα1
  have ht := nativeBoundary_halfTail_fixedPhysical_closed_holder hc hc1 0 g hg hg0 hgeom k hα hα1
  have hsum := physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add
    (physicalQuadraticLogHolder_add hp (physicalQuadraticLogHolder_neg hch)) hhor) ht
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have h : Continuous (fun z : ℂ => (z.re,z.im)) := by fun_prop
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using h.tendsto 0
  apply hsum.congr_punctured_closed_germ
  filter_upwards [hpair.eventually heq] with z hz _ _
  have hnorm : physicalRadiusFlatDisplacement (z.re,z.im) = ‖z‖ := by
    simp [physicalRadiusFlatDisplacement,Complex.norm_eq_sqrt_sq_add_sq]
  change nativeBoundaryPhysicalInverse c 0 g (z.re,z.im) = W (z.re,z.im) at hz
  simp only [Pi.add_apply,Pi.neg_apply,verticalPolePhysicalRemainder,nativeBoundaryVerticalDenom,
    Real.Angle.toReal_zero,hz,hnorm]
  ring

/-- One radius and one constant for every moving boundary mark on
this annulus. The inverse is shared with the other terms of the gap. -/
theorem fixedAnnulus_markedPole_holder {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (W : ℝ × ℝ → ℝ × ℝ)
    (hw : ContinuousAt W 0) (hw0 : W 0 = 0)
    (hinv : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), nativeBoundaryHorizontal c 0 (W x) = x)
    (k : ℕ) (hk : k ≤ 4) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ θ : Real.Angle, ∀ r : ℝ, 0 < r → r < ε →
      let Q := fun z : ℂ => verticalPolePhysicalRemainder c θ (z.re,z.im) (W (z.re,z.im))
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Q ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q ≤ C*r^2*(1+|Real.log r|) := by
  obtain ⟨ε,C,hε,hC,h⟩ := fixedAnnulus_markedPole_germ hc hc1 hd W hw hw0 hinv k hk hα hα1
  refine ⟨ε,C,hε,hC,?_⟩
  intro θ r hr hrε Q
  have he : Q = fun z : ℂ => verticalPolePhysicalRemainder c 0 (z.re,z.im) (W (z.re,z.im)) :=
    funext fun _ => verticalPolePhysicalRemainder_rotate (by linarith) hc1 θ _ _
  rw [he]
  exact h r hr hrε


end SteklovLean.Realization.Finite
