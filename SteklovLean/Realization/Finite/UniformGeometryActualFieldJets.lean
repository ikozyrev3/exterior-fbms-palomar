module

public import SteklovLean.Realization.Finite.InteriorHeightJointJets
public import SteklovLean.Realization.Finite.UniformGeometryActualBoundaryFieldC1
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyC1
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyPhysicalDisks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! All-order bounds for the literal normalized finite-doubling field on an
actual moving cylinder chart, assembled from its background, boundary poles,
and interior poles. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

private theorem interiorCylinderPoleField_congr_source
    {c : ℝ} {p p' : InteriorCylinderPole c} (hpp : p = p')
    (q : HalfCylinder (Real.artanh c)) (hp : q ≠ p.1) (hp' : q ≠ p'.1) :
    interiorCylinderPoleField c p ⟨q, hp⟩ =
      interiorCylinderPoleField c p' ⟨q, hp'⟩ := by
  cases hpp
  rfl

private theorem interiorCylinderPoleFieldExtension_eq
    {c : ℝ} (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) (hne : q ≠ p.1) :
    interiorCylinderPoleFieldExtension c p q =
      interiorCylinderPoleField c p ⟨q, hne⟩ := by
  unfold interiorCylinderPoleFieldExtension
  split_ifs with h
  · exact (hne h).elim
  · rfl

theorem boundaryCylinderPoleFieldExtension_eq
    {c : ℝ} (ϑ : AddCircle (2 * Real.pi))
    (q : HalfCylinder (Real.artanh c))
    (hne : q ≠ boundaryCylinderPoint c ϑ) :
    boundaryCylinderPoleFieldExtension c ϑ q =
      boundaryCylinderPoleField c ϑ ⟨q, hne⟩ := by
  unfold boundaryCylinderPoleFieldExtension
  split_ifs with h
  · exact (hne h).elim
  · rfl

/-- The exact normalized field of a finite-doubling datum, evaluated on the
actual target point at height `H(d)+x.1`. The `max` only totalizes the chart
for arbitrary real parameters; on the eventual chart domain it equals the
article height exactly. -/
def finiteDoublingNormalizedFieldChartLift
    {I J : Type*} [Fintype I] [Fintype J] (d : ℝ)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (x : ℝ × ℝ) : ℝ :=
  normalizedFiniteDoublingField d A (finiteInteriorPoleFamilyPhysicalTargetPoint d x)

theorem finiteDoublingNormalizedFieldChartLift_eq_components
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (x : ℝ × ℝ)
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x.1)
    (hgap : ∀ i, 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates
        (realizationCriticalHeight d + x.1)
        ((A.fullPole i).1.1 : ℝ) x.2 ((A.fullPole i).1.2))) :
    finiteDoublingNormalizedFieldChartLift d A x =
      A.background / d * upsilon (realizationCriticalParameter d)
          (realizationCriticalHeight d + x.1) +
        finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x +
        finiteInteriorCylinderPolePullbackSumLift d
          (fun i => (A.fullPole i).1.1 - realizationCriticalHeight d)
          (fun i => (A.fullPole i).1.2) A.fullWeight x := by
  classical
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  let q := finiteInteriorPoleFamilyPhysicalTargetPoint d x
  have htargetFloor : Real.artanh c ≤ H + x.1 := by
    dsimp [c, H]
    linarith [hfar]
  have htargetHeight : (q.1.1 : ℝ) = H + x.1 := by
    dsimp only [q, finiteInteriorPoleFamilyPhysicalTargetPoint]
    have htargetFloor' :
        Real.artanh (Real.sqrt ((1 - d) / 2)) ≤ realizationCriticalHeight d + x.1 := by
      simpa [c, H, realizationCriticalParameter] using htargetFloor
    rw [max_eq_left htargetFloor']
  have htargetEq : q =
      (⟨⟨H + x.1, htargetFloor⟩, (x.2 : AddCircle (2 * Real.pi))⟩ : HalfCylinder (Real.artanh c)) := by
    apply Prod.ext
    · apply Subtype.ext
      exact htargetHeight
    · rfl
  have hfullNe : ∀ i, q ≠ (A.fullPole i).1 := by
    intro i heq
    let coords := finitePoleTargetSourceCoordinates (H + x.1)
      ((A.fullPole i).1.1 : ℝ) x.2 ((A.fullPole i).1.2)
    have hcoords := hgap i
    have hcoordsEq := articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation
      coords (A.fullPole i).2.le htargetFloor
    have hsource : articlePoleSourcePoint coords (A.fullPole i).2.le =
        (A.fullPole i).1 := by
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · dsimp [coords, finitePoleTargetSourceCoordinates]
        exact Real.Angle.coe_toReal _
    have htarget : articlePoleTargetPoint coords htargetFloor = q := by
      apply Prod.ext
      · apply Subtype.ext
        rw [htargetHeight]
        rfl
      · rfl
    rw [hsource, htarget] at hcoordsEq
    have hzero := (cylinderPoleChordSeparation_eq_zero_iff (A.fullPole i).1 q).2 heq
    rw [← hcoordsEq] at hzero
    linarith
  have hboundaryNe : ∀ j,
      q ≠ boundaryCylinderPoint c (A.boundaryAngle j) := by
    intro j heq
    have hrad := congrArg (fun z : HalfCylinder (Real.artanh c) => (z.1 : ℝ)) heq
    have hboundaryHeight :
        ((boundaryCylinderPoint c (A.boundaryAngle j)).1.1 : ℝ) = Real.artanh c := rfl
    rw [htargetHeight, hboundaryHeight] at hrad
    linarith [hfar]
  have hnative := normalizedFiniteDoublingField_eq_native d A q hfullNe hboundaryNe
  change normalizedFiniteDoublingField d A q = _
  have hboundaryEq :
      finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x =
        ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c
          (A.boundaryAngle j)
          (⟨⟨H + x.1, htargetFloor⟩, (x.2 : AddCircle (2 * Real.pi))⟩ : HalfCylinder (Real.artanh c)) := by
    have hineq : Real.artanh c ≤ H + x.1 := le_of_lt (by linarith [hfar])
    unfold finiteDoublingBoundaryPoleSumLift
    rw [dite_eq_left hineq]
  have hinteriorEq :
      finiteInteriorCylinderPolePullbackSumLift d
          (fun i => (A.fullPole i).1.1 - H)
          (fun i => (A.fullPole i).1.2) A.fullWeight x =
        ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c
          (A.fullPole i) q := by
    simp only [finiteInteriorCylinderPolePullbackSumLift]
    apply Finset.sum_congr rfl
    intro i hi
    let p := A.fullPole i
    have hpheight : H + ((p.1.1 : ℝ) - H) = p.1.1 := by ring
    have hs : Real.artanh c < H + (p.1.1 - H) := by
      rw [hpheight]
      exact p.2
    let theta := x.2 - Real.Angle.toReal (finitePoleCircleAngle p.1.2)
    let beta := Real.Angle.toReal (finitePoleCircleAngle p.1.2)
    have hrelOff : x.1 ≠ p.1.1 - H ∨
        ((theta : ℝ) : Real.Angle) ≠ 0 := by
      by_contra h
      push Not at h
      have hangleZero : angleChord ((x.2 - beta : ℝ) : Real.Angle) = 0 := by
        have hcast : ((x.2 - beta : ℝ) : Real.Angle) = (theta : Real.Angle) := rfl
        rw [hcast, h.2, angleChord_zero]
      have hzero : articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (H + x.1)
            (H + (p.1.1 - H)) x.2 p.1.2) = 0 := by
        rw [articlePoleNativeChordSeparation, finitePoleTargetSourceCoordinates]
        have hradial : H + x.1 - (H + (p.1.1 - H)) = x.1 - (p.1.1 - H) := by ring
        rw [hradial, h.1]
        rw [show Real.Angle.toReal (finitePoleCircleAngle p.1.2) = beta by rfl,
          hangleZero]
        simp
      have hpos := hgap i
      rw [show (H + (p.1.1 - H) : ℝ) = p.1.1 by ring] at hzero
      have hpos' : 0 < articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (H + x.1) p.1.1 x.2 p.1.2) := by
        simpa [H, p] using hpos
      linarith
    have hflat : Complex.exp ((x.1 : ℂ) +
        (theta : ℂ) * Complex.I) ≠
        Complex.exp ((p.1.1 - H : ℝ) : ℂ) := by
      apply (cylinderComplexPoint_ne_iff_native_separation x.1
        (p.1.1 - H) theta).2
      exact hrelOff
    have hdiag := relativeComplexPoints_translate_ne H x.1
      (p.1.1 - H) theta hflat
    have hne := (twoAngleComplexPoints_ne_iff_relative (H + x.1)
      (H + (p.1.1 - H))
      theta 0).2 (by
        simpa only [sub_zero, add_zero] using hdiag)
    have ht : Real.artanh c ≤ H + x.1 := htargetFloor
    have hnative := interiorCylinderTwoAnglePullback_eq_native
      p.1.2 ht hs hne
    have hsource : twoPointNativePole c p.1.2
        (H + (p.1.1 - H)) hs = p := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact hpheight
      · rfl
    have htarget : twoPointNativeEvaluation c p.1.2 (H + x.1) ht
        theta = q := by
      apply Prod.ext
      · apply Subtype.ext
        rw [htargetHeight]
        rfl
      · have hcircle : p.1.2 + (theta : AddCircle (2 * Real.pi)) =
            (x.2 : AddCircle (2 * Real.pi)) := by
          have hco : (beta : AddCircle (2 * Real.pi)) = p.1.2 :=
            Real.Angle.coe_toReal _
          have hshift : beta + (x.2 - beta) = x.2 := by ring
          calc
            p.1.2 + (theta : AddCircle (2 * Real.pi)) =
                (beta : AddCircle (2 * Real.pi)) + ((x.2 - beta : ℝ) : AddCircle (2 * Real.pi)) := by
                  dsimp [theta, beta]
                  rw [hco]
            _ = (x.2 : AddCircle (2 * Real.pi)) := by
              have hcast : ((beta + (x.2 - beta) : ℝ) : AddCircle (2 * Real.pi)) =
                  (x.2 : AddCircle (2 * Real.pi)) := congrArg
                    (fun r : ℝ => (r : AddCircle (2 * Real.pi))) hshift
              simpa only [AddCircle.coe_add, AddCircle.coe_sub] using hcast
        change p.1.2 + (theta : AddCircle (2 * Real.pi)) = q.2
        simpa [q, finiteInteriorPoleFamilyPhysicalTargetPoint] using hcircle
    have hsource' : twoPointNativePole c
        (p.1.2 + (0 : AddCircle (2 * Real.pi)))
        (H + (p.1.1 - H)) hs = p := by
      simpa using hsource
    let pNative := twoPointNativePole c
      (p.1.2 + (0 : AddCircle (2 * Real.pi))) (H + (p.1.1 - H)) hs
    have hnative' : interiorCylinderTwoAnglePullback c p.1.2
        (H + x.1) (H + (p.1.1 - H)) theta 0 =
      interiorCylinderPoleField c pNative
        ⟨twoPointNativeEvaluation c p.1.2 (H + x.1) ht theta,
          twoAngleNativeEvaluation_ne p.1.2 ht hs hne⟩ := by
      simpa [pNative] using hnative
    have hsourcePoint : pNative.1 = p.1 := by
      change (twoPointNativePole c (p.1.2 + (0 : AddCircle (2 * Real.pi)))
        (H + (p.1.1 - H)) hs).1 = p.1
      exact congrArg (fun z : InteriorCylinderPole c => z.1) hsource'
    have hqNativeNe : q ≠ pNative.1 := by
      intro he
      exact hfullNe i (he.trans hsourcePoint)
    have hqNative :
        (⟨twoPointNativeEvaluation c p.1.2 (H + x.1) ht theta,
            twoAngleNativeEvaluation_ne p.1.2 ht hs hne⟩ :
          {z : HalfCylinder (Real.artanh c) // z ≠ pNative.1}) =
        ⟨q, hqNativeNe⟩ := by
      apply Subtype.ext
      exact htarget
    have hfieldTarget := congrArg
      (fun z : {z : HalfCylinder (Real.artanh c) // z ≠ pNative.1} =>
        interiorCylinderPoleField c pNative z) hqNative
    have hfieldSource := interiorCylinderPoleField_congr_source hsource'
      q hqNativeNe (hfullNe i)
    change A.fullWeight i * interiorCylinderTwoAnglePullback c p.1.2
        (H + x.1) (H + (p.1.1 - H)) theta 0 =
      A.fullWeight i * interiorCylinderPoleFieldExtension c p q
    calc
      _ = A.fullWeight i * interiorCylinderPoleField c pNative ⟨q, hqNativeNe⟩ := by
        calc
          _ = A.fullWeight i *
              interiorCylinderPoleField c pNative
                ⟨twoPointNativeEvaluation c p.1.2 (H + x.1) ht theta,
                  twoAngleNativeEvaluation_ne p.1.2 ht hs hne⟩ := by rw [hnative']
          _ = _ := congrArg (fun y : ℝ => A.fullWeight i * y) hfieldTarget
      _ = A.fullWeight i * interiorCylinderPoleField c p ⟨q, hfullNe i⟩ :=
          congrArg (fun y : ℝ => A.fullWeight i * y) hfieldSource
      _ = _ := by
        rw [interiorCylinderPoleFieldExtension_eq p q (hfullNe i)]
  have hboundaryNative :
      ∑ j, A.boundaryWeight j * boundaryCylinderPoleField c (A.boundaryAngle j)
          ⟨q, hboundaryNe j⟩ =
        finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x := by
    have hboundaryEqQ :
        finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x =
          ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c
            (A.boundaryAngle j) q := by
      rw [htargetEq]
      exact hboundaryEq
    calc
      _ = ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c
            (A.boundaryAngle j) q := by
          apply Finset.sum_congr rfl
          intro j hj
          have hne' : q ≠ boundaryCylinderPoint
              (realizationCriticalParameter d) (A.boundaryAngle j) := by
            simpa [c] using hboundaryNe j
          have hext := @boundaryCylinderPoleFieldExtension_eq
            (realizationCriticalParameter d) (A.boundaryAngle j) q hne'
          change A.boundaryWeight j * boundaryCylinderPoleField
              (realizationCriticalParameter d) (A.boundaryAngle j)
                ⟨q, hboundaryNe j⟩ =
            A.boundaryWeight j * boundaryCylinderPoleFieldExtension
              (realizationCriticalParameter d) (A.boundaryAngle j) q
          rw [hext]
      _ = _ := hboundaryEqQ.symm
  have hinteriorNative :
      ∑ i, A.fullWeight i * interiorCylinderPoleField c (A.fullPole i)
          ⟨q, hfullNe i⟩ =
        finiteInteriorCylinderPolePullbackSumLift d
          (fun i => (A.fullPole i).1.1 - H)
          (fun i => (A.fullPole i).1.2) A.fullWeight x := by
    calc
      _ = ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension c
            (A.fullPole i) q := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [interiorCylinderPoleFieldExtension_eq (A.fullPole i) q
            (hfullNe i)]
      _ = _ := hinteriorEq.symm
  rw [hboundaryNative, hinteriorNative, htargetHeight] at hnative
  exact hnative

theorem boundaryCylinderPolePullback_contDiffAt_critical_far
    {d t : ℝ} (hd : 0 < d) (hdhalf : d < 1 / 2)
    (v : AddCircle (2 * Real.pi)) {phi : ℝ}
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 < t) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => boundaryCylinderPolePullback
      (realizationCriticalParameter d) v z.1 z.2) (t, phi) := by
  let c := realizationCriticalParameter d
  have hc : (1 / 2 : ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).2
  have hcrit : criticality c = d :=
    realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  let model : ℝ × ℝ → ℝ := fun z => boundaryPoleJetSeries 0 0 c z.1 z.2 +
    radialW z.1 / (2 * d)
  have hmodel : ContDiffOn ℝ ∞ model
      (Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ)) := by
    dsimp [model]
    exact (boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).add
      ((radialW_contDiff.comp contDiff_fst).div_const (2 * d)).contDiffOn
  have ht : (t, phi) ∈ Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ) :=
    ⟨by simpa [c] using hfar, mem_univ _⟩
  have hnear : (Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ)) ∈ 𝓝 (t, phi) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ht
  have hlocal : (fun z : ℝ × ℝ => boundaryCylinderPolePullback c v z.1 z.2) =ᶠ[𝓝 (t, phi)]
      model := by
    filter_upwards [hnear] with z hz
    have hvalue := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1
      (le_of_lt hz.1) v z.2
    rw [hcrit] at hvalue
    dsimp [model]
    linarith
  exact (hmodel.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ht)).congr_of_eventuallyEq
    hlocal

theorem finiteBoundaryPoleSumLift_contDiffAt_far
    {J : Type*} [Fintype J] (d : ℝ) (v : J → AddCircle (2 * Real.pi))
    (w : J → ℝ) (x : ℝ × ℝ) (hd : 0 < d) (hdhalf : d < 1 / 2)
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x.1) :
    ContDiffAt ℝ ∞ (finiteDoublingBoundaryPoleSumLift d v w) x := by
  classical
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let beta : J → ℝ := fun j => Real.Angle.toReal (v j : Real.Angle)
  have hrep (j : J) : (beta j : AddCircle (2 * Real.pi)) = v j :=
    Real.Angle.coe_toReal (v j : Real.Angle)
  let model := finiteBoundaryTwoAnglePolePullbackSum d v beta w
  have hlocal : finiteDoublingBoundaryPoleSumLift d v w =ᶠ[𝓝 x] model := by
    have hnear : {y : ℝ × ℝ | Real.artanh c + 1 < T + y.1} ∈ 𝓝 x :=
      (isOpen_Ioi.preimage (continuous_const.add continuous_fst)).mem_nhds
        (by simpa [c, T] using hfar)
    filter_upwards [hnear] with y hy
    have hnative := finiteBoundaryTwoAnglePolePullbackSum_eq_native_extensions
      (d := d) (x := y.1) (theta := y.2) v beta w hrep (by simpa [c, T] using hy)
    have hyphysical : Real.artanh c < T + y.1 := by linarith [hy]
    rw [finiteDoublingBoundaryPoleSumLift, dite_eq_left (le_of_lt hyphysical)]
    simpa [c, T, model] using hnative.symm
  have htermSmooth (j : J) : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ => w j * boundaryCylinderPolePullback c (v j)
        (T + y.1) (y.2 - beta j)) x := by
    have hfield := boundaryCylinderPolePullback_contDiffAt_critical_far
      hd hdhalf (v j) (phi := x.2 - beta j) (by simpa [c, T] using hfar)
    have hshift : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ => (T + y.1, y.2 - beta j)) x := by fun_prop
    have hfield' : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + y.1) (y.2 - beta j)) x := by
      convert hfield.comp x hshift using 1
      ext y
      rfl
    exact contDiffAt_const.mul hfield'
  have hmodel : ContDiffAt ℝ ∞ model x := by
    dsimp [model, finiteBoundaryTwoAnglePolePullbackSum]
    exact ContDiffAt.sum (fun j _ => htermSmooth j)
  exact hmodel.congr_of_eventuallyEq hlocal

theorem finiteInteriorPoleSumLift_contDiffAt_separated
    {I : Type*} [Fintype I] (d : ℝ) (sourceOffset : I → ℝ)
    (sourceAngle : I → AddCircle (2 * Real.pi)) (weight : I → ℝ)
    (x : ℝ × ℝ) (hd : 0 < d) (hdhalf : d < 1 / 2)
    (htarget : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x.1)
    (hsource : ∀ i, Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + sourceOffset i)
    (hgap : ∀ i, 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates
        (realizationCriticalHeight d + x.1)
        (realizationCriticalHeight d + sourceOffset i) x.2 (sourceAngle i))) :
    ContDiffAt ℝ ∞
      (finiteInteriorCylinderPolePullbackSumLift d sourceOffset sourceAngle weight) x := by
  classical
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  have hc : 0 < c := by
    have := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
    exact this.1
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).2
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact ne_of_gt hd
  have hterm (i : I) : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ => weight i * interiorCylinderTwoAnglePullback c
        (sourceAngle i) (H + y.1) (H + sourceOffset i)
        (y.2 - Real.Angle.toReal (finitePoleCircleAngle (sourceAngle i))) 0) x := by
    let beta := Real.Angle.toReal (finitePoleCircleAngle (sourceAngle i))
    let theta := x.2 - beta
    have hrelOff : x.1 ≠ sourceOffset i ∨
        ((theta : ℝ) : Real.Angle) ≠ 0 := by
      by_contra h
      push Not at h
      have hangleZero : angleChord ((theta : ℝ) : Real.Angle) = 0 := by
        rw [h.2, angleChord_zero]
      have hsepZero : articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (H + x.1)
            (H + sourceOffset i) x.2 (sourceAngle i)) = 0 := by
        rw [articlePoleNativeChordSeparation, finitePoleTargetSourceCoordinates]
        have hr : H + x.1 - (H + sourceOffset i) = x.1 - sourceOffset i := by ring
        rw [hr, h.1]
        rw [show Real.Angle.toReal (finitePoleCircleAngle (sourceAngle i)) = beta by rfl,
          hangleZero]
        simp
      linarith [hgap i]
    have hflat : Complex.exp ((x.1 : ℂ) + (theta : ℂ) * Complex.I) ≠
        Complex.exp ((sourceOffset i : ℝ) : ℂ) :=
      (cylinderComplexPoint_ne_iff_native_separation x.1 (sourceOffset i) theta).2 hrelOff
    have hdiag := (twoAngleComplexPoints_ne_iff_relative
      x.1 (sourceOffset i) theta 0).2 (by
        simpa only [sub_zero, add_zero] using hflat)
    let z : (ℝ × ℝ) × (ℝ × ℝ) :=
      Prod.mk (x.1, sourceOffset i) (theta, (0 : ℝ))
    have hdiag' : Complex.exp ((z.1.1 : ℂ) + (z.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((z.1.2 : ℂ) + (z.2.2 : ℂ) * Complex.I) := by
      simpa [z] using hdiag
    have hjoint := interiorCylinderTwoAnglePullback_joint_contDiffAt
      hc hc1 hcrit (sourceAngle i) z
      (by simpa [H] using htarget) (by simpa [H] using hsource i) hdiag'
    have hmap : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ => Prod.mk (y.1, sourceOffset i)
          (y.2 - beta, (0 : ℝ))) x := by
      fun_prop
    have hpull := hjoint.comp x hmap
    have hpull' : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ => interiorCylinderTwoAnglePullback c (sourceAngle i)
          (H + y.1) (H + sourceOffset i)
          (y.2 - Real.Angle.toReal (finitePoleCircleAngle (sourceAngle i))) 0) x := by
      simpa [Function.comp_def, beta, H] using hpull
    exact contDiffAt_const.mul hpull'
  exact ContDiffAt.sum (fun i _ => hterm i)


end SteklovLean.Realization.Finite


