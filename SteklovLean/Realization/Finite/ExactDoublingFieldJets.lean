module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Finite.DoublingFieldRegularization
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyC1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The all-order article-disk field estimate on the selected exact
zero-force branch of the regular polygon doubling family. -/

noncomputable section
open Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

private theorem interiorCylinderPoleField_congr_source
    {c : ℝ} {p p' : InteriorCylinderPole c} (hpp : p = p')
    (q : HalfCylinder (Real.artanh c)) (hp : q ≠ p.1) (hp' : q ≠ p'.1) :
    interiorCylinderPoleField c p ⟨q,hp⟩ =
      interiorCylinderPoleField c p' ⟨q,hp'⟩ := by
  cases hpp
  rfl

private theorem interiorCylinderPoleFieldExtension_eq
    {c : ℝ} (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) (hne : q ≠ p.1) :
    interiorCylinderPoleFieldExtension c p q =
      interiorCylinderPoleField c p ⟨q,hne⟩ := by
  unfold interiorCylinderPoleFieldExtension
  split_ifs with h
  · exact (hne h).elim
  · rfl


/-- Exact value adapter from the moving chart sum to the original native
HalfCylinder fields. Each source is the original full pole in `A`; positivity
of its actual native chord gap excludes the pole before the totalized field
extension is identified with the punctured field. -/
theorem finiteInteriorCylinderPolePullbackSumLift_eq_native_extension_sum
    {I J : Type*} [Fintype I] (d : ℝ)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (x : ℝ × ℝ)
    (htarget : Real.artanh (realizationCriticalParameter d) ≤
      realizationCriticalHeight d+x.1)
    (hgap : ∀ i : I, 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates
        (realizationCriticalHeight d+x.1) ((A.fullPole i).1.1 : ℝ)
        x.2 ((A.fullPole i).1.2))) :
    finiteInteriorCylinderPolePullbackSumLift d
      (fun i => ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d)
      (fun i => (A.fullPole i).1.2) A.fullWeight x =
    ∑ i, A.fullWeight i * interiorCylinderPoleFieldExtension
      (realizationCriticalParameter d) (A.fullPole i)
      (⟨⟨realizationCriticalHeight d+x.1,htarget⟩,
        (x.2 : AddCircle (2*Real.pi))⟩ : HalfCylinder
          (Real.artanh (realizationCriticalParameter d))) := by
  classical
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  let q : HalfCylinder (Real.artanh c) :=
    ⟨⟨H+x.1,htarget⟩,(x.2 : AddCircle (2*Real.pi))⟩
  have hfullNe : ∀ i : I, q ≠ (A.fullPole i).1 := by
    intro i he
    let p := A.fullPole i
    let coords := finitePoleTargetSourceCoordinates (H+x.1) (p.1.1 : ℝ) x.2 p.1.2
    have hsourcePoint : articlePoleSourcePoint coords p.2.le = p.1 := by
      apply Prod.ext
      · rfl
      · exact Real.Angle.coe_toReal _
    have htargetPoint : articlePoleTargetPoint coords htarget = q := by
      rfl
    have hnative := articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation
      coords p.2.le htarget
    rw [hsourcePoint,htargetPoint] at hnative
    have hzero := (cylinderPoleChordSeparation_eq_zero_iff p.1 q).2 he
    rw [← hnative] at hzero
    have hpos := hgap i
    exact (ne_of_gt (by simpa [coords,p,H,c] using hpos)) hzero
  have hterm (i : I) : A.fullWeight i *
      interiorCylinderTwoAnglePullback c (A.fullPole i).1.2 (H+x.1)
        (H+(((A.fullPole i).1.1 : ℝ)-H))
        (x.2-Real.Angle.toReal (finitePoleCircleAngle (A.fullPole i).1.2)) 0 =
      A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i) q := by
    let p := A.fullPole i
    let theta := x.2-Real.Angle.toReal (finitePoleCircleAngle p.1.2)
    let beta := Real.Angle.toReal (finitePoleCircleAngle p.1.2)
    have hpheight : H+((p.1.1 : ℝ)-H) = p.1.1 := by ring
    have hs : Real.artanh c < H+((p.1.1 : ℝ)-H) := by
      rw [hpheight]
      exact p.2
    have hrelOff : x.1 ≠ (p.1.1 : ℝ)-H ∨
        (theta : Real.Angle) ≠ 0 := by
      by_contra h
      push Not at h
      apply hfullNe i
      apply Prod.ext
      · apply Subtype.ext
        have := h.1
        change (H+x.1 : ℝ) = p.1.1
        linarith
      · change (x.2 : AddCircle (2*Real.pi)) = p.1.2
        have htheta : (theta : Real.Angle) = 0 := h.2
        have hcast : ((x.2-beta : ℝ) : Real.Angle) = (theta : Real.Angle) := by
          rfl
        have hcastZero : ((x.2-beta : ℝ) : Real.Angle) = 0 := hcast.trans htheta
        have hangle : (x.2 : Real.Angle) = (beta : Real.Angle) := by
          apply sub_eq_zero.mp
          simpa only [Real.Angle.coe_sub] using hcastZero
        have hbeta : (beta : AddCircle (2*Real.pi)) = p.1.2 :=
          Real.Angle.coe_toReal _
        exact hangle.trans hbeta
    have hflat : Complex.exp ((x.1 : ℂ)+(theta : ℂ)*Complex.I) ≠
        Complex.exp ((((p.1.1 : ℝ)-H : ℝ) : ℂ)) := by
      exact (cylinderComplexPoint_ne_iff_native_separation x.1
        ((p.1.1 : ℝ)-H) theta).2 hrelOff
    have hdiag := relativeComplexPoints_translate_ne H x.1
      ((p.1.1 : ℝ)-H) theta hflat
    have hne := (twoAngleComplexPoints_ne_iff_relative (H+x.1)
        (H+((p.1.1 : ℝ)-H)) theta 0).2 (by
          simpa only [sub_zero,add_zero] using hdiag)
    have hnative := interiorCylinderTwoAnglePullback_eq_native
      p.1.2 htarget hs hne
    have hsource' : twoPointNativePole c (p.1.2+(0 : AddCircle (2*Real.pi)))
        (H+((p.1.1 : ℝ)-H)) hs = p := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact hpheight
      · change p.1.2+(0 : AddCircle (2*Real.pi)) = p.1.2
        simp
    let pNative := twoPointNativePole c
      (p.1.2+(0 : AddCircle (2*Real.pi))) (H+((p.1.1 : ℝ)-H)) hs
    have hnative' : interiorCylinderTwoAnglePullback c p.1.2 (H+x.1)
        (H+((p.1.1 : ℝ)-H)) theta 0 =
      interiorCylinderPoleField c pNative
        ⟨twoPointNativeEvaluation c p.1.2 (H+x.1) htarget theta,
          twoAngleNativeEvaluation_ne p.1.2 htarget hs hne⟩ := by
      simpa [pNative,theta] using hnative
    have hsourcePoint : pNative.1 = p.1 :=
      congrArg (fun z : InteriorCylinderPole c => z.1) hsource'
    have hqNativeNe : q ≠ pNative.1 := by
      intro he
      exact hfullNe i (he.trans hsourcePoint)
    have htargetNative :
        (⟨twoPointNativeEvaluation c p.1.2 (H+x.1) htarget theta,
            twoAngleNativeEvaluation_ne p.1.2 htarget hs hne⟩ :
          {z : HalfCylinder (Real.artanh c) // z ≠ pNative.1}) =
        ⟨q,hqNativeNe⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · change p.1.2+(theta : AddCircle (2*Real.pi)) = q.2
        have hco : (beta : AddCircle (2*Real.pi)) = p.1.2 :=
          Real.Angle.coe_toReal _
        have hshift : beta+(x.2-beta) = x.2 := by ring
        have hcircle : p.1.2+(theta : AddCircle (2*Real.pi)) =
            (x.2 : AddCircle (2*Real.pi)) := by
          calc
            _ = (beta : AddCircle (2*Real.pi))+
                ((x.2-beta : ℝ) : AddCircle (2*Real.pi)) := by
                  dsimp [theta,beta]
                  rw [hco]
            _ = (x.2 : AddCircle (2*Real.pi)) := by
              have hcast : ((beta+(x.2-beta) : ℝ) : AddCircle (2*Real.pi)) =
                  (x.2 : AddCircle (2*Real.pi)) := congrArg
                    (fun t : ℝ => (t : AddCircle (2*Real.pi))) hshift
              simpa only [AddCircle.coe_add,AddCircle.coe_sub] using hcast
        exact hcircle.trans (by rfl)
    have hfieldTarget := congrArg
      (fun z : {z : HalfCylinder (Real.artanh c) // z ≠ pNative.1} =>
        interiorCylinderPoleField c pNative z) htargetNative
    have hfieldSource := interiorCylinderPoleField_congr_source hsource'
      q hqNativeNe (hfullNe i)
    change A.fullWeight i * interiorCylinderTwoAnglePullback c p.1.2
        (H+x.1) (H+((p.1.1 : ℝ)-H)) theta 0 =
      A.fullWeight i * interiorCylinderPoleFieldExtension c p q
    calc
      _ = A.fullWeight i * interiorCylinderPoleField c pNative ⟨q,hqNativeNe⟩ := by
        calc
          _ = A.fullWeight i * interiorCylinderPoleField c pNative
              ⟨twoPointNativeEvaluation c p.1.2 (H+x.1) htarget theta,
                twoAngleNativeEvaluation_ne p.1.2 htarget hs hne⟩ := by rw [hnative']
          _ = _ := congrArg (fun v : ℝ => A.fullWeight i*v) hfieldTarget
      _ = A.fullWeight i * interiorCylinderPoleField c p ⟨q,hfullNe i⟩ :=
        congrArg (fun v : ℝ => A.fullWeight i*v) hfieldSource
      _ = _ := by
        rw [interiorCylinderPoleFieldExtension_eq p q (hfullNe i)]
  unfold finiteInteriorCylinderPolePullbackSumLift
  apply Finset.sum_congr rfl
  intro i hi
  simpa [c,H] using hterm i


end SteklovLean.Realization.Finite


