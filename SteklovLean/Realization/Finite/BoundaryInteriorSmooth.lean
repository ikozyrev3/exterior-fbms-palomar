module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly
public import SteklovLean.Realization.Finite.NativeFieldReflection
public import SteklovLean.Realization.Finite.StripJacobiPoles

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3500000
open FraserSargentProperEmbedding (HalfCylinder)

/-- The actual reflected Green series is jointly smooth wherever the two
positive heights have more than one unit of combined distance to the
physical boundary. Neither height must individually be in the far tail. -/
theorem greenReflectedSeries_joint_contDiffAt_unitGap {c t s φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < t) (hs : 0 < s)
    (hgap : 1 < t+s-2*Real.artanh c) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2))
      ((t,s),φ) := by
  let ε := min t (min s (t+s-2*Real.artanh c-1))/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεt : ε ≤ t/4 := by dsimp [ε]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεs : ε ≤ s/4 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hεg : ε ≤ (t+s-2*Real.artanh c-1)/4 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have ha : 0 ≤ t-ε := by linarith
  have hb : 0 ≤ s-ε := by linarith
  have hg : 1 ≤ (t-ε)+(s-ε)-2*Real.artanh c := by linarith
  have H := (BulkReflection.greenReflectedMixedJetSeries_joint_contDiffOn
    (a := t-ε) (b := s-ε) ha hb 0 0 0 hc hc1 hg).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds
        (show ((t,s),φ) ∈ (Ioi (t-ε) ×ˢ Ioi (s-ε)) ×ˢ (univ : Set ℝ) from
          ⟨⟨by change t-ε < t; linarith,by change s-ε < s; linarith⟩,mem_univ _⟩))
  simpa only [greenReflectedMixedJetSeries_zero] using H

/-- The original interior pole is jointly smooth near the physical boundary,
including the endpoint case in the far-strip hypothesis. -/
theorem interior_chart_unitGap {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (base : AddCircle (2*Real.pi)) (x0 : ℝ × ℝ)
    (ht : Real.artanh c < x0.1)
    (htpos : 0 < x0.1)
    (hgap : 1 < x0.1+(p.1.1 : ℝ)-2*Real.artanh c)
    (hne : x0.1 ≠ (p.1.1 : ℝ) ∨ base+(x0.2 : AddCircle (2*Real.pi)) ≠ p.1.2) :
    ContDiffAt ℝ ∞ (interiorCylinderPoleChart c p base) x0 := by
  let theta := Real.Angle.toReal ((base : Real.Angle)-(p.1.2 : Real.Angle))
  have hsep : Complex.exp ((x0.1 : ℂ)+((theta+x0.2 : ℝ) : ℂ)*Complex.I) ≠ Complex.exp (p.1.1 : ℂ) := by
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).mpr
    rcases hne with hr | ha
    · exact Or.inl hr
    · right
      intro he
      have he' : (base+(x0.2 : AddCircle (2*Real.pi)))-p.1.2 = 0 :=
        (nativeChart_relative_phase p base x0.2).trans he
      exact ha (sub_eq_zero.mp he')
  have hmap : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((x.1,(p.1.1 : ℝ)),theta+x.2)) := by fun_prop
  have hE : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => interiorNonreflectedError c x.1 p.1.1 (theta+x.2)) x0 :=
    (interiorNonreflectedError_contDiffAt hc hc1 hd ((x0.1,p.1.1),theta+x0.2) hsep).comp x0 (g := fun y : (ℝ × ℝ) × ℝ => interiorNonreflectedError c y.1.1 y.1.2 y.2)
      (f := fun x : ℝ × ℝ => ((x.1,(p.1.1 : ℝ)),theta+x.2)) hmap.contDiffAt
  have hmapF : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((x.1,theta+x.2),((p.1.1 : ℝ),(0 : ℝ)))) := by fun_prop
  have hF : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => interiorFlatLogTarget x.1 p.1.1 (theta+x.2) 0) x0 := by
    have hh := interiorFlatLogTarget_contDiffAt ((x0.1,theta+x0.2),((p.1.1 : ℝ),(0 : ℝ))) (by simpa using hsep)
    exact hh.comp x0 hmapF.contDiffAt
  have hR : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => greenReflectedSeries c p.1.1 (x.1,theta+x.2)) x0 :=
    (greenReflectedSeries_joint_contDiffAt_unitGap hc hc1 htpos (by linarith [p.2, Real.artanh_pos ⟨hc,hc1⟩]) hgap).comp x0
      (f := fun x : ℝ × ℝ => ((x.1,(p.1.1 : ℝ)),theta+x.2)) hmap.contDiffAt
  have hC : Continuous (fun x : ℝ × ℝ => Complex.exp ((x.1 : ℂ)+((theta+x.2 : ℝ) : ℂ)*Complex.I)) := by fun_prop
  have he : interiorCylinderPoleChart c p base =ᶠ[𝓝 x0]
      (fun x => interiorFlatLogTarget x.1 p.1.1 (theta+x.2) 0 +
        interiorNonreflectedError c x.1 p.1.1 (theta+x.2) - 2*greenReflectedSeries c p.1.1 (x.1,theta+x.2)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht,
      (isOpen_ne_fun hC continuous_const).mem_nhds hsep] with x hx hnx
    let q : HalfCylinder (Real.artanh c) := (⟨x.1,hx.le⟩,base+(x.2 : AddCircle (2*Real.pi)))
    have hq : q ≠ p.1 := by
      intro heq
      have hr : x.1 = (p.1.1 : ℝ) := congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) heq
      have ha : base+(x.2 : AddCircle (2*Real.pi)) = p.1.2 := congrArg Prod.snd heq
      rcases (cylinderComplexPoint_ne_iff_native_separation x.1 p.1.1 (theta+x.2)).mp hnx with h | h
      · exact h hr
      · apply h
        have hz : ((theta+x.2 : ℝ) : AddCircle (2*Real.pi)) = 0 := by
          rw [← nativeChart_relative_phase p base x.2,ha,sub_self]
        convert hz using 1 <;> rfl
    have hh := interiorCylinderPoleField_sub_target_eq_nonreflected hc hc1 p ⟨q,hq⟩ (theta+x.2)
      (nativeChart_relative_phase p base x.2)
    rw [interiorCylinderPoleChart,dite_eq_left hx.le,interiorCylinderPoleFieldExtension,dite_eq_right hq]
    change interiorCylinderPoleField c p ⟨q,hq⟩ = _
    change interiorCylinderPoleField c p ⟨q,hq⟩ - interiorFlatLogTarget x.1 p.1.1 (theta+x.2) 0 = _ at hh
    linarith
  exact (((hF).add (hE)).sub (contDiffAt_const.mul hR)).congr_of_eventuallyEq he


/-- On the open collar below all interior poles, the complete literal
finite native field has derivatives of every order at every angle. -/
theorem articleNativeFieldLift_contDiffAt_boundaryCollar {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b t φ : ℝ)
    (hp : ∀ i, Real.artanh c+1 ≤ ((p i).1.1 : ℝ))
    (ht : Real.artanh c < t) (ht1 : t < Real.artanh c+1) :
    ContDiffAt ℝ ∞ (articleNativeFieldLift p v w z b) (t,φ) := by
  let B : ℝ × ℝ → ℝ := fun q => b*upsilon c q.1
  let P : J → ℝ × ℝ → ℝ := fun j q => boundaryCylinderPolePullback c (v j) q.1
    (q.2-Real.Angle.toReal (v j : Real.Angle))
  let Q : I → ℝ × ℝ → ℝ := fun i => interiorCylinderPoleChart c (p i) 0
  have hB : ContDiffAt ℝ ∞ B (t,φ) := by
    dsimp [B]
    exact contDiffAt_const.mul ((upsilon_contDiff c).contDiffAt.comp _ (by fun_prop))
  have hP (j : J) : ContDiffAt ℝ ∞ (P j) (t,φ) := by
    have h := StripJacobi.boundary_smooth (θ := φ-Real.Angle.toReal (v j : Real.Angle))
      hc hc1 (v j) ht
    apply h.comp (t,φ) (f := fun q : ℝ × ℝ =>
      (q.1,q.2-Real.Angle.toReal (v j : Real.Angle))) (by fun_prop)
  have hQ (i : I) : ContDiffAt ℝ ∞ (Q i) (t,φ) := by
    apply interior_chart_unitGap hc hc1 hd (p i) 0 (t,φ) ht
      (by linarith [Real.artanh_pos ⟨hc,hc1⟩])
      (by linarith [hp i])
    left
    change t ≠ ((p i).1.1 : ℝ)
    linarith [hp i]
  have hsum : ContDiffAt ℝ ∞ (fun q => B q + (∑ i, w i * Q i q) +
      ∑ j, z j * P j q) (t,φ) := by
    exact (hB.add (ContDiffAt.sum (fun i _ => contDiffAt_const.mul (hQ i)))).add
      (ContDiffAt.sum (fun j _ => contDiffAt_const.mul (hP j)))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with q hqt
  have hqt' : Real.artanh c ≤ q.1 := hqt.le
  simp only [articleNativeFieldLift,dite_eq_left hqt',articleNativeFiniteField,
    B,Q,P,interiorCylinderPoleChart,dite_eq_left hqt',zero_add,
    boundaryPolePullback_absolute _ hqt']

/-- The actual vertical half-gap, including the sphere-chart denominator,
is smooth on the open native collar below all interior sources. -/
theorem finiteDoublingVerticalHalfGapPullback_contDiffAt_collar
    {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (θ τ d : ℝ) (A : FiniteDoublingData c I J) (u : ℝ × ℝ)
    (hp : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ))
    (hu : 0 < u.1) (hu1 : u.1 < 1)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c+u.1) (θ+u.2)) + sphereChartXAxis ≠ 0) :
    ContDiffAt ℝ ∞ (finiteDoublingVerticalHalfGapPullback θ τ d A) u := by
  let q : ℝ × ℝ → ℝ × ℝ := fun x => (Real.artanh c+x.1,θ+x.2)
  have hq : ContDiff ℝ ∞ q := by dsimp [q]; fun_prop
  have hfield : ContDiffAt ℝ ∞ (fun x => articleNativeFieldLift A.fullPole A.boundaryAngle
      A.fullWeight A.boundaryWeight (A.background/d) (q x)) u := by
    have hh := articleNativeFieldLift_contDiffAt_boundaryCollar hc hc1 hd
      A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight (A.background/d)
      (Real.artanh c+u.1) (θ+u.2) hp (by linarith) (by linarith)
    exact hh.comp u hq.contDiffAt
  have hpos : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
  have hframe : ContDiff ℝ ∞ (fun X : ExteriorAmbient =>
      (articleAnnulusHalfCenterFrame c θ 0).symm X) :=
    (articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.contDiff
  have hchart : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      articleActualAnnulusChart c θ 0 (q x).1 (q x).2) u := by
    have hinner : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
        (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (q x).1 (q x).2)) u :=
      hframe.contDiffAt.comp u (hpos.contDiffAt.comp u hq.contDiffAt)
    exact ((sphereChartInverse_contDiffAt_of_not_southPole _ hX).of_le (by simp)).comp u hinner
  have hden : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 (q x).1 (q x).2)) u :=
    (sphereChartDenom_contDiff.of_le (by simp)).contDiffAt.comp u hchart
  have he : finiteDoublingVerticalHalfGapPullback θ τ d A =ᶠ[𝓝 u]
      fun x => sphereChartDenom (articleActualAnnulusChart c θ 0 (q x).1 (q x).2) *
        (τ*articleNativeFieldLift A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight
          (A.background/d) (q x)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hu] with x hx
    have ht : Real.artanh c ≤ Real.artanh c+x.1 := by linarith
    rw [finiteDoublingVerticalHalfGapPullback,dite_eq_left ht]
    have htq : Real.artanh c ≤ (q x).1 := ht
    rw [articleNativeFieldLift,dite_eq_left htq]
    dsimp only [q]
    rw [← normalizedFiniteDoublingField_eq_nativeField]
    unfold finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph finiteDoublingField
    ring
  exact (hden.mul (contDiffAt_const.mul hfield)).congr_of_eventuallyEq he

end SteklovLean.Realization.Finite


