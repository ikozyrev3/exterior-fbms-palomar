module

public import SteklovLean.Realization.Finite.BoundaryKernelAngularJets
public import SteklovLean.Realization.Finite.BoundaryOddForce
public import SteklovLean.Realization.Finite.BoundaryPoleSeriesJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

/-- The ORIGINAL conditional sum depends only on the native circle angle. -/
theorem boundaryShiftKernel_eq_of_coe_eq (a theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    boundaryShiftKernel a theta = boundaryShiftKernel a psi := by
  unfold boundaryShiftKernel
  apply tsum_congr
  intro k
  rw [← angle_harmonic_cos_coe,← angle_harmonic_cos_coe,h]

theorem boundaryArticleKernel_eq_of_coe_eq (c theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    boundaryArticleKernel c theta = boundaryArticleKernel c psi := by
  unfold boundaryArticleKernel
  rw [boundaryShiftKernel_eq_of_coe_eq _ _ _ h,boundaryShiftKernel_eq_of_coe_eq _ _ _ h]

/-- Every nonzero native circle angle has a representative in the FULL
punctured chart (0,2pi), including the canonical representative's cut. -/
theorem angle_exists_positive_representative (a : Real.Angle) (ha : a ≠ 0) :
    ∃ theta : ℝ, theta ∈ Ioo (0 : ℝ) (2*Real.pi) ∧ (theta : Real.Angle) = a := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  let r := AddCircle.equivIoc (2*Real.pi) 0 a
  have hr : ((r : ℝ) : Real.Angle) = a := AddCircle.coe_equivIoc
  have hpos : 0 < (r : ℝ) := r.2.1
  have hle : (r : ℝ) ≤ 2*Real.pi := by simpa using r.2.2
  have hlt : (r : ℝ) < 2*Real.pi := by
    apply lt_of_le_of_ne hle
    intro he
    have hz : a = 0 := by rw [← hr,he,Real.Angle.coe_two_pi]
    exact ha hz
  exact ⟨r,⟨hpos,hlt⟩,hr⟩

/-- Genuine C-infinity of the original article kernel on its entire punctured
boundary circle chart, for all original parameters 0<c<1. -/
theorem boundaryArticleKernel_contDiffAt {c theta : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : theta ∈ Ioo (0 : ℝ) (2*Real.pi)) :
    ContDiffAt ℝ ∞ (boundaryArticleKernel c) theta := by
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc hc1
  exact contDiffAt_const.add
    (contDiffAt_const.mul ((boundaryShiftKernel_contDiffAt hm ht.1 ht.2).add
      (boundaryShiftKernel_contDiffAt hp ht.1 ht.2)))

/-- Every OTHER original boundary pole field is C-infinity in the actual
boundary evaluation angle. No branch-cut or sign restriction is imposed. -/
theorem boundaryCylinderPoleFieldExtension_boundary_contDiffAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v w : AddCircle (2*Real.pi)) (hne : w ≠ v) :
    ContDiffAt ℝ ∞ (fun phi : ℝ => boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi))))) 0 := by
  have ha : (w : Real.Angle)-(v : Real.Angle) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨theta,ht,hangle⟩ := angle_exists_positive_representative _ ha
  have hmap : Continuous (fun phi : ℝ => boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi)))) := by
    unfold boundaryCylinderPoint
    fun_prop
  have hn0 : boundaryCylinderPoint c (w+((0 : ℝ) : AddCircle (2*Real.pi))) ≠ boundaryCylinderPoint c v := by
    intro he
    exact hne (by simpa [boundaryCylinderPoint] using congrArg Prod.snd he)
  have he : (fun phi : ℝ => boundaryCylinderPoleFieldExtension c v
      (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi))))) =ᶠ[𝓝 (0 : ℝ)]
      (fun phi => boundaryArticleKernel c (theta+phi)) := by
    filter_upwards [(isOpen_ne_fun hmap continuous_const).mem_nhds hn0] with phi hphi
    rw [boundaryCylinderPoleFieldExtension,dite_eq_right hphi,
      boundaryCylinderPoleField_eq_shiftKernel hc hc1 v _ rfl]
    apply boundaryArticleKernel_eq_of_coe_eq
    change ((Real.Angle.toReal (((w+(phi : AddCircle (2*Real.pi))) : Real.Angle)-(v : Real.Angle)) : ℝ) : Real.Angle) = ((theta+phi : ℝ) : Real.Angle)
    rw [Real.Angle.coe_toReal,Real.Angle.coe_add,hangle]
    change (w+(phi : AddCircle (2*Real.pi)))-v = (w-v)+(phi : AddCircle (2*Real.pi))
    abel
  have hk0 : ContDiffAt ℝ ∞ (boundaryArticleKernel c) (theta+(0 : ℝ)) := by
    simpa using boundaryArticleKernel_contDiffAt hc hc1 ht
  have hshift : ContDiffAt ℝ ∞ (fun phi : ℝ => theta+phi) 0 := contDiffAt_const.add contDiffAt_id
  have hk := hk0.comp (x := (0 : ℝ)) (f := fun phi : ℝ => theta+phi) hshift
  exact hk.congr_of_eventuallyEq he

open FraserSargentProperEmbedding (HalfCylinder)

/-- ORIGINAL I at a boundary curve equals its genuine far-tail mode series,
with the interior pole FIXED and the boundary evaluation angle variable. -/
theorem interiorCylinderPoleFieldExtension_boundary_eq_jetSeries {c : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (ht : Real.artanh c+1 ≤ (p.1.1 : ℝ)) (w : AddCircle (2*Real.pi)) (phi : ℝ) :
    interiorCylinderPoleFieldExtension c p (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi)))) =
      2*boundaryPoleJetSeries 0 0 c p.1.1
        (Real.Angle.toReal ((p.1.2 : Real.Angle)-(w : Real.Angle))-phi) := by
  let theta := Real.Angle.toReal ((p.1.2 : Real.Angle)-(w : Real.Angle))
  have hcpos : 0 < c := by linarith
  have ha : w+(phi : AddCircle (2*Real.pi))+((theta-phi : ℝ) : AddCircle (2*Real.pi)) = p.1.2 := by
    rw [AddCircle.coe_sub]
    have he : (theta : AddCircle (2*Real.pi)) = p.1.2-w := Real.Angle.coe_toReal _
    rw [he]
    abel
  have hp : (⟨(⟨(p.1.1 : ℝ),p.2.le⟩,w+(phi : AddCircle (2*Real.pi))+((theta-phi : ℝ) : AddCircle (2*Real.pi))),p.2⟩ : InteriorCylinderPole c) = p := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) ha
  have hnative : interiorCylinderPoleBoundaryPullback c (w+(phi : AddCircle (2*Real.pi))) p.1.1 (theta-phi) =
      interiorCylinderPoleFieldExtension c p (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi)))) := by
    rw [interiorCylinderPoleBoundaryPullback,dite_eq_left p.2,
      interiorCylinderPoleFieldExtension,dite_eq_right (boundaryCylinderPoint_ne_interiorPole c p _)]
    exact congrArg (fun p' : InteriorCylinderPole c => interiorCylinderPoleField c p'
      ⟨boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi))),boundaryCylinderPoint_ne_interiorPole c p' _⟩) hp
  have he := interiorCylinderPoleBoundaryPullback_eq hcpos hc1 p.2 (w+(phi : AddCircle (2*Real.pi))) (theta-phi)
  rw [boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 ht] at he
  exact hnative.symm.trans he

attribute [local irreducible] boundaryPoleJetSeries

/-- A genuine existing derivative of the ORIGINAL I boundary trace, with its
original factor TWO and evaluation-angle sign, at every far interior pole. -/
theorem interiorCylinderPoleFieldExtension_boundary_hasDerivAt {c : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (ht : Real.artanh c+1 ≤ (p.1.1 : ℝ)) (w : AddCircle (2*Real.pi)) :
    HasDerivAt (fun phi : ℝ => interiorCylinderPoleFieldExtension c p
      (boundaryCylinderPoint c (w+(phi : AddCircle (2*Real.pi)))))
      (-2*boundaryPoleJetSeries 0 1 c p.1.1
        (Real.Angle.toReal ((p.1.2 : Real.Angle)-(w : Real.Angle)))) 0 := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  let theta := Real.Angle.toReal ((p.1.2 : Real.Angle)-(w : Real.Angle))
  have hj := boundaryPoleJetSeries_hasDerivAt_angular 0 0 hc hc1 ht theta
  have hj' : HasDerivAt (boundaryPoleJetSeries 0 0 c p.1.1)
      (boundaryPoleJetSeries 0 1 c p.1.1 theta) (theta-(0 : ℝ)) := by simpa only [sub_zero] using hj
  have hinner := (hasDerivAt_id (0 : ℝ)).const_sub theta
  have hcomp := hj'.hasFDerivAt.comp 0 hinner.hasFDerivAt
  have hn : HasDerivAt (fun phi : ℝ => boundaryPoleJetSeries 0 0 c p.1.1 (theta-phi))
      (-boundaryPoleJetSeries 0 1 c p.1.1 theta) 0 := by
    convert! hcomp.hasDerivAt using 1 <;> simp
  have htwo : HasDerivAt (fun phi : ℝ => 2*boundaryPoleJetSeries 0 0 c p.1.1 (theta-phi))
      (-2*boundaryPoleJetSeries 0 1 c p.1.1 theta) 0 := by
    convert! hn.const_mul (2 : ℝ) using 1 <;> ring
  exact htwo.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (interiorCylinderPoleFieldExtension_boundary_eq_jetSeries hc hc1 p ht w))

/-- The actual finite trace of ALL OTHER sources is differentiable at every
separated boundary centre. The far-tail height assumption is explicit and
is satisfied eventually by the article's critical moving coordinates. -/
theorem finiteDoublingBoundaryOtherTrace_differentiableAt {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) (j : J) :
    DifferentiableAt ℝ (finiteDoublingBoundaryOtherTrace d A j) 0 := by
  classical
  have hcpos : 0 < c := by linarith
  have hB : DifferentiableAt ℝ (fun phi : ℝ => ∑ j' ∈ Finset.univ.erase j,
      A.boundaryWeight j' * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j')
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 := by
    apply DifferentiableAt.fun_sum
    intro j' hj
    have hne : A.boundaryAngle j ≠ A.boundaryAngle j' := by
      intro he
      exact (Finset.mem_erase.mp hj).1 (hinj he).symm
    exact ((boundaryCylinderPoleFieldExtension_boundary_contDiffAt hcpos hc1 _ _ hne).differentiableAt
      (by simp)).const_mul _
  have hF : DifferentiableAt ℝ (fun phi : ℝ => ∑ i,
      A.fullWeight i * interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 := by
    apply DifferentiableAt.fun_sum
    intro i _
    have hd := (interiorCylinderPoleFieldExtension_boundary_hasDerivAt hc hc1 (A.fullPole i) (ht i)
      (A.boundaryAngle j)).differentiableAt
    exact hd.const_mul _
  have hbase : DifferentiableAt ℝ (fun _ : ℝ => A.background/d*upsilon c (Real.artanh c)) 0 := differentiableAt_const _
  exact (hbase.add hB).add hF

/-- GENUINE derivative existence for the ENTIRE source boundary regular force,
using its prescribed ODD PART and exact cancellation of the own cusp. -/
theorem finiteDoublingBoundaryRegularPart_odd_hasDerivAt {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) (j : J) :
    HasDerivAt (poleOddPart (fun phi : ℝ => finiteDoublingBoundaryRegularPart d A j
      (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))))
      (deriv (finiteDoublingBoundaryOtherTrace d A j) 0) 0 := by
  have hd := finiteDoublingBoundaryOtherTrace_differentiableAt hc hc1 d A hinj ht j
  have hh : HasDerivAt (finiteDoublingBoundaryOtherTrace d A j)
      (deriv (finiteDoublingBoundaryOtherTrace d A j) 0) 0 := by
    convert! hd.hasDerivAt using 1
  exact (poleOddPart_hasDerivAt hh).congr_of_eventuallyEq
    (finiteDoublingBoundaryRegularPart_odd_eq_others d A j)

/-- Exact actual boundary force: ordinary derivative of the smooth OTHER
sources divided by the source waist ratio. Derivative existence is PROVED. -/
theorem finiteDoublingBoundaryForce_eq_deriv_otherTrace {c : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1)
    (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) (j : J) :
    finiteDoublingBoundaryForce d A j = deriv (finiteDoublingBoundaryOtherTrace d A j) 0 / A.boundaryWeight j := by
  unfold finiteDoublingBoundaryForce
  rw [(finiteDoublingBoundaryRegularPart_odd_hasDerivAt hc hc1 d A hinj ht j).deriv]

end SteklovLean.Realization.Finite


