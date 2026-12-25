module

public import SteklovLean.Realization.Finite.BoundaryPoleSeriesJets
public import SteklovLean.Realization.Finite.DirectMomentCancellation
public import SteklovLean.Realization.Finite.GreenRegularizedModeC1

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
attribute [local irreducible] interiorNonreflectedError

/-- Actual native I in an arbitrary evaluation-centred real chart, with the
ORIGINAL interior source fixed. Only outside-carrier points are assigned zero. -/
def interiorCylinderPoleChart (c : ℝ) (p : InteriorCylinderPole c)
    (base : AddCircle (2*Real.pi)) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c ≤ x.1 then
    interiorCylinderPoleFieldExtension c p (⟨x.1,ht⟩,base+(x.2 : AddCircle (2*Real.pi))) else 0

/-- Circle phase relation in an arbitrary native evaluation chart. -/
theorem nativeChart_relative_phase {c : ℝ} (p : InteriorCylinderPole c)
    (base : AddCircle (2*Real.pi)) (phi : ℝ) :
    (base+(phi : AddCircle (2*Real.pi)))-p.1.2 =
      ((Real.Angle.toReal ((base : Real.Angle)-(p.1.2 : Real.Angle))+phi : ℝ) : AddCircle (2*Real.pi)) := by
  rw [AddCircle.coe_add]
  have he : (Real.Angle.toReal ((base : Real.Angle)-(p.1.2 : Real.Angle)) : AddCircle (2*Real.pi)) = base-p.1.2 :=
    Real.Angle.coe_toReal _
  rw [he]
  abel

/-- GENUINE JOINT C1 of the ORIGINAL I field in ANY native chart away from
its pole. Equal heights at distinct angles are INCLUDED. The source is fixed. -/
theorem interiorCylinderPoleChart_contDiffAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (base : AddCircle (2*Real.pi)) (x0 : ℝ × ℝ)
    (ht : Real.artanh c < x0.1)
    (hne : x0.1 ≠ (p.1.1 : ℝ) ∨ base+(x0.2 : AddCircle (2*Real.pi)) ≠ p.1.2) :
    ContDiffAt ℝ 1 (interiorCylinderPoleChart c p base) x0 := by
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
  have hR0 := (greenReflectedSeries_contDiffOn_one hc hc1 p.2).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (x0.1,theta+x0.2) ∈ Ioi (Real.artanh c) ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ _⟩))
  have hR : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => greenReflectedSeries c p.1.1 (x.1,theta+x.2)) x0 :=
    hR0.comp x0 (g := greenReflectedSeries c p.1.1)
      (f := fun x : ℝ × ℝ => (x.1,theta+x.2))
      (show ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (x.1,theta+x.2)) x0 by fun_prop)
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
  exact (((hF.of_le (by simp)).add (hE.of_le (by simp))).sub (contDiffAt_const.mul hR)).congr_of_eventuallyEq he

/-- The own ORIGINAL regular part in the source-centred native chart. -/
def interiorCylinderPoleRegularChart (c : ℝ) (p : InteriorCylinderPole c) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c ≤ x.1 then
    interiorCylinderPoleRegularPart c p (⟨x.1,ht⟩,p.1.2+(x.2 : AddCircle (2*Real.pi))) else 0

/-- Genuine joint C1 of the ACTUAL native own regular part at its source,
obtained through a joint germ strictly inside the original chart/carrier. -/
theorem interiorCylinderPoleRegularChart_contDiffAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (p : InteriorCylinderPole c) :
    ContDiffAt ℝ 1 (interiorCylinderPoleRegularChart c p) ((p.1.1 : ℝ),0) := by
  have he : interiorCylinderPoleRegularChart c p =ᶠ[𝓝 ((p.1.1 : ℝ),(0 : ℝ))]
      interiorPoleRegularPartLift c p.1.1 := by
    have hh : Continuous (fun x : ℝ × ℝ => x.1) := continuous_fst
    have ha : Continuous (fun x : ℝ × ℝ => x.2) := continuous_snd
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds p.2,
      ha.continuousAt (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with x hx hphi
    rw [interiorCylinderPoleRegularChart,dite_eq_left hx.le]
    exact interiorCylinderPoleRegularPart_native_angle_lift c p ⟨x.1,hx.le⟩ ⟨hphi.1,hphi.2.le⟩
  exact (interiorPoleRegularPartLift_contDiffAt_one hc hc1 hd p.2).congr_of_eventuallyEq he

attribute [local irreducible] boundaryPoleJetSeries

/-- Actual radial differentiability of ORIGINAL P on the source far tail,
proved using its convergent series derivative and native local identity. -/
theorem boundaryCylinderPolePullback_differentiableAt_radial {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c+1 < t)
    (v : AddCircle (2*Real.pi)) (phi : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => boundaryCylinderPolePullback c v u phi) t := by
  have he : (fun u : ℝ => boundaryCylinderPolePullback c v u phi) =ᶠ[𝓝 t]
      (fun u => radialW u/(2*criticality c)+boundaryPoleJetSeries 0 0 c u phi) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hh := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 hu.le v phi
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  have hj := boundaryPoleJetSeries_hasDerivAt_radial 0 0 hc hc1 ht phi
  have hW := (radialW_derivative t).div_const (2*criticality c)
  exact (hW.add hj).differentiableAt.congr_of_eventuallyEq he

/-- Actual angular differentiability of ORIGINAL P at EVERY real phase on
its far tail, with no chosen angle cut or fixed angular order limitation. -/
theorem boundaryCylinderPolePullback_differentiableAt_angular {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c+1 ≤ t)
    (v : AddCircle (2*Real.pi)) (phi : ℝ) :
    DifferentiableAt ℝ (boundaryCylinderPolePullback c v t) phi := by
  have he : boundaryCylinderPolePullback c v t =
      (fun theta => radialW t/(2*criticality c)+boundaryPoleJetSeries 0 0 c t theta) := by
    funext theta
    have hh := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 ht v theta
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  rw [he]
  exact ((hasDerivAt_const phi (radialW t/(2*criticality c))).add
    (boundaryPoleJetSeries_hasDerivAt_angular 0 0 hc hc1 ht phi)).differentiableAt

end SteklovLean.Realization.Finite


