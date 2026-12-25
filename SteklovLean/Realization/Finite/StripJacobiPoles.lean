module

public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BulkReflection
public import SteklovLean.Realization.Finite.InteriorInteractionJointJets
public import SteklovLean.Realization.Finite.StripJacobiPeriodic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StripJacobi
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
attribute [local irreducible] interiorNonreflectedError

theorem interior_chart_far {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (base : AddCircle (2*Real.pi)) (x0 : ℝ × ℝ)
    (ht : Real.artanh c < x0.1)
    (ht' : Real.artanh c+1 < x0.1) (hs : Real.artanh c+1 < (p.1.1 : ℝ))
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
    (greenReflectedSeries_joint_contDiffAt hc hc1 ((x0.1,p.1.1),theta+x0.2) ht' hs).comp x0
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

local notation "P" => (2 * Real.pi)
variable {c t θ : ℝ}

theorem boundary_smooth (hc : 0 < c) (hc1 : c < 1) (v : AddCircle P)
    (ht : Real.artanh c < t) :
    ContDiffAt ℝ ∞ (fun z : Plane => boundaryCylinderPolePullback c v z.1 z.2) (t,θ) := by
  have hu : IsUnit (BoundaryCollar.denominator (Real.exp (-(t-Real.artanh c)),θ)) := by
    apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
    intro r
    rw [BoundaryCollar.denom_apply]
    exact (boundaryRadialLogDenominator_pos (mul_nonneg (Real.exp_pos _).le r.2.1)
      ((mul_le_of_le_one_right (Real.exp_pos _).le r.2.2).trans_lt
        (Real.exp_lt_one_iff.mpr (by linarith))) _).ne'
  apply (BoundaryCollar.field_smooth hc hc1 hu).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with y hy
  exact (BoundaryCollar.field_eq hc hc1 hy v y.2).symm

theorem boundary_pointwise (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (v : AddCircle P) (ht : Real.artanh c < t) (θ : ℝ) :
    cylinderJacobi (boundaryCylinderPolePullback c v) t θ = 0 := by
  refine boundary_strong (a := θ-Real.pi) hc hc1 hd v (isOpen_Ioi.prod isOpen_Ioo)
    (Subset.refl _) ?_ ⟨ht,by constructor <;> linarith [Real.pi_pos]⟩
  exact fun x hx => (boundary_smooth hc hc1 v hx.1).contDiffWithinAt

theorem interior_smooth :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let c := realizationCriticalParameter d;
      ∀ p : InteriorCylinderPole c, realizationCriticalHeight d-1 ≤ (p.1.1 : ℝ) →
      ∀ t θ : ℝ, Real.artanh c < t → (t ≠ (p.1.1 : ℝ) ∨ (θ : AddCircle P) ≠ 0) →
      ContDiffAt ℝ ∞ (fun z : Plane => interiorCylinderPolePullback c p z.1 z.2) (t,θ) := by
  obtain ⟨B,_,hb⟩ := BulkInterior.critical_bound 0
  filter_upwards [hb,realizationCriticalHeight_native_pole_eventually (M := 5) (by norm_num),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with d hb hT hd hd1
  intro c p hp t θ ht hn
  change 0 < d at hd
  change d < 1/2 at hd1
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  obtain ⟨q,hq,_⟩ := hT (-5) (by norm_num) 0
  have hfar : Real.artanh c < realizationCriticalHeight d + -5 := hq ▸ q.2
  by_cases h : realizationCriticalHeight d-3 < t
  · have hcrit : criticality c ≠ 0 := by
      rw [show criticality c = d from realizationCriticalParameter_criticality (by linarith)]
      exact hd.ne'
    exact interior_chart_far hc.1 hc.2 hcrit p p.1.2 (t,θ) ht (by dsimp; linarith)
      (by linarith) (hn.imp_right fun ha he => ha (add_eq_left.mp he))
  · apply (hb _ hp t θ ht.le (le_of_not_gt h)).2.1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht,
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (show t < (p.1.1 : ℝ) by linarith)] with y hy hy'
    rw [BulkInterior.extension_eq hc.1 hc.2 p.1.2 hy.le hy',
      interiorCylinderTwoPointPullback,dite_eq_left p.2,interiorCylinderPolePullback,
      dite_eq_left hy.le,dite_eq_left hy.le]
    have hnq : twoPointNativeEvaluation c p.1.2 y.1 hy.le y.2 ≠ p.1 := by
      intro he
      exact hy'.ne (congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he)
    unfold interiorCylinderPoleFieldExtension
    split
    · exact False.elim (hnq (by assumption))
    · split
      · rfl
      · exact False.elim (by apply ‹¬ _›; exact hnq)

theorem interior_pointwise :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let c := realizationCriticalParameter d;
      ∀ p : InteriorCylinderPole c, realizationCriticalHeight d-1 ≤ (p.1.1 : ℝ) →
      ∀ t θ : ℝ, Real.artanh c < t → (t ≠ (p.1.1 : ℝ) ∨ (θ : AddCircle P) ≠ 0) →
      cylinderJacobi (interiorCylinderPolePullback c p) t θ = 0 := by
  filter_upwards [interior_smooth,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hu hd hd1
  intro c p hp t θ ht hn
  change 0 < d at hd
  change d < 1/2 at hd1
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [show criticality c = d from realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  have ho : IsOpen {x : Plane | x.1 ≠ (p.1.1 : ℝ) ∨ (x.2 : AddCircle P) ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_ne_fun (show Continuous (fun x : Plane => (x.2 : AddCircle P)) by fun_prop)
        continuous_const)
  refine interior_strong (a := θ-Real.pi) hc.1 hc.2 hcrit p
    ((isOpen_Ioi.prod isOpen_Ioo).inter ho) inter_subset_left ?_ ?_
    ⟨⟨ht,by constructor <;> linarith [Real.pi_pos]⟩,hn⟩
  · intro m hm
    exact (hm.2.resolve_left (not_not.mpr rfl)) (by simp [AddCircle.coe_zsmul,AddCircle.coe_period])
  · exact fun x hx => (hu p hp x.1 x.2 hx.1.1 hx.2).contDiffWithinAt


