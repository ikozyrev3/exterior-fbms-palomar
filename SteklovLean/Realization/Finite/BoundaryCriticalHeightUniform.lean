module

public import SteklovLean.Realization.Finite.BoundaryChordUniformParameter
public import SteklovLean.Realization.Finite.BoundaryCriticalDenomUniform
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual height coordinate in the joint marked spherical chart. -/
def criticalBoundaryJointHeight (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (articleAnnulusVerticalParam z.1.1 z.1.2 z.2).2

/-- Joint smoothness of the literal geometric height at each marked centre. -/
theorem criticalBoundaryJointHeight_contDiffAt {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ criticalBoundaryJointHeight ((c,θ),(Real.artanh c,θ)) := by
  have hh := articleActualAnnulusChart_joint_contDiffAt (c := c) (θ := θ) (p := 0) hc hc1 rfl rfl
  let T : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) :=
    fun z => (z.1,(0,z.2))
  have hT : ContDiffAt ℝ ∞ T ((c,θ),(Real.artanh c,θ)) := by dsimp [T]; fun_prop
  have hchart := hh.comp ((c,θ),(Real.artanh c,θ)) hT
  have hproj := (articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _ hchart).snd
  change ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    (articleAnnulusVerticalCoordinates (articleActualAnnulusChart z.1.1 z.1.2 0 z.2.1 z.2.2)).2) _
  exact hproj

/-- The literal spherical height is uniformly quadratic at all marked
boundary points of the critical branch. -/
theorem criticalBranch_native_height_uniform_quadratic :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
      |nativeBoundaryChartHeight (realizationCriticalParameter d) φ.toReal w| ≤ C*‖w‖^2 := by
  obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound criticalBoundaryJointHeight
    criticalBoundaryMarks criticalBoundaryMarks_compact 2 (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact criticalBoundaryJointHeight_contDiffAt hc hc1)
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  let F : ℝ × ℝ → ℝ := fun v => criticalBoundaryJointHeight (z.1,q+v)
  let S : Set (ℝ × ℝ) := Metric.ball 0 ε
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hlocal (v : ℝ × ℝ) (hv : v ∈ S) :
      ContDiffAt ℝ 3 F v ∧ ‖iteratedFDeriv ℝ 2 F v‖ ≤ C := by
    have hvnear : (z.1,q+v) ∈ Metric.thickening ε criticalBoundaryMarks := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨z,hz,?_⟩
      change dist (z.1,q+v) (z.1,q) < ε
      rw [Prod.dist_eq]
      have he : q+v-q = v := by abel
      simp only [dist_self,dist_eq_norm,he]
      simpa [S,Metric.mem_ball,dist_zero_right] using hv
    obtain ⟨hs,hj⟩ := hjets _ hvnear
    let P : ℝ × ℝ → ℝ := fun v => criticalBoundaryJointHeight (z.1,v)
    have hp : ContDiffAt ℝ 3 P (q+v) := hs.comp (q+v) (by fun_prop)
    have hf : ContDiffAt ℝ 3 F v := hp.comp v (by fun_prop)
    have hslice := BridgeScale.finite_slice_norm_le z.1 (q+v) 2 (hs.of_le (by norm_num))
    have htrans := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := P) 2 q v
    refine ⟨hf,?_⟩
    change ‖iteratedFDeriv ℝ 2 (fun v => P (q+v)) v‖ ≤ C
    rw [htrans]
    exact hslice.trans hj
  let L : ℝ × ℝ → ℝ := fun v => (articleAnnulusVerticalParam c θ v).2
  have he : F = fun v => L (q+v) := by
    funext v
    cases v
    rfl
  have hL : ContDiffAt ℝ 2 L q := ((articleAnnulusVerticalParam_contDiffAt hc0 hc1 θ).snd).of_le (by simp)
  have hL0 : L q = 0 := by
    simp [L,q,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
      articleActualAnnulusChart_center hc0 hc1]
  have hLder : fderiv ℝ L q = 0 := articleAnnulusVerticalParam_height_fderiv_zero hc0 hc1
  have hF0 : F 0 = 0 := by simp [he,hL0]
  have hFder : fderiv ℝ F 0 = 0 := by
    rw [he]
    have hq : DifferentiableAt ℝ (fun v : ℝ × ℝ => q+v) 0 := by fun_prop
    have hLf : DifferentiableAt ℝ L ((fun v : ℝ × ℝ => q+v) 0) := by
      simpa using hL.differentiableAt (by norm_num)
    change fderiv ℝ (L ∘ (fun v : ℝ × ℝ => q+v)) 0 = 0
    rw [fderiv_comp 0 hLf hq]
    simp [hLder]
  have hb (v : ℝ × ℝ) (hv : v ∈ S) : ‖fderiv ℝ (fderiv ℝ F) v‖ ≤ C := by
    have hi : ‖fderiv ℝ (fderiv ℝ F) v‖ = ‖iteratedFDeriv ℝ 2 F v‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [hi]
    exact (hlocal v hv).2
  have hl (u : ℝ × ℝ) (hu : u ∈ S) (v : ℝ × ℝ) (hv : v ∈ S) :
      ‖fderiv ℝ F u-fderiv ℝ F v‖ ≤ C*‖u-v‖ :=
    (convex_ball (0:ℝ × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (((hlocal x hx).1).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hb hv hu
  have ht := convex_taylor_remainder_bound (convex_ball (0:ℝ × ℝ) ε) F
    (fun x hx => ((hlocal x hx).1).differentiableAt (by norm_num)) hC.le hl
    (Metric.mem_ball_self hε) hw
  rw [hFder,hF0] at ht
  simp only [zero_apply,sub_zero] at ht
  have hFeq : F = nativeBoundaryChartHeight c θ := by
    funext v
    cases v
    rfl
  rw [hFeq] at ht
  simpa [Real.norm_eq_abs] using ht


/-- Framed ambient annulus point before applying the inverse sphere chart. -/
def criticalBoundaryJointFramedPosition (z : (ℝ × ℝ) × (ℝ × ℝ)) : ExteriorAmbient :=
  (articleAnnulusHalfCenterFrame z.1.1 z.1.2 0).symm (annulusPosition z.1.1 z.2.1 z.2.2)

/-- The framed ambient point is jointly smooth at each marked centre. -/
theorem criticalBoundaryJointFramedPosition_contDiffAt {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ criticalBoundaryJointFramedPosition ((c,θ),(Real.artanh c,θ)) := by
  let A := fun z : (ℝ × ℝ) × (ℝ × ℝ) => annulusPosition z.1.1 z.2.1 z.2.2
  have hA : ContDiffAt ℝ ∞ A ((c,θ),(Real.artanh c,θ)) := by
    have hs : 1-c^2 ≠ 0 := by nlinarith
    have hrat : (1+c)/(1-c) ≠ 0 := by apply div_ne_zero <;> linarith
    have hpos : 0 < (1+c)/(1-c) := by positivity
    have hart : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Real.artanh z.1.1)
        ((c,θ),(Real.artanh c,θ)) := by
      unfold Real.artanh
      apply ContDiffAt.log
      · exact ((show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (1+z.1.1)/(1-z.1.1))
            ((c,θ),(Real.artanh c,θ)) by
              apply ContDiffAt.div <;> try fun_prop
              change 1-c ≠ 0
              linarith).sqrt hrat)
      · exact (Real.sqrt_pos.2 hpos).ne'
    have hsq : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Real.sqrt (1-z.1.1^2))
        ((c,θ),(Real.artanh c,θ)) :=
      (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => 1-z.1.1^2)
        ((c,θ),(Real.artanh c,θ)) by fun_prop).sqrt hs
    dsimp [A,annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,neckScale]
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp <;> fun_prop (disch := assumption)
  have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hc hc1).comp
    ((c,θ),(Real.artanh c,θ)) (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1)
      ((c,θ),(Real.artanh c,θ)) by fun_prop)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp
    ((c,θ),(Real.artanh c,θ)) (show ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (-z.1.2,A z))
      ((c,θ),(Real.artanh c,θ)) from
        (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) => -z.1.2)
          ((c,θ),(Real.artanh c,θ)) by fun_prop).prodMk hA)
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp
    ((c,θ),(Real.artanh c,θ)) ((hm.prodMk (show ContDiffAt ℝ ∞
      (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ)) ((c,θ),(Real.artanh c,θ)) by fun_prop)).prodMk hR)
  change ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    (articleAnnulusHalfCenterFrame z.1.1 z.1.2 0).symm (annulusPosition z.1.1 z.2.1 z.2.2)) _
  simp only [articleAnnulusHalfCenterFrame_inverse_apply]
  exact hQ

/-- All framed annulus points in one common native neighborhood satisfy
the actual sphere-chart nondegeneracy required by the chord identity. -/
theorem criticalBranch_native_framed_uniform_near :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let c := realizationCriticalParameter d
        let θ := φ.toReal
        ‖(articleAnnulusHalfCenterFrame c θ 0).symm
          (annulusPosition c (Real.artanh c+w.1) (θ+w.2))-sphereChartXAxis‖ < 1/4 := by
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {z | ‖criticalBoundaryJointFramedPosition z-sphereChartXAxis‖ < 1/4}
  have hsub : criticalBoundaryMarks ⊆ interior U := by
    intro z hz
    obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
    rcases z with ⟨⟨c,θ⟩,q⟩
    dsimp at hq
    subst q
    have hs := (criticalBoundaryJointFramedPosition_contDiffAt (θ := θ) hc hc1).continuousAt
    have hzero : criticalBoundaryJointFramedPosition ((c,θ),(Real.artanh c,θ)) = sphereChartXAxis :=
      articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
    apply mem_interior_iff_mem_nhds.mpr
    have hh := (hs.sub continuousAt_const).norm.eventually_lt_const
      (show ‖criticalBoundaryJointFramedPosition ((c,θ),(Real.artanh c,θ))-sphereChartXAxis‖ < (1/4:ℝ) by rw [hzero,sub_self,norm_zero]; norm_num)
    exact hh
  obtain ⟨ε,hε,hεsub⟩ := criticalBoundaryMarks_compact.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hnear : (z.1,q+w) ∈ Metric.cthickening ε criticalBoundaryMarks := by
    apply Metric.mem_cthickening_of_dist_le (z.1,q+w) z ε criticalBoundaryMarks hz
    change dist (z.1,q+w) (z.1,q) ≤ ε
    rw [Prod.dist_eq]
    have he : q+w-q = w := by abel
    simp only [dist_self,dist_eq_norm,he,max_eq_right (norm_nonneg w)]
    exact (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < ε).le
  have hh := interior_subset (hεsub hnear)
  change ‖criticalBoundaryJointFramedPosition (z.1,q+w)-sphereChartXAxis‖ < 1/4 at hh
  simpa [criticalBoundaryJointFramedPosition,z,q,Prod.fst_add,Prod.snd_add] using hh

/-- The actual ambient chord logarithm equals the physical horizontal
radius logarithm plus its normal linear jet, with a uniform quadratic error
on the punctured physical disk of the critical branch. -/
theorem criticalBranch_physical_chord_log_uniform_quadratic (k : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let θ := φ.toReal
      let H := nativeBoundaryHorizontal c θ
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := Function.invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, x ≠ 0 →
        H (W x) = x ∧ ContDiffAt ℝ k W x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
        ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧ (∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C) ∧
        |Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
          annulusPosition c (Real.artanh c) θ‖ -
          Real.log (physicalRadiusFlatDisplacement x) - c/2*(W x).1| ≤ C*‖x‖^2 := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hW⟩ := criticalBranch_physical_inverse_uniform_quadratic k
  obtain ⟨εh,A,hεh,hA,hheight⟩ := criticalBranch_native_height_uniform_quadratic
  obtain ⟨εd,E,hεd,hE,hden⟩ := criticalBranch_native_denomLog_uniform_quadratic
  obtain ⟨εn,hεn,hnear⟩ := criticalBranch_native_framed_uniform_near
  let δ := min δ₀ (min (εh/8) (min (εd/8) (εn/8)))
  let C := B+(16*A)^2+16*E
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδh : δ ≤ εh/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ εd/8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδn : δ ≤ εn/8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let H := nativeBoundaryHorizontal c θ
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := Function.invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  change ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, x ≠ 0 →
    H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧ (∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C) ∧
    |Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
      annulusPosition c (Real.artanh c) θ‖ -
      Real.log (physicalRadiusFlatDisplacement x) - c/2*(W x).1| ≤ C*‖x‖^2
  intro x hx hxne
  have hw := hW d hd hdhalf φ x ((Metric.closedBall_subset_closedBall hδ₀') hx)
  change H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ B*‖x‖^2 ∧
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ B at hw
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hsmallh : W x ∈ Metric.ball (0:ℝ × ℝ) εh := by rw [Metric.mem_ball,dist_zero_right]; nlinarith [hw.2.2.2.2.1]
  have hsmalld : W x ∈ Metric.ball (0:ℝ × ℝ) εd := by rw [Metric.mem_ball,dist_zero_right]; nlinarith [hw.2.2.2.2.1]
  have hsmalln : W x ∈ Metric.ball (0:ℝ × ℝ) εn := by rw [Metric.mem_ball,dist_zero_right]; nlinarith [hw.2.2.2.2.1]
  have ht := hheight d hd hdhalf φ (W x) hsmallh
  have hden' := hden d hd hdhalf φ (W x) hsmalld
  have hnear' := hnear d hd hdhalf φ (W x) hsmalln
  have hsquare : ‖W x‖^2 ≤ (4*‖x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw.2.2.2.2.1 2
  let R := physicalRadiusFlatDisplacement x
  let Z := nativeBoundaryChartHeight c θ (W x)
  have hR : ‖x‖ ≤ R := (physicalRadiusFlatDisplacement_norm_bounds x).1
  have hRp : 0 < R := hxpos.trans_le hR
  have hZ : |Z| ≤ 16*A*‖x‖^2 := by
    have hh := mul_le_mul_of_nonneg_left hsquare hA.le
    nlinarith
  have hratio : |Z/R| ≤ 16*A*‖x‖ := by
    rw [abs_div,abs_of_pos hRp]
    apply (div_le_iff₀ hRp).2
    have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ 16*A*‖x‖ by positivity)
    nlinarith
  have hratio2 : (Z/R)^2 ≤ ((16*A)*‖x‖)^2 := by
    rw [← sq_abs (Z/R)]
    exact pow_le_pow_left₀ (abs_nonneg _) hratio 2
  have hlog0 : 0 ≤ Real.log (1+(Z/R)^2) := Real.log_nonneg (by nlinarith [sq_nonneg (Z/R)])
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+(Z/R)^2 by positivity)
  have hheightlog : |Real.log (1+(Z/R)^2)| ≤ (16*A)^2*‖x‖^2 := by
    rw [abs_of_nonneg hlog0]
    nlinarith
  have hdenq : |Real.log (nativeBoundaryVerticalDenom c θ (W x))+c*(W x).1| ≤ 16*E*‖x‖^2 := by
    have hh := mul_le_mul_of_nonneg_left hsquare hE.le
    nlinarith
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hnonzero : articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c+(W x).1,θ+(W x).2) ≠ 0 := by
    change H (W x) ≠ 0
    rw [hw.1]
    exact hxne
  have hdecomp := nativeBoundary_log_chord_decomposition hc hc1 θ (W x) hnear' hnonzero
  have hcenter : articleAnnulusBoundaryCenter c (θ : Real.Angle) = annulusPosition c (Real.artanh c) θ := by
    change annulusCylinderPosition c (_, (θ : AddCircle (2*Real.pi))) = _
    rw [annulusCylinderPosition_coe]
  rw [hcenter] at hdecomp
  change Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
    annulusPosition c (Real.artanh c) θ‖ =
    Real.log (physicalRadiusFlatDisplacement (H (W x))) +
      (1/2:ℝ)*Real.log (1+(Z/physicalRadiusFlatDisplacement (H (W x)))^2) -
      (1/2:ℝ)*Real.log (nativeBoundaryVerticalDenom c θ (W x)) at hdecomp
  rw [hw.1] at hdecomp
  refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,?_,?_,?_⟩
  · exact hw.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg (16*A),hE]) (sq_nonneg _))
  · intro j hj
    exact (hw.2.2.2.2.2.2 j hj).trans (by dsimp [C]; nlinarith [sq_nonneg (16*A),hE])
  · rw [hdecomp]
    have ha := abs_sub ((1/2:ℝ)*Real.log (1+(Z/R)^2))
      ((1/2:ℝ)*(Real.log (nativeBoundaryVerticalDenom c θ (W x))+c*(W x).1))
    have he : Real.log R + (1/2:ℝ)*Real.log (1+(Z/R)^2) -
        (1/2:ℝ)*Real.log (nativeBoundaryVerticalDenom c θ (W x)) - Real.log R - c/2*(W x).1 =
        (1/2:ℝ)*Real.log (1+(Z/R)^2) -
        (1/2:ℝ)*(Real.log (nativeBoundaryVerticalDenom c θ (W x))+c*(W x).1) := by ring
    rw [he]
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at ha
    apply ha.trans
    have h1 := mul_le_mul_of_nonneg_left hheightlog (by norm_num : (0:ℝ) ≤ 1/2)
    have h2 := mul_le_mul_of_nonneg_left hdenq (by norm_num : (0:ℝ) ≤ 1/2)
    dsimp [C]
    nlinarith [sq_nonneg ‖x‖,mul_nonneg hB.le (sq_nonneg ‖x‖),
      mul_nonneg (sq_nonneg (16*A)) (sq_nonneg ‖x‖),mul_nonneg hE.le (sq_nonneg ‖x‖)]

/-- The literal native chord correction has a uniform pointwise quadratic
bound, obtained from the previously established all-jet annular estimate. -/
theorem native_chord_log_uniform_pointwise_quadratic :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ c t θ : ℝ, 0 < c → c < 1 →
      ∀ w : ℝ × ℝ, w ≠ 0 → ‖w‖ ≤ δ →
        |Real.log ‖annulusPosition c (t+w.1) (θ+w.2)-annulusPosition c t θ‖ -
          Real.log (physicalRadiusFlatDisplacement w) - Real.log (annulusRadius c t) -
          Real.tanh t/2*w.1| ≤ C*‖w‖^2 := by
  obtain ⟨δ,C,hδ,hC,hjets⟩ := chordNativeLogCorrection_uniform_spatial_jets_quadratic 0
  refine ⟨δ,C,hδ,by linarith,?_⟩
  intro c t θ hc hc1 w hw hsmall
  let ρ := ‖w‖
  let u : ℝ × ℝ := ρ⁻¹ • w
  have hρ : 0 < ρ := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    dsimp [u,ρ]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have heu : ρ • u = w := by simp [u,smul_smul,hρ.ne']
  have hh := hjets t c θ ρ hc hc1 hρ hsmall u (by rw [hu]; norm_num)
    (by rw [hu]; norm_num) 0 (by omega)
  rw [norm_iteratedFDeriv_zero] at hh
  have hlin : ρ*u.1 = w.1 := by
    have ht := congrArg Prod.fst heu
    simpa using ht
  have heprod : Real.tanh t/2*ρ*u.1 = Real.tanh t/2*w.1 := by rw [mul_assoc,hlin]
  simp only [heu,heprod] at hh
  simpa [Real.norm_eq_abs,ρ] using hh

/-- The exact native and physical logarithmic radii, with the required
constant log c, differ quadratically on the punctured physical disk. -/
theorem criticalBranch_native_physical_logRadius_uniform_quadratic (k : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := Function.invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, x ≠ 0 →
        H (W x) = x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧
        (0 < (W x).1 ↔ 0 < x.1) ∧ ContDiffAt ℝ k W x ∧
        ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧ (∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C) ∧
        |Real.log (physicalRadiusFlatDisplacement x) -
          Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c| ≤ C*‖x‖^2 := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hchord⟩ := criticalBranch_physical_chord_log_uniform_quadratic k
  obtain ⟨ε,A,hε,hA,hnative⟩ := native_chord_log_uniform_pointwise_quadratic
  let δ := min δ₀ (ε/8)
  let C := B+16*A
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδε : δ ≤ ε/8 := min_le_right _ _
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let H := nativeBoundaryHorizontal c θ
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := Function.invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  change ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, x ≠ 0 →
    H (W x) = x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧
    (0 < (W x).1 ↔ 0 < x.1) ∧ ContDiffAt ℝ k W x ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧ (∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C) ∧
    |Real.log (physicalRadiusFlatDisplacement x) -
      Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c| ≤ C*‖x‖^2
  intro x hx hxne
  have hw := hchord d hd hdhalf φ x ((Metric.closedBall_subset_closedBall hδ₀') hx) hxne
  change H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ B*‖x‖^2 ∧ (∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ B) ∧
    |Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
      annulusPosition c (Real.artanh c) θ‖ -
      Real.log (physicalRadiusFlatDisplacement x) - c/2*(W x).1| ≤ B*‖x‖^2 at hw
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hwle : ‖W x‖ ≤ ε := by nlinarith [hw.2.2.2.2.1]
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hH0 : H 0 = 0 := by
    simp [H,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
  have hwne : W x ≠ 0 := by
    intro hz
    rw [hz,hH0] at hw
    exact hxne hw.1.symm
  have hh := hnative c (Real.artanh c) θ hc hc1 (W x) hwne hwle
  rw [annulusRadius_boundary hc hc1,Real.tanh_artanh ⟨by linarith,hc1⟩] at hh
  have hsquare : ‖W x‖^2 ≤ (4*‖x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw.2.2.2.2.1 2
  have hnat : |Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
      annulusPosition c (Real.artanh c) θ‖ -
      Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c - c/2*(W x).1| ≤ 16*A*‖x‖^2 := by
    have hp := mul_le_mul_of_nonneg_left hsquare hA.le
    nlinarith
  refine ⟨hw.1,hw.2.2.1,hw.2.2.2.1,hw.2.1,hw.2.2.2.2.1,?_,?_,?_⟩
  · exact hw.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _))
  · intro j hj
    exact (hw.2.2.2.2.2.2.1 j hj).trans (by dsimp [C]; linarith)
  · have ht := abs_sub
      (Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
        annulusPosition c (Real.artanh c) θ‖ -
        Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c - c/2*(W x).1)
      (Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
        annulusPosition c (Real.artanh c) θ‖ -
        Real.log (physicalRadiusFlatDisplacement x) - c/2*(W x).1)
    have he : Real.log (physicalRadiusFlatDisplacement x) -
        Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c =
        (Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
          annulusPosition c (Real.artanh c) θ‖ -
          Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c - c/2*(W x).1) -
        (Real.log ‖annulusPosition c (Real.artanh c+(W x).1) (θ+(W x).2) -
          annulusPosition c (Real.artanh c) θ‖ -
          Real.log (physicalRadiusFlatDisplacement x) - c/2*(W x).1) := by ring
    rw [he]
    apply ht.trans
    dsimp [C]
    nlinarith [hw.2.2.2.2.2.2.2,hnat]


end SteklovLean.Realization.Finite
