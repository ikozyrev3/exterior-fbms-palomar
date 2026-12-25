module

public import SteklovLean.Realization.Finite.ArticleStackingAttachment

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The bridge patches of the stacking are pairwise disjoint. Patches at
interfaces with a common sheet are separated in angle; for the other interfaces
the heights in the two cut frames are compared through the normal tube of the
annulus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField AnnulusGraph

private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ

/-- Ambient point of a tube coordinate at the mark `θ`. -/
def tubePoint (θ : ℝ) (w : Box) : ExteriorAmbient :=
  endpoint (collarPhase (edgeMark (4/5) θ,w),w.2)

theorem tubePoint_height (θ : Real.Angle) (b p : ℝ) (w : Box) :
    (cutVerticalChart (4/5) ((θ.toReal,(b,p)),w)).2 = stackCutHeight θ b p (tubePoint θ.toReal w) :=
  rfl

theorem tubePoint_shift (θ φ : Real.Angle) (w : Box) :
    tubePoint θ.toReal w = tubePoint φ.toReal ((w.1.1,w.1.2+(θ-φ).toReal),w.2) := by
  have e : ((φ.toReal+(w.1.2+(θ-φ).toReal) : ℝ) : Real.Angle) = ((θ.toReal+w.1.2 : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_add,Real.Angle.coe_add,Real.Angle.coe_toReal,
      Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    abel
  have hs : Real.sin (φ.toReal+(w.1.2+(θ-φ).toReal)) = Real.sin (θ.toReal+w.1.2) := by
    rw [← Real.Angle.sin_coe,e,Real.Angle.sin_coe]
  have hc : Real.cos (φ.toReal+(w.1.2+(θ-φ).toReal)) = Real.cos (θ.toReal+w.1.2) := by
    rw [← Real.Angle.cos_coe,e,Real.Angle.cos_coe]
  unfold tubePoint
  congr 2
  change normalPhase (4/5) (Real.artanh (4/5)+w.1.1,θ.toReal+w.1.2) =
    normalPhase (4/5) (Real.artanh (4/5)+w.1.1,φ.toReal+(w.1.2+(θ-φ).toReal))
  unfold normalPhase annulusPosition annulusNormal annulusCoordinates
  simp only [hs,hc]

/-- Chart coordinates of a point near the axis are small. -/
theorem sphereChartInverse_small {Y : ExteriorAmbient} {r : ℝ} (hr : r ≤ 1/4)
    (h : ‖Y - sphereChartXAxis‖ ≤ r) :
    Y + sphereChartXAxis ≠ 0 ∧ ∀ i : Fin 3, |(sphereChartInverse Y).ofLp i| ≤ 2*r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h
  let Z := Y - sphereChartXAxis
  have c (i : Fin 3) : |Z.ofLp i| ≤ r :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Z i : |Z.ofLp i| ≤ ‖Z‖).trans h
  have a0 : sphereChartXAxis.ofLp 0 = 1 := by simp [sphereChartXAxis]
  have a1 : sphereChartXAxis.ofLp 1 = 0 := by simp [sphereChartXAxis]
  have a2 : sphereChartXAxis.ofLp 2 = 0 := by simp [sphereChartXAxis]
  have z0 : Y.ofLp 0 = 1 + Z.ofLp 0 := by simp [Z,a0]
  have z1 : Y.ofLp 1 = Z.ofLp 1 := by simp [Z,a1]
  have z2 : Y.ofLp 2 = Z.ofLp 2 := by simp [Z,a2]
  have n1 := sphereChart_norm_sq_coords Y
  have n2 := sphereChart_norm_sq_coords (Y + sphereChartXAxis)
  have n3 := sphereChart_norm_sq_coords Z
  simp only [PiLp.add_apply,a0,a1,a2] at n2
  have hZ : ‖Z‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hZ0 : 0 ≤ ‖Z‖^2 := sq_nonneg _
  have c0 := abs_le.mp (c 0)
  have hden : 3 ≤ ‖Y + sphereChartXAxis‖^2 := by
    rw [n2,z0]
    nlinarith [sq_nonneg (Y.ofLp 1 + 0),sq_nonneg (Y.ofLp 2 + 0)]
  have hdp : 0 < ‖Y + sphereChartXAxis‖^2 := by linarith
  refine ⟨fun e => by rw [e,norm_zero] at hden; norm_num at hden,?_⟩
  have key {x : ℝ} (hx : |x| ≤ 3*r) : |2/‖Y + sphereChartXAxis‖^2*x| ≤ 2*r := by
    rw [abs_mul,abs_of_pos (div_pos two_pos hdp),div_mul_eq_mul_div,div_le_iff₀ hdp]
    nlinarith
  intro i
  fin_cases i
  · change |(sphereChartInverse Y).ofLp 0| ≤ _
    rw [sphereChartInverse_axis_coord]
    apply key
    have : ‖Y‖^2 - 1 = 2*Z.ofLp 0 + ‖Z‖^2 := by rw [n1,n3,z0,z1,z2]; ring
    rw [this,abs_le]
    constructor <;> nlinarith
  · change |(sphereChartInverse Y).ofLp 1| ≤ _
    rw [sphereChartInverse_first_transverse_coord,z1]
    apply key
    rw [abs_mul,abs_two]
    linarith [c 1]
  · change |(sphereChartInverse Y).ofLp 2| ≤ _
    rw [sphereChartInverse_second_transverse_coord,z2]
    apply key
    rw [abs_mul,abs_two]
    linarith [c 2]

/-- Tube points of small coordinates stay away from the excluded pole. -/
theorem tubePoint_regular :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : Real.Angle) (w : Box), ‖w‖ < ε →
      stackCutFrame θ 0 0 (tubePoint θ.toReal w) + sphereChartXAxis ≠ 0 := by
  let K : Set ((ℝ × (ℝ × ℝ)) × Box) := (fun t : ℝ => ((t,(0,0)),0)) '' Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {z : (ℝ × (ℝ × ℝ)) × Box | ‖cutCollarPoint (4/5) z - sphereChartXAxis‖ < 1}
  have hU : K ⊆ interior U := by
    rintro _ ⟨t,_,rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have hc := (cutCollarPoint_smooth (by norm_num : (0:ℝ) < 4/5) (by norm_num) t).continuousAt
    have h1 : ContinuousAt (fun z : (ℝ × (ℝ × ℝ)) × Box =>
        ‖cutCollarPoint (4/5) z - sphereChartXAxis‖) ((t,(0,0)),0) :=
      (hc.sub continuousAt_const).norm
    refine h1.eventually_lt_const ?_
    change ‖cutCollarPoint (4/5) ((t,(0,0)),0) - sphereChartXAxis‖ < 1
    rw [cutCollarPoint_centre (by norm_num : (0:ℝ) < 4/5) (by norm_num),sub_self,norm_zero]
    exact one_pos
  obtain ⟨ε,hε,H⟩ := hK.exists_thickening_subset_open isOpen_interior hU
  refine ⟨ε,hε,fun θ w hw e => ?_⟩
  have hm : ((θ.toReal,(0,0)),w) ∈ U := by
    apply interior_subset
    apply H
    rw [Metric.mem_thickening_iff]
    exact ⟨((θ.toReal,(0,0)),0),⟨_,abs_le.mp (Real.Angle.abs_toReal_le_pi θ),rfl⟩,
      by simpa [Prod.dist_eq,hε] using hw⟩
  change ‖stackCutFrame θ 0 0 (tubePoint θ.toReal w) - sphereChartXAxis‖ < 1 at hm
  rw [eq_neg_of_add_eq_zero_left e,← neg_add',norm_neg,← two_smul ℝ,norm_smul] at hm
  norm_num [sphereChartXAxis] at hm

/-- Every point close to a mark has a tube coordinate of comparable size. -/
theorem tubePoint_surjective :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (θ : Real.Angle) (X : ExteriorAmbient) (r : ℝ), r ≤ δ → 0 < r →
      ‖X - boundaryCentre θ‖ ≤ r → ∃ w : Box, ‖w‖ ≤ 4*r ∧ tubePoint θ.toReal w = X := by
  obtain ⟨ε₁,hε₁,H⟩ := stackCollarChart_error (m := 1/5) (by norm_num)
  obtain ⟨ε₂,hε₂,V⟩ := cutVerticalChart_error (m := 1/4) (by norm_num)
  obtain ⟨ε₃,hε₃,R⟩ := tubePoint_regular
  let ε := min (min ε₁ ε₂) ε₃
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hε₃
  refine ⟨min (1/4) (ε/8),by positivity,?_⟩
  intro θ X r hr hr0 hX
  have r1 : r ≤ 1/4 := hr.trans (min_le_left _ _)
  have r2 : r ≤ ε/8 := hr.trans (min_le_right _ _)
  let Ψ : Box → Box := fun w => ((5/4:ℝ) • (cutCollarChart (4/5) ((θ.toReal,(0,0)),w)).1,
    (cutVerticalChart (4/5) ((θ.toReal,(0,0)),w)).2)
  have small {w : Box} (hw : w ∈ Metric.closedBall (0 : Box) (4*r)) : ‖w‖ < ε₁ ∧ ‖w‖ < ε₂ := by
    have : ‖w‖ ≤ 4*r := by simpa using hw
    have h3 : ‖w‖ < ε := by linarith
    exact lt_min_iff.mp (lt_min_iff.mp h3).1
  have lin : ApproximatesLinearOn Ψ (ContinuousLinearMap.id ℝ Box)
      (Metric.closedBall 0 (4*r)) (1/4) := by
    intro y hy x hx
    have h1 := H θ 0 0 x y (by simpa using hε₁) (by simpa using hε₁) (small hx).1 (small hy).1
    have h2 := V θ 0 0 x y (by simpa using hε₂) (by simpa using hε₂) (small hx).2 (small hy).2
    refine max_le ?_ ?_
    · change ‖(5/4:ℝ) • (cutCollarChart (4/5) ((θ.toReal,(0,0)),y)).1 -
        (5/4:ℝ) • (cutCollarChart (4/5) ((θ.toReal,(0,0)),x)).1 - (y.1-x.1)‖ ≤ _
      have e : (5/4:ℝ) • (cutCollarChart (4/5) ((θ.toReal,(0,0)),y)).1 -
        (5/4:ℝ) • (cutCollarChart (4/5) ((θ.toReal,(0,0)),x)).1 - (y.1-x.1) =
        (5/4:ℝ) • ((cutCollarChart (4/5) ((θ.toReal,(0,0)),y)).1 -
          (cutCollarChart (4/5) ((θ.toReal,(0,0)),x)).1 - (4/5:ℝ) • (y.1-x.1)) := by
        rw [smul_sub,smul_sub,smul_smul]
        norm_num
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
      push_cast
      linarith
    · change |(cutVerticalChart (4/5) ((θ.toReal,(0,0)),y)).2 -
        (cutVerticalChart (4/5) ((θ.toReal,(0,0)),x)).2 - (y.2-x.2)| ≤ _
      push_cast
      exact h2
  let inv : (ContinuousLinearMap.id ℝ Box).NonlinearRightInverse :=
    { toFun := id, nnnorm := 1, bound' := fun y => by simp, right_inv' := fun y => rfl }
  have surj := lin.surjOn_closedBall_of_nonlinearRightInverse inv (by positivity) Subset.rfl
  have point0 : cutCollarPoint (4/5) ((θ.toReal,(0,0)),(0 : Box)) = sphereChartXAxis :=
    cutCollarPoint_centre (by norm_num) (by norm_num) θ.toReal
  obtain ⟨_,z0⟩ := sphereChartInverse_small (Y := sphereChartXAxis) (r := 0) (by norm_num)
    (by simp)
  have zero (i : Fin 3) : (sphereChartInverse sphereChartXAxis).ofLp i = 0 := by
    have := z0 i
    rw [mul_zero] at this
    exact abs_nonpos_iff.mp this
  have Ψ0 : Ψ 0 = 0 := by
    have h1 : (cutCollarChart (4/5) ((θ.toReal,(0,0)),(0 : Box))).1 = 0 := by
      change horizontalCoord (sphereChartInverse (cutCollarPoint (4/5) _)) = 0
      rw [point0]
      exact Prod.ext (zero 0) (zero 1)
    have h2 : (cutVerticalChart (4/5) ((θ.toReal,(0,0)),(0 : Box))).2 = 0 := by
      change (sphereChartInverse (cutCollarPoint (4/5) _)).ofLp 2 = 0
      rw [point0]
      exact zero 2
    change ((5/4:ℝ) • _,_) = (0 : Box)
    rw [h1,h2,smul_zero]
    rfl
  let Y := stackCutFrame θ 0 0 X
  have hY : ‖Y - sphereChartXAxis‖ ≤ r := by
    have h1 := (boundary_frame_band (by norm_num : (0:ℝ)<4/5) (by norm_num) θ X).1
    change ‖rimFrame (4/5) θ X - sphereChartXAxis‖ = ‖X - boundaryCentre θ‖ at h1
    have h2 : Y = rimFrame (4/5) θ X := by
      change articleHalfRecenteringQTranspose 0 0 _ = _
      rw [articleHalfRecenteringQTranspose_zero_parameters]
      rfl
    rw [h2,h1]
    exact hX
  obtain ⟨hne,hc⟩ := sphereChartInverse_small r1 hY
  let y : Box := ((5/4:ℝ) • ((sphereChartInverse Y).ofLp 0,(sphereChartInverse Y).ofLp 1),
    (sphereChartInverse Y).ofLp 2)
  have hy : y ∈ Metric.closedBall (Ψ 0) (((inv.nnnorm : ℝ)⁻¹ - ((1/4 : ℝ≥0) : ℝ))*(4*r)) := by
    rw [Ψ0,mem_closedBall_zero_iff]
    have e : ((inv.nnnorm : ℝ)⁻¹ - ((1/4 : ℝ≥0) : ℝ))*(4*r) = 3*r := by
      change (((1 : ℝ≥0) : ℝ)⁻¹ - ((1/4 : ℝ≥0) : ℝ))*(4*r) = 3*r
      push_cast
      ring
    rw [e]
    refine max_le ?_ ((hc 2).trans (by linarith))
    change ‖(5/4:ℝ) • _‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
    have : ‖((sphereChartInverse Y).ofLp 0,(sphereChartInverse Y).ofLp 1)‖ ≤ 2*r :=
      max_le (hc 0) (hc 1)
    linarith
  obtain ⟨w,hw,e⟩ := surj hy
  have hw' : ‖w‖ ≤ 4*r := by simpa using hw
  refine ⟨w,hw',?_⟩
  let P := stackCutFrame θ 0 0 (tubePoint θ.toReal w)
  have e1 := congrArg Prod.fst e
  have e2 : (sphereChartInverse P).ofLp 2 = (sphereChartInverse Y).ofLp 2 := congrArg Prod.snd e
  change (5/4:ℝ) • ((sphereChartInverse P).ofLp 0,(sphereChartInverse P).ofLp 1) =
    (5/4:ℝ) • ((sphereChartInverse Y).ofLp 0,(sphereChartInverse Y).ofLp 1) at e1
  have e1' := smul_right_injective Plane (by norm_num : (5/4:ℝ) ≠ 0) e1
  have eI : sphereChartInverse P = sphereChartInverse Y := by
    ext i
    fin_cases i
    · exact congrArg Prod.fst e1'
    · exact congrArg Prod.snd e1'
    · exact e2
  have hP : P + sphereChartXAxis ≠ 0 := by
    apply R
    exact (hw'.trans_lt (by linarith)).trans_le (min_le_right _ _)
  have eP : P = Y := by
    rw [← sphereChart_rightInverse P hP,eI,sphereChart_rightInverse Y hne]
  rw [← stackFrame_cutFrame θ 0 0 (tubePoint θ.toReal w)]
  change stackFrame θ 0 0 P = X
  rw [eP]
  exact stackFrame_cutFrame θ 0 0 X

/-- Heights of one point in the cut frames of two nearby marks agree after
adding the offsets of the frames. -/
theorem stackCutHeight_two_marks :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (θ φ : Real.Angle) (b p b' p' s : ℝ) (X : ExteriorAmbient),
      0 < s → s < ε → |b| ≤ s → |p| ≤ s → |b'| ≤ s → |p'| ≤ s →
      ‖X - boundaryCentre θ‖ ≤ s → ‖X - boundaryCentre φ‖ ≤ s →
      |stackCutHeight θ b p X + b - (stackCutHeight φ b' p' X + b')| ≤ C*s^2 := by
  obtain ⟨δ,hδ,surj⟩ := tubePoint_surjective
  obtain ⟨ε,C,hε,hC,second⟩ := cutVerticalChart_second
  refine ⟨min δ (ε/12),2*C*144,by positivity,by positivity,?_⟩
  intro θ φ b p b' p' s X hs hsε hb hp hb' hp' hθ hφ
  have s1 : s < δ := hsε.trans_le (min_le_left _ _)
  have s2 : s < ε/12 := hsε.trans_le (min_le_right _ _)
  obtain ⟨w,hw,rfl⟩ := surj θ X s s1.le hs hθ
  have ang : |(θ-φ).toReal| ≤ 8*s := by
    have h1 : 4/5*angleChord (θ-φ) ≤ 2*s := by
      rw [← boundary_centreDistance]
      have := norm_sub_le_norm_sub_add_norm_sub (boundaryCentre φ) (tubePoint θ.toReal w)
        (boundaryCentre θ)
      rw [norm_sub_rev (boundaryCentre φ) (tubePoint θ.toReal w)] at this
      change dist (boundaryCentre φ) (boundaryCentre θ) ≤ _
      rw [dist_eq_norm]
      linarith
    linarith [angleChord_lower_bound_toReal (θ-φ)]
  have h1 := second θ b p (12*s) w (by linarith) (by linarith) (by linarith) (by linarith)
  let w' : Box := ((w.1.1,w.1.2+(θ-φ).toReal),w.2)
  have n1 : |w.1.1| ≤ 4*s := (norm_fst_le w.1).trans ((norm_fst_le w).trans hw)
  have n2 : |w.1.2| ≤ 4*s := (norm_snd_le w.1).trans ((norm_fst_le w).trans hw)
  have n3 : |w.2| ≤ 4*s := (norm_snd_le w).trans hw
  have hw' : ‖w'‖ ≤ 12*s := by
    refine max_le (max_le ?_ ?_) ?_
    · change |w.1.1| ≤ _
      linarith
    · exact (abs_add_le _ _).trans (by linarith)
    · change |w.2| ≤ _
      linarith
  have h2 := second φ b' p' (12*s) w' (by linarith) (by linarith) (by linarith) hw'
  rw [tubePoint_height] at h1 h2
  rw [← tubePoint_shift θ φ w] at h2
  change |stackCutHeight φ b' p' (tubePoint θ.toReal w) - (w.2 - b')| ≤ _ at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The bridge patches of the stacking are pairwise disjoint. -/
theorem stack_patches_disjoint (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ)) →
        Pairwise fun x y : Σ i : Finset.Ioo 0 (M+2), Fin (stackingHeightSourceCount N i) =>
          Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
            ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)) := by
  obtain ⟨ε,C₂,hε,hC₂,two⟩ := stackCutHeight_two_marks
  have E' : 0 ≤ markError N M d := by
    have := rimError_nonneg N M d
    unfold markError
    positivity
  let T₀ := A + markError N M d + 256*C₂
  have hT₀ : 0 < T₀ := by unfold T₀; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_patches_miss N M hq hq1 hC hd hA,stackFactor_small N M one_pos,
    stack_middle_slope N M hd one_pos,
    stack_gaps_large N M (T := T₀) (e := 1) hq hq1 hC hT₀ one_pos,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+1)),
    h.eventually_lt_const (by positivity : 0 < d/3),
    hr.eventually_lt_const (by positivity : 0 < ε/16),
    hr.eventually_lt_const (by positivity : 0 < d/200)]
    with τ miss small slope gaps ht ht1 hlog hτd hρε hρd
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ D heights
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  change ρ < ε/16 at hρε
  change ρ < d/200 at hρd
  have hs : 10*C+1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith
  have gap := gaps w z hz data
  have hn0 (r : Fin (M+1)) : 0 ≤ stackingHalfGapHeight α (r.val+1) :=
    (by positivity : 0 ≤ T₀*τ).trans (gap r).1.le
  have par (i : ℕ) (hi : 0 < i ∧ i < M+2) (j) : |o i j| ≤ 16*ρ ∧ |p i j| ≤ 16*ρ := by
    have h1 := (stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans
      small
    have h2 := (slope w q z hq hq1 hzs sep data i hi j).2
    change |o i j| ≤ 1*ρ at h1
    change |p i j| ≤ 1*ρ at h2
    constructor <;> linarith
  -- marks of one sheet are far apart
  have near {i j i' j' k} (hi : 0 < i ∧ i < M+2) (hi' : 0 < i' ∧ i' < M+2)
      (hik : i = k-1 ∨ i = k) (hik' : i' = k-1 ∨ i' = k)
      (hne : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount N i)) ≠ ⟨i',j'⟩) {X : ExteriorAmbient}
      (h1 : ‖X - boundaryCentre (a i j)‖ ≤ 15*ρ) (h2 : ‖X - boundaryCentre (a i' j')‖ ≤ 15*ρ) :
      False := by
    let J : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
    let J' : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i',hi'.2⟩,hi'.1,hik'⟩,j'⟩
    have hJ : J ≠ J' := by
      intro e
      apply hne
      exact congrArg (fun J : stackMarks (M+2) (stackingHeightSourceCount N) k =>
        (⟨J.1.val.val,J.2⟩ : Σ i, Fin (stackingHeightSourceCount N i))) e
    have h3 := stack_marks_separated sep J J' hJ
    change 4/15*d ≤ dist (boundaryCentre (a i j)) (boundaryCentre (a i' j')) at h3
    have h4 := dist_triangle (boundaryCentre (a i j)) X (boundaryCentre (a i' j'))
    rw [dist_comm (boundaryCentre (a i j)) X,dist_eq_norm X,dist_eq_norm X] at h4
    linarith
  have main (i : ℕ) (hi : 0 < i ∧ i < M+2) (j) (i' : ℕ) (hi' : 0 < i' ∧ i' < M+2) (j')
      (hii : i ≤ i') (hne : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount N i)) ≠ ⟨i',j'⟩) :
      Disjoint ((D i j).patch ρ (a i j) (o i j) (p i j))
        ((D i' j').patch ρ (a i' j') (o i' j') (p i' j')) := by
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨n1,H1,_⟩ := (miss w z hz sep data i hi j _
      (heights i (Finset.mem_Ioo.mpr hi) j)).1 X hX
    obtain ⟨n2,H2,_⟩ := (miss w z hz sep data i' hi' j' _
      (heights i' (Finset.mem_Ioo.mpr hi') j')).1 X hX'
    rcases Nat.lt_or_ge i' (i+2) with hc|hc
    · rcases Nat.lt_or_ge i i' with h1|h1
      · exact near (k := i') hi hi' (Or.inl (by omega)) (Or.inr rfl) hne n1 n2
      · exact near (k := i') hi hi' (Or.inr (by omega)) (Or.inr rfl) hne n1 n2
    have cmp := abs_le.mp (two (a i j) (a i' j') (o i j) (p i j) (o i' j') (p i' j') (16*ρ) X
      (by positivity) (by linarith) (par i hi j).1 (par i hi j).2 (par i' hi' j').1
      (par i' hi' j').2 (by linarith) (by linarith))
    rw [show C₂*(16*ρ)^2 = 256*C₂*τ by rw [mul_pow,hsq]; ring] at cmp
    have m1 := abs_le.mp (stack_mark_levels hq hq1 ht hd hz (by linarith) sep data i hi j).1
    have m2 := abs_le.mp (stack_mark_levels hq hq1 ht hd hz (by linarith) sep data i' hi' j').1
    change _ ≤ o i j - (α i + α (i+1))/2 ∧ o i j - (α i + α (i+1))/2 ≤ _ at m1
    change _ ≤ o i' j' - (α i' + α (i'+1))/2 ∧ o i' j' - (α i' + α (i'+1))/2 ≤ _ at m2
    have e1 : stackingHalfGapHeight α i = (α (i+1) - α i)/2 := rfl
    have e2 : stackingHalfGapHeight α i' = (α (i'+1) - α i')/2 := rfl
    have g := (gap ⟨i,by omega⟩).1
    change T₀*τ < (α (i+1+1) - α (i+1))/2 at g
    have mono := stack_levels_mono (n := N) hn0 (by omega : 1 ≤ i+1+1) (by omega : i+1+1 ≤ i')
      (by omega)
    have H1' := (abs_le.mp H1).2
    have H2' := (abs_le.mp H2).1
    have eT : T₀*τ = A*τ + markError N M d*τ + 256*C₂*τ := by unfold T₀; ring
    linarith
  rintro ⟨⟨i,hi⟩,j⟩ ⟨⟨i',hi'⟩,j'⟩ hne
  have hne' : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount N i)) ≠ ⟨i',j'⟩ := by
    intro e
    apply hne
    obtain ⟨rfl,e⟩ := Sigma.mk.inj_iff.mp e
    rw [eq_of_heq e]
  rcases le_total i i' with hc|hc
  · exact main i (Finset.mem_Ioo.mp hi) j i' (Finset.mem_Ioo.mp hi') j' hc hne'
  · exact (main i' (Finset.mem_Ioo.mp hi') j' i (Finset.mem_Ioo.mp hi) j hc hne'.symm).symm

end SteklovLean.Realization.Finite.BridgeScale
