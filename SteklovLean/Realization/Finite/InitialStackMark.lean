module

public import SteklovLean.Realization.Finite.ArticleStackingEdgeChart
public import SteklovLean.Realization.Finite.InitialStackCompare

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The critical annulus in the recentered frame at a half centre of the stacking

In the frame moved to the midpoint of two adjacent sheets the critical annulus is the graph of a
function `B`. Its chart points and its upward graph normals are the points and the unit normals of the
annulus, at the native coordinates given by the change of the horizontal coordinate.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The frame at a mark of the stacking, moved by the offset `b` and the slope `p`. -/
def cutFrameAt (θ : Real.Angle) (b p : ℝ) : AuxGraph.Frame :=
  (stackFrame θ b p sphereChartXAxis,
    ((stackFrame θ b p).toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient),
    ((stackFrame θ b p).symm.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient))

theorem cutFrameAt_centre (θ : Real.Angle) (b p : ℝ) : AuxGraph.Centre true (cutFrameAt θ b p) where
  left Y := (stackFrame θ b p).symm_apply_apply Y
  right X := (stackFrame θ b p).apply_symm_apply X
  norm Y := (stackFrame θ b p).norm_map Y
  outside := by
    change 1 ≤ ‖stackFrame θ b p sphereChartXAxis‖
    rw [LinearIsometryEquiv.norm_map]; simp [sphereChartXAxis]
  edge _ := rfl

theorem stackFrame_symm (θ : Real.Angle) (b p : ℝ) (X : ExteriorAmbient) :
    (stackFrame θ b p).symm X = articleHalfRecenteringQTranspose b p
      (articleAnnulusInverseFrameLinear (4/5) θ.toReal 0 X) := by
  have h := stackCutFrame_frame θ b p ((stackFrame θ b p).symm X)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- **The annulus in the moved frame.** Over a point `y` of the recentered horizontal plane the chart
point of the graph `B` is the annulus point at the native coordinates `W (X y)` from the mark, and the
upward graph normal is the annulus normal there. -/
theorem stacking_mark {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ (b p : ℝ), |b| < t → |p| < t → ∀ (θ : Real.Angle) (X : Plane → Plane)
      (B : Plane → ℝ) (r : ℝ),
      (∀ z ∈ ball (0:Plane) r, ‖X z‖ < t ∧
        stackMoved b p (markBase W) (fun _ => 0) (X z) = (z,B z)) →
      ∀ y : EPlane, ‖y‖ < r → ‖y‖ < t → |B (planeCoords y)| < t →
        ContDiffAt ℝ 1 X (planeCoords y) → ContDiffAt ℝ 1 B (planeCoords y) →
        let w := W (X (planeCoords y))
        let Bt := fun y : EPlane => B (planeCoords y)
        let Y := AuxGraph.emb y (Bt y)
        AuxGraph.chart true (cutFrameAt θ b p) Y =
            annulusPosition (4/5) (Real.artanh (4/5)+w.1) (θ.toReal+w.2) ∧
          AuxGraph.normal true (cutFrameAt θ b p) Y (AuxGraph.grad Bt y) =
            annulusNormal (Real.artanh (4/5)+w.1) (θ.toReal+w.2) := by
  have c0 : (0:ℝ) < 4/5 := by norm_num
  have c1 : (4/5:ℝ) < 1 := by norm_num
  obtain ⟨C,hC,lip⟩ := normal_lipschitz
  obtain ⟨κ,hκ,shift⟩ := stack_frame_shift
  obtain ⟨sB,B0,_⟩ := markBase_jet hW
  obtain ⟨rs,hrs,small⟩ := Metric.eventually_nhds_iff_ball.mp
    ((sB.continuousAt.abs.eventually_lt_const (show |markBase W 0| < 1/8 by rw [B0]; norm_num)).and
      ((hW.smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)))
  have cd : ContinuousAt (fderiv ℝ sphereChart) (0:ExteriorAmbient) :=
    ((sphereChart_contDiffAt_of_denom_ne (0:ExteriorAmbient) (by simp [sphereChartDenom])).fderiv_right
      (m := 0) (by simp)).continuousAt
  obtain ⟨η,hη,near⟩ := Metric.continuousAt_iff.mp cd (1/4) (by norm_num)
  rw [sphereChart_fderiv_zero] at near
  let t := min (min (min δ rs) (min κ (1/16))) (min (η/2) (1/(32*C)))
  have ht : 0 < t := lt_min (lt_min (lt_min hW.pos hrs) (lt_min hκ (by norm_num)))
    (lt_min (by positivity) (by positivity))
  have t1 : t ≤ δ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : t ≤ rs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : t ≤ κ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : t ≤ 1/16 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have t5 : t ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have t6 : t ≤ 1/(32*C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t,ht,?_⟩
  intro b p hb hp θ X B r hX y hyr hyt hBy sX sBy w Bt Y
  let L₀ := articleAnnulusInverseFrameLinear (4/5) θ.toReal 0
  let L : ExteriorAmbient →L[ℝ] ExteriorAmbient :=
    ((stackFrame θ b p).symm.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient)
  have eL (Z : ExteriorAmbient) : L Z = articleHalfRecenteringQTranspose b p (L₀ Z) :=
    stackFrame_symm θ b p Z
  have nL (Z : ExteriorAmbient) : ‖L Z‖ = ‖Z‖ := (stackFrame θ b p).symm.norm_map Z
  have nL₀ (Z : ExteriorAmbient) : ‖L₀ Z‖ = ‖Z‖ := rimFrame_norm (c := 4/5) θ Z
  have iso (u v : ExteriorAmbient) : inner ℝ (L u) (L v) = inner ℝ u v :=
    (stackFrame θ b p).symm.inner_map_map u v
  have mv (Z : ExteriorAmbient) (hZ : ‖Z‖ ≤ 2) : ‖L Z-L₀ Z‖ ≤ 1/64 := by
    rw [eL]
    exact shift one_pos le_rfl (by linarith) (by linarith) _ (by rw [nL₀]; exact hZ)
  let P := place L 0 (4/5)
  let q0 : Plane := (Real.artanh (4/5),θ.toReal)
  have pcn (y : EPlane) {s : ℝ} (h : ‖y‖ < s) : planeCoords y ∈ ball (0:Plane) s := by
    rw [mem_ball_zero_iff]; exact (planeCoords_norm y).trans_lt h
  have pos (y : EPlane) (hy : ‖y‖ < r) :
      P (q0+W (X (planeCoords y))) = sphereChart (AuxGraph.emb y (Bt y)) := by
    obtain ⟨x1,x2⟩ := hX _ (pcn y hy)
    set x := X (planeCoords y)
    obtain ⟨i₁,i₂,_⟩ := hW.inverse θ.toReal x (by
      rw [mem_closedBall_zero_iff]; exact x1.le.trans t1)
    have rot : nativeBoundaryChartHeight (4/5) θ.toReal (W x) = markBase W x := by
      unfold markBase; rw [nativeBoundaryChartHeight_rotate]
    obtain ⟨g₁,g₂⟩ := graph_point c0 c1 i₂ i₁ rot
    let Z := WithLp.toLp 2 ![x.1,x.2,markBase W x]
    let A := annulusPosition (4/5) (Real.artanh (4/5)+(W x).1) (θ.toReal+(W x).2)
    have eZ : L₀ A = sphereChart Z := by
      have h := sphereChart_rightInverse _ g₁
      rw [g₂] at h
      rw [h]; exact (add_zero _).symm
    have hZ : ‖Z‖ < 1/4 := by
      have e : Z = AuxGraph.emb (planeLift x) (markBase W x) := by
        have h := planeCoords_lift x
        have h0 : (planeLift x) 0 = x.1 := congrArg Prod.fst h
        have h1 : (planeLift x) 1 = x.2 := congrArg Prod.snd h
        ext i
        fin_cases i <;>
          simp [Z,AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical,h0,h1]
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
      linarith [planeLift_norm x,(small x (by rw [mem_ball_zero_iff]; linarith)).1]
    have dZ := sphereChart_distance_xAxis_le_two_norm (Y := Z) (by linarith)
    have nX : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
    have nA : ‖A‖ ≤ 2 := by
      rw [← nL₀,eZ]
      linarith [norm_le_norm_sub_add (sphereChart Z) sphereChartXAxis]
    have dA : ‖L A-sphereChartXAxis‖ ≤ 1 := by
      have h := mv A nA
      rw [eZ] at h
      linarith [norm_sub_le_norm_sub_add_norm_sub (L A) (sphereChart Z) sphereChartXAxis]
    have ne : L A+sphereChartXAxis ≠ 0 := by
      intro h
      have e : L A-sphereChartXAxis = (-2:ℝ) • sphereChartXAxis := by
        rw [eq_neg_of_add_eq_zero_left h]; module
      rw [e,norm_smul,nX] at dA
      norm_num at dA
    have lift : articleVerticalGraphLift (fun x => markBase W x+0) x = Z := by
      ext i
      fin_cases i <;> simp [Z,articleVerticalGraphLift,articleVerticalProductCLM]
    have e : sphereChartInverse (L A) = AuxGraph.emb y (Bt y) := by
      have h : ((sphereChartInverse (L A)).ofLp 0,(sphereChartInverse (L A)).ofLp 1) = planeCoords y ∧
          (sphereChartInverse (L A)).ofLp 2 = B (planeCoords y) := by
        rw [eL,eZ,← lift]
        exact ⟨congrArg Prod.fst x2,congrArg Prod.snd x2⟩
      have h0 := congrArg Prod.fst h.1
      have h1 := congrArg Prod.snd h.1
      have h2 := h.2
      change _ = y 0 at h0
      change _ = y 1 at h1
      ext i
      fin_cases i <;>
        simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical] <;> assumption
    rw [← e,sphereChart_rightInverse _ ne]
    exact add_zero _
  have x1 := (hX _ (pcn y hyr)).1
  have nY : ‖Y‖ < min η 1 := by
    have h : ‖Y‖ ≤ ‖y‖+|Bt y| := by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    change |Bt y| < t at hBy
    exact lt_min (by linarith) (by linarith)
  have dY : 0 < sphereChartDenom Y :=
    sphereChartDenom_pos_of_norm_lt_one _ (nY.trans_le (min_le_right _ _))
  have ortho (q v : Plane) : inner ℝ (L (annulusNormal q.1 q.2)) (fderiv ℝ P q v) = 0 := by
    have sp : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
    have t : fderiv ℝ P q (1,0) = L (annulusTimeVector (4/5) q.1 q.2) := place_time L 0 (4/5) q
    have a : fderiv ℝ P q (0,1) = L (annulusAngleVector (4/5) q.1 q.2) := place_angle L 0 (4/5) q
    rw [sp,map_add,map_smul,map_smul,t,a,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      iso,iso,annulusNormal_inner_time c0 c1,annulusNormal_inner_angle c0 c1]
    ring
  have p₀ : L (annulusPosition (4/5) (Real.artanh (4/5)+w.1) (θ.toReal+w.2)) = sphereChart Y :=
    (add_zero _).symm.trans (pos y hyr)
  have n₀ : L (annulusNormal (Real.artanh (4/5)+w.1) (θ.toReal+w.2)) =
      sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical
        (AuxGraph.grad Bt y) := by
    refine sphereChartGraphNormal_unique Y (AuxGraph.grad Bt y) _ dY ?_ ?_ ?_
    · rw [nL]
      have h := annulusNormal_unit (Real.artanh (4/5)+w.1) (θ.toReal+w.2)
      rw [real_inner_self_eq_norm_sq] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · -- the orientation
      have w1 : ‖w‖ ≤ 4*t := (hW.inverse θ.toReal _ (by
        rw [mem_closedBall_zero_iff]; exact x1.le.trans t1)).2.1.trans (by linarith)
      have T4 : Real.artanh (4/5) ∈ Icc (0:ℝ) 4 := by
        rw [Real.artanh_eq_half_log (by norm_num)]
        have h₁ := Real.log_nonneg (show (1:ℝ) ≤ (1+4/5)/(1-4/5) by norm_num)
        have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < (1+4/5)/(1-4/5) by norm_num)
        norm_num at h₁ h₂ ⊢
        exact ⟨by linarith,by linarith⟩
      have l := lip _ T4 θ.toReal w (by linarith)
      let N := annulusNormal (Real.artanh (4/5)+w.1) (θ.toReal+w.2)
      let a := L N
      let e := sphereChartVertical
      let b' := fderiv ℝ sphereChart Y e
      have nN : ‖N‖ ≤ 2 := by
        have h := annulusNormal_unit (Real.artanh (4/5)+w.1) (θ.toReal+w.2)
        rw [real_inner_self_eq_norm_sq] at h
        rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h]; norm_num
      have ha : ‖a-e‖ ≤ 1/4 := by
        have h : L₀ N-e = L₀ (N-annulusNormal (Real.artanh (4/5)) θ.toReal) := by
          rw [map_sub]; congr 1; exact (frame_normal c0 c1 θ.toReal).symm
        have h' : ‖L₀ N-e‖ ≤ 1/8 := by
          rw [h,nL₀]
          have h₆ : C*t ≤ 1/32 := by
            calc C*t ≤ C*(1/(32*C)) := mul_le_mul_of_nonneg_left t6 hC.le
              _ = 1/32 := by field_simp
          refine l.trans ((mul_le_mul_of_nonneg_left w1 hC.le).trans (by linarith))
        linarith [norm_sub_le_norm_sub_add_norm_sub a (L₀ N) e,mv N nN]
      have ne : ‖e‖ = 1 := sphereChartVertical_norm
      have hb : ‖b'-e‖ ≤ 1/4 := by
        have h := near (x := Y) (by rw [dist_zero_right]; exact nY.trans_le (min_le_left _ _))
        rw [dist_eq_norm] at h
        have := (fderiv ℝ sphereChart Y-ContinuousLinearMap.id ℝ ExteriorAmbient).le_opNorm e
        rw [ne,mul_one] at this
        exact this.trans h.le
      have sp : inner ℝ a b' = 1+inner ℝ e (b'-e)+inner ℝ (a-e) e+inner ℝ (a-e) (b'-e) := by
        have : inner ℝ e e = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,ne]; norm_num
        simp only [inner_sub_left,inner_sub_right,this]; ring
      have i₁ := (abs_le.mp (abs_real_inner_le_norm e (b'-e))).1
      have i₂ := (abs_le.mp (abs_real_inner_le_norm (a-e) e)).1
      have i₃ := (abs_le.mp (abs_real_inner_le_norm (a-e) (b'-e))).1
      rw [ne] at i₁ i₂
      change 0 ≤ inner ℝ a b'
      have i₄ : ‖a-e‖*‖b'-e‖ ≤ 1/4*(1/4) := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      rw [sp]; linarith
    · intro v
      have dB : HasFDerivAt Bt (fderiv ℝ Bt y) y :=
        (DifferentiableAt.comp (g := B) (f := planeCoords) y (sBy.differentiableAt (by norm_num))
          planeCoords.differentiableAt).hasFDerivAt
      have d₁ : HasFDerivAt (fun y => AuxGraph.emb y (Bt y))
          (sphereChartHorizontalInclusion.toContinuousLinearMap+
            (fderiv ℝ Bt y).smulRight sphereChartVertical) y :=
        (sphereChartHorizontalInclusion.toContinuousLinearMap.hasFDerivAt).add (dB.smul_const _)
      have d₂ := ((sphereChart_contDiffAt_of_denom_ne Y dY.ne').differentiableAt
        (by simp)).hasFDerivAt.comp y d₁
      have sW := (small (X (planeCoords y)) (by rw [mem_ball_zero_iff]; linarith)).2
      let WX := fun y : EPlane => W (X (planeCoords y))
      have dWX : DifferentiableAt ℝ WX y :=
        DifferentiableAt.comp (g := W) (f := fun y : EPlane => X (planeCoords y)) y
          (sW.differentiableAt (by norm_num))
          (DifferentiableAt.comp (g := X) (f := planeCoords) y (sX.differentiableAt (by norm_num))
            planeCoords.differentiableAt)
      have d₃ := HasFDerivAt.comp (g := P) (f := fun y : EPlane => q0+WX y) y
        ((place_smooth L 0 (4/5)).differentiable (by simp) (q0+WX y)).hasFDerivAt
        (dWX.hasFDerivAt.const_add q0)
      have ev : (sphereChart ∘ fun y => AuxGraph.emb y (Bt y)) =ᶠ[𝓝 y]
          P ∘ fun y : EPlane => q0+WX y := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyr)] with z hz
        exact (pos z (mem_ball_zero_iff.mp hz)).symm
      have dd := d₂.unique (d₃.congr_of_eventuallyEq ev)
      have h := congrArg (fun T : EPlane →L[ℝ] ExteriorAmbient => T v) dd
      have g : inner ℝ (AuxGraph.grad Bt y) v = fderiv ℝ Bt y v := by
        rw [AuxGraph.grad_spec]; rfl
      rw [g]
      exact (congrArg (inner ℝ _) h).trans (ortho (q0+WX y) _)
  have inv (A Z : ExteriorAmbient) (h : L A = Z) : stackFrame θ b p Z = A := by
    rw [← h]; exact (stackFrame θ b p).apply_symm_apply A
  refine ⟨inv _ _ p₀,?_⟩
  refine Eq.trans ?_ (inv _ _ n₀)
  have hchart : AuxGraph.chart true (cutFrameAt θ b p) =
      fun Y => stackFrame θ b p (sphereChart Y) := by
    ext1 Z; rfl
  have df : HasFDerivAt (AuxGraph.chart true (cutFrameAt θ b p))
      (((stackFrame θ b p).toContinuousLinearEquiv :
        ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ sphereChart Y)) Y := by
    rw [hchart]
    refine ((stackFrame θ b p).toContinuousLinearEquiv.hasFDerivAt).comp Y ?_
    have : DifferentiableAt ℝ sphereChart Y :=
      (sphereChart_contDiffAt_of_denom_ne Y dY.ne').differentiableAt (by simp)
    exact this.hasFDerivAt
  unfold AuxGraph.normal
  rw [df.fderiv]
  rfl

end SteklovLean.Realization.Finite.InitialError
