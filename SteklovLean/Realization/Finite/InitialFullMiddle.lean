module

public import SteklovLean.Realization.Finite.ArticleDoublingGapRegular
public import SteklovLean.Realization.Finite.ArticleFullMiddle
public import SteklovLean.Realization.Finite.ArticleFullSheetRegular
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.ConformalGraphTrace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The middle graph at the full centres of the doubling

At a full centre the middle graph is the graph of the annulus over its tangent plane. In the
coordinates given by the time and angle directions its Hessian is diagonal, and it is minimal.
-/

noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff NNReal RealInnerProductSpace Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesHalfCylinder MazetMendesLocalThickening MazetMendesProfiles
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))

/-- Coordinates in the tangent frame and the unit normal at a point of the annulus. -/
def tangentFrame (c : ℝ) (p : HalfCylinder (Real.artanh c)) : ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![innerSL ℝ (horizontalAxis c p 0),innerSL ℝ (horizontalAxis c p 1),
      innerSL ℝ (annulusGeometricNormal c p)])

theorem tangentFrame_apply (c : ℝ) (p : HalfCylinder (Real.artanh c)) (x : ExteriorAmbient) :
    tangentFrame c p x = WithLp.toLp 2 ![⟪horizontalAxis c p 0,x⟫,⟪horizontalAxis c p 1,x⟫,
      ⟪annulusGeometricNormal c p,x⟫] := by
  ext i
  fin_cases i <;> rfl

include hc hc1 in
theorem normal_axis (i : Fin 2) : ⟪annulusGeometricNormal c p,horizontalAxis c p i⟫ = 0 := by
  have h := height_flat c hc hc1 p
  have e := height_deriv c p (extChartAt (𝓡∂ 2) p p) (annulusCurvatureFrame c p i)
  rw [h] at e
  exact e.symm

include hc hc1 in
theorem tangentFrame_inner (x y : ExteriorAmbient) :
    ⟪tangentFrame c p x,tangentFrame c p y⟫ = ⟪x,y⟫ := by
  let v : Fin 3 → ExteriorAmbient :=
    ![horizontalAxis c p 0,horizontalAxis c p 1,annulusGeometricNormal c p]
  have hn := normal_axis hc hc1 p
  have hn' (i : Fin 2) : ⟪horizontalAxis c p i,annulusGeometricNormal c p⟫ = 0 := by
    rw [real_inner_comm]; exact hn i
  have one {x : ExteriorAmbient} (h : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have n0 : ‖horizontalAxis c p 0‖ = 1 := one (by simpa using axes c hc hc1 p 0 0)
  have n1 : ‖horizontalAxis c p 1‖ = 1 := one (by simpa using axes c hc hc1 p 1 1)
  have n2 : ‖annulusGeometricNormal c p‖ = 1 := one (annulusGeometricNormal_unit c hc p)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v,axes c hc hc1 p,hn,hn',n0,n1,n2]
  let b := (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)
  have hb (i) : b i = v i := by simp [b]
  have h := b.sum_inner_mul_inner x y
  simp only [hb,Fin.sum_univ_three] at h
  rw [← h,tangentFrame_apply,tangentFrame_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,v]
  simp [real_inner_comm,mul_comm]

include hc hc1 in
theorem reading_position (y : Model2) : reading (Real.arccos c) y =
    annulusPosition c (y 0+Real.artanh c) (y 1) := by
  ext i
  fin_cases i <;> simp [reading,MazetMendesParametrization.position,
    MazetMendesParametrization.coordinates,annulusPosition,annulusCoordinates,
    annulusRadius_shift hc hc1,annulusHeight_shift hc hc1]

include hc hc1 in
/-- A point of the annulus in the tangent frame is the point of the graph. -/
theorem tangent_point (y : Model2) : place (tangentFrame c p)
      (-tangentFrame c p (reading (Real.arccos c) (extChartAt (𝓡∂ 2) p p))) c (y 0+Real.artanh c,y 1) =
    WithLp.toLp 2 ![(tangentProjection c p y).1,(tangentProjection c p y).2,height c p y] := by
  unfold place
  rw [← reading_position hc hc1,← sub_eq_add_neg,← map_sub,tangentFrame_apply]
  rfl

include hc hc1 in
/-- The graph over the tangent plane is minimal. -/
theorem full_minimal {B : Plane → ℝ} {G : Plane → Model2} {r : ℝ}
    (hG : ∀ w ∈ ball (0 : Plane) r, ContDiffAt ℝ ∞ G w)
    (hB : ∀ w ∈ ball (0 : Plane) r, B w = height c p (G w) ∧ tangentProjection c p (G w) = w) {z : ℂ}
    (hz : (z.re,z.im) ∈ ball (0 : Plane) r) :
    BridgeTail.graphCurv false (BridgeScale.pull B) z = 0 := by
  let j : ℂ → Plane := fun z => (z.re,z.im)
  have hj : ContDiff ℝ ∞ j := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  have op : IsOpen (j ⁻¹' ball 0 r) := isOpen_ball.preimage hj.continuous
  have gj (y : ℂ) (hy : j y ∈ ball (0 : Plane) r) : ContDiffAt ℝ ∞ (G ∘ j) y :=
    ContDiffAt.comp y (hG _ hy) hj.contDiffAt
  have hf : ContDiffOn ℝ ∞ (BridgeScale.pull B) (j ⁻¹' ball 0 r) := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt (((height_smooth c p).contDiffAt.comp y (gj y hy)).congr_of_eventuallyEq ?_)
    filter_upwards [op.mem_nhds hy] with x hx using (hB _ hx).1
  have coord (i : Fin 2) : ContDiff ℝ ∞ (fun y : Model2 => y i) := by fun_prop
  have hq : ContDiffAt ℝ ∞ (fun y => ((G (j y) 0+Real.artanh c,G (j y) 1) : Plane)) z :=
    (((coord 0).contDiffAt.comp z (gj z hz)).add contDiffAt_const).prodMk
      ((coord 1).contDiffAt.comp z (gj z hz))
  refine graph_minimal_euclidean
    (-tangentFrame c p (reading (Real.arccos c) (extChartAt (𝓡∂ 2) p p))) (tangentFrame_inner hc hc1 p) hc hc1 op hf hz (hq.of_le (by simp)) ?_
  filter_upwards [op.mem_nhds hz] with y hy
  refine Eq.trans ?_ (tangent_point hc hc1 p (G (j y))).symm
  rw [(hB _ hy).2,← (hB _ hy).1]
  rfl

include hc hc1 in
/-- In the frame of the time and angle directions the Hessian is diagonal and trace free. -/
theorem full_hessian {B : Plane → ℝ} {G : Plane → Model2} (hG : ContinuousAt G 0)
    (h0 : G 0 = extChartAt (𝓡∂ 2) p p)
    (hB : ∀ᶠ w in 𝓝 (0 : Plane), B w = height c p (G w) ∧ tangentProjection c p (G w) = w) :
    fderiv ℝ (fderiv ℝ B) 0 =
      BridgeCurvature.middleHessian (-(neckScale c/annulusRadius c p.1^2)) 0 := by
  obtain ⟨g,hg,g0,gr,gl,_⟩ := tangent_inverse c hc hc1 p
  have ev : B =ᶠ[𝓝 0] height c p ∘ g := by
    filter_upwards [hB,(h0 ▸ hG.tendsto).eventually gl] with w h1 h2
    rw [h1.2] at h2
    rw [h1.1,Function.comp_apply,h2]
  have dtp := ((tangentProjection_smooth c p).differentiable (by simp) (extChartAt (𝓡∂ 2) p p)).hasFDerivAt
  have tp0 : tangentProjection c p (extChartAt (𝓡∂ 2) p p) = 0 := by simp [tangentProjection]
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  rw [← tp0] at dg
  have id := (dg.comp _ dtp).unique ((hasFDerivAt_id _).congr_of_eventuallyEq gl)
  rw [tp0] at id
  have fr (i : Fin 2) := DFunLike.congr_fun id (annulusCurvatureFrame c p i)
  simp only [ContinuousLinearMap.comp_apply,projection_frame c hc hc1 p,
    ContinuousLinearMap.id_apply] at fr
  have f0 : fderiv ℝ g 0 (1,0) = annulusCurvatureFrame c p 0 := by simpa using fr 0
  have f1 : fderiv ℝ g 0 (0,1) = annulusCurvatureFrame c p 1 := by simpa using fr 1
  have H (a b : Plane) : fderiv ℝ (fderiv ℝ B) 0 a b = ⟪annulusGeometricNormal c p,
      pointwiseSecondFundamentalFormRaw (annulusC2Immersion c hc hc1) p
        (fderiv ℝ g 0 b) (fderiv ℝ g 0 a)⟫ := by
    rw [(ev.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),
      second_comp ((height_smooth c p).contDiffAt.of_le (by simp)) (hg.of_le (by simp)),g0,
      height_flat c hc hc1 p,zero_apply,add_zero,height_hessian c hc hc1 p]
  have rad : radius (Real.arccos c) (extChartAt (𝓡∂ 2) p p 0) = annulusRadius c p.1 :=
    annulus_radius_extChart c hc hc1 p
  have nn := annulusGeometricNormal_unit c hc p
  have h00 := H (1,0) (1,0)
  have h11 := H (0,1) (0,1)
  have h01 := H (1,0) (0,1)
  have h10 := H (0,1) (1,0)
  rw [f0,annulus_form_frame,annulus_secondFundamental_time,real_inner_smul_right,
    real_inner_smul_right,nn,rad,← neckScale_eq_inherited hc hc1] at h00
  rw [f1,annulus_form_frame,annulus_secondFundamental_angle,real_inner_smul_right,
    real_inner_smul_right,nn,rad,← neckScale_eq_inherited hc hc1] at h11
  rw [f0,f1,annulus_form_frame,annulus_secondFundamental_mixed_reverse,smul_zero,inner_zero_right] at h01
  rw [f0,f1,annulus_form_frame,annulus_secondFundamental_mixed,smul_zero,inner_zero_right] at h10
  have e00 : fderiv ℝ (fderiv ℝ B) 0 (1,0) (1,0) = -(neckScale c/annulusRadius c p.1^2) := by
    rw [h00]; ring
  have e11 : fderiv ℝ (fderiv ℝ B) 0 (0,1) (0,1) = neckScale c/annulusRadius c p.1^2 := by
    rw [h11]; ring
  ext <;> simp [BridgeCurvature.middleHessian,e00,e11,h01,h10]

theorem increment_smooth : ContDiff ℝ ∞ increment := by
  unfold increment
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun j => ?_)
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd

/-- **The middle graph at a full centre of the doubling.** The constants are uniform for all
points in the strip which contains the centres; the chart of the annulus at the point is
`x₀ + increment z`. -/
theorem doubling_full_middle {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε r₀ K : ℝ, 0 < ε ∧ 0 < r₀ ∧ 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ p : HalfCylinder (Real.artanh c), |(p.1 : ℝ)-realizationCriticalHeight d| ≤ 1 →
        let G := fun z : Plane => extChartAt (𝓡∂ 2) p p + increment z
        ∃ B : Plane → ℝ, Continuous B ∧
          (∀ w ∈ ball (0 : Plane) r₀, ∃ z ∈ ball (0 : Plane) ε,
            tangentProjection c p (G z) = w ∧ height c p (G z) = B w) ∧
          (∀ z ∈ ball (0 : Plane) ε, tangentProjection c p (G z) ∈ ball (0 : Plane) r₀ →
            B (tangentProjection c p (G z)) = height c p (G z)) ∧
          BridgeTail.MiddleGraph false α K r₀ (-(neckScale c/annulusRadius c p.1^2)) 0 0 B := by
  obtain ⟨η,C,hη,hC,phys⟩ := fullMiddle_physical ha ha1
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,chart⟩ := cylinder_tangent_chart_unique
  let r := min (min (η/2) (δ₁/32)) (min (δ₂/16) (1/32))
  have hr : 0 < r := by unfold r; positivity
  have r1 : r ≤ η/2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ δ₁/32 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ δ₂/16 := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : r ≤ 1/32 := (min_le_right _ _).trans (min_le_right _ _)
  have hcont : Continuous (fun d => neckScale (realizationCriticalParameter d)) := by
    unfold neckScale realizationCriticalParameter
    fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ⟨δ₁,r,(r⁻¹)^(6+1)*(9*C*r^2),h₁,hr,by positivity,?_⟩
  filter_upwards [high_centres hη,small_inverse_radius hη,hlim.eventually (Metric.ball_mem_nhds _ hη),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hh hi hnear hd hd1
  intro c p hp G
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,hd1⟩
  obtain ⟨hu,hb,hL⟩ := hh p.1 hp
  let L := annulusRadius c p.1
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  let N := physicalRadiusNormalizedCoordinates p.1
  obtain ⟨Q,Q0,B0,dB,hq⟩ := phys c hc.1 hc.2 p hnear hb (hi _ hp)
  obtain ⟨hg,hm,hnorm⟩ := hq r hr (by linarith)
  have tpN (z : Plane) : tangentProjection c p (G z) = L • N z := by
    unfold G
    rw [projection_formula c hc.1 hc.2 p,normalized_eq_physical]
  have rL : r/L ≤ r := div_le_self hr.le hL
  -- the parameter of a point of the ball
  have src (w : Plane) (hw : w ∈ ball (0:Plane) (3*r)) :
      Q w ∈ ball (0:Plane) δ₁ ∧ N (Q w) = L⁻¹ • w := by
    obtain ⟨t1,t2,_⟩ := hg w hw
    rw [mem_ball_zero_iff] at hw
    have hm : L⁻¹ • w ∈ ball (0:Plane) (16*(r/L)/4) := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0),
        inv_mul_lt_iff₀ hL0]
      have : L*(16*(r/L)/4) = 4*r := by field_simp; ring
      rw [this]
      linarith
    obtain ⟨q,⟨h1,h2,_,_⟩,_⟩ := chart c hc.1 hc.2 p (16*(r/L))
      (mul_pos (by norm_num) (div_pos hr hL0)) (by linarith) (by
        have : Real.artanh c + 1 < (p.1 : ℝ) := hu
        linarith) _ hm
    rw [h2,← t2] at h1
    refine ⟨by rw [mem_ball_zero_iff]; linarith,?_⟩
    have h : L • N (Q w) = w := (tpN (Q w)).symm.trans t1
    exact (inv_smul_smul₀ hL0.ne' _).symm.trans (congrArg (L⁻¹ • ·) h)
  have uniq (z z' : Plane) (hz : z ∈ ball (0:Plane) δ₁) (hz' : z' ∈ ball (0:Plane) δ₁)
      (e : N z = N z') : z = z' := by
    rw [mem_ball_zero_iff] at hz hz'
    have h := near p.1 z z' hz.le hz'.le
    change ‖N z-N z'-(z-z')‖ ≤ _ at h
    rw [e,sub_self,zero_sub,norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-z')]))
  have smN : ContDiff ℝ ∞ N := physicalRadiusNormalizedCoordinates_contDiff p.1
  have lip : LipschitzOnWith (1/2 : ℝ≥0) (fun w => (1:ℝ)⁻¹ • N w-w) (ball 0 δ₁) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw z hz
    rw [mem_ball_zero_iff] at hw hz
    have h := near p.1 w z hw.le hz.le
    rw [dist_eq_norm,dist_eq_norm]
    have e : (1:ℝ)⁻¹ • N w - w - ((1:ℝ)⁻¹ • N z - z) = N w - N z - (w-z) := by
      rw [inv_one,one_smul,one_smul]
      abel
    rw [e]
    refine h.trans ?_
    norm_num
    linarith [norm_nonneg (w-z)]
  have hQ (x : Plane) (hx : x ∈ ball (0:Plane) (3*r)) : ContDiffAt ℝ ∞ Q x := by
    obtain ⟨m1,e1⟩ := src x hx
    obtain ⟨Ψ,hΨ,_,un⟩ := near_identity_inverse (H := N) one_pos lip
      (fun w _ => ((contDiffAt_const (c := (1:ℝ)⁻¹)).smul smN.contDiffAt).sub contDiffAt_id) m1
    rw [e1] at hΨ un
    have scale : ContDiff ℝ ∞ (fun y : Plane => L⁻¹ • y) := contDiff_id.const_smul L⁻¹
    refine (ContDiffAt.comp (g := Ψ) (f := fun y : Plane => L⁻¹ • y) x hΨ
      scale.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [scale.continuous.continuousAt.eventually un,isOpen_ball.mem_nhds hx] with y y1 y2
    exact y1 (Q y) (src y y2).1 (src y y2).2
  have hGQ (x : Plane) (hx : x ∈ ball (0:Plane) (3*r)) : ContDiffAt ℝ ∞ (fun w => G (Q w)) x :=
    contDiffAt_const.add (increment_smooth.contDiffAt.comp x (hQ x hx))
  obtain ⟨B,cB,eB,dB',mB,nB,_⟩ := fullMiddle_extension hr hm hnorm
  have s1 : ball (0:Plane) r ⊆ ball 0 (3*r) := ball_subset_ball (by linarith)
  have s2 : ball (0:Plane) r ⊆ closedBall 0 (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have val (w : Plane) (hw : w ∈ ball (0:Plane) r) :
      B w = height c p (G (Q w)) ∧ tangentProjection c p (G (Q w)) = w :=
    ⟨(eB (s2 hw)).symm,(hg w (s1 hw)).1⟩
  have b0 : (0:Plane) ∈ ball (0:Plane) r := mem_ball_self hr
  have G0 : G (Q 0) = extChartAt (𝓡∂ 2) p p := by
    rw [Q0]
    change _ + increment 0 = _
    have : increment 0 = 0 := by ext i; fin_cases i <;> rfl
    rw [this,add_zero]
  have mini (z : ℂ) (hz : (z.re,z.im) ∈ ball (0:Plane) r) :
      BridgeTail.graphCurv false (BridgeScale.pull B) z = 0 :=
    full_minimal hc.1 hc.2 p (fun w hw => hGQ w (s1 hw)) val hz
  have hess := full_hessian hc.1 hc.2 p (hGQ 0 (s1 b0)).continuousAt G0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds b0) val)
  refine ⟨B,cB,fun w hw => ⟨Q w,(src w (s1 hw)).1,(val w hw).2,(val w hw).1.symm⟩,?_,?_⟩
  · intro z hz hw
    set w := tangentProjection c p (G z) with ew
    have e : Q w = z := by
      apply uniq _ _ (src w (s1 hw)).1 hz
      rw [(src w (s1 hw)).2,ew,tpN,inv_smul_smul₀ hL0.ne']
    rw [(val w hw).1,e]
  have sup (z : ℂ) : ‖((z.re,z.im) : Plane)‖ ≤ ‖z‖ :=
    max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  refine ⟨fun x hx => ?_,mB.change_radius one_pos,?_,(val 0 b0).1.trans ?_,dB'.trans dB,hess,?_,?_⟩
  · refine (((height_smooth c p).contDiffAt.comp x (hGQ x (s1 hx))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (val y hy).1
  · refine (scaledHolderNorm_radius_le mB one_pos (Λ := r⁻¹) ((one_le_inv₀ hr).mpr (by linarith))
      (inv_mul_cancel₀ hr.ne').ge).trans ?_
    exact mul_le_mul_of_nonneg_left nB (by positivity)
  · exact B0
  · rw [mini 0 (by simpa using hr),abs_zero]
  · intro R hR hRr
    have z0 (x : ℂ) (hx : x ∈ BridgeTail.ringP false R) :
        BridgeTail.graphCurv false (BridgeScale.pull B) x = 0 := by
      apply mini
      rw [mem_ball_zero_iff]
      linarith [sup x,hx.2.1]
    intro x hx
    refine ⟨by simp [z0 x hx],fun y hy => by simp [z0 x hx,z0 y hy]⟩

end SteklovLean.Realization.Finite.InitialError
