module

public import SteklovLean.Realization.Finite.ArticleBridgeNormalPieces
public import SteklovLean.Realization.Finite.ArticleForcedFullCollar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outgoing tails of a full bridge are regular graphs over the interpolation annulus,
and the normal of the core is the upward or the downward normal of these graphs. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

/-- The graph of a height over the plane. -/
def flatGraph (h : ℝ × ℝ → ℝ) : ℝ × ℝ → ExteriorAmbient := articlePregluingVerticalGraphPoint h

theorem flatGraph_regular {G : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hg : ContDiffAt ℝ 6 G x) :
    ContDiffAt ℝ 6 (flatGraph G) x ∧ Function.Injective (fderiv ℝ (flatGraph G) x) := by
  have H : ContDiffAt ℝ 6 (flatGraph G) x := by
    unfold flatGraph articlePregluingVerticalGraphPoint
    fun_prop
  refine ⟨H,?_⟩
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).prod
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3))
  have E : L ∘ flatGraph G = id := by
    funext p
    exact Prod.ext (articlePregluingVerticalGraphPoint_coord0 G p)
      (articlePregluingVerticalGraphPoint_coord1 G p)
  have D := L.hasFDerivAt.comp x (H.differentiableAt (by norm_num)).hasFDerivAt
  rw [E] at D
  have h := D.unique (hasFDerivAt_id x)
  intro v w e
  have eq : (L.comp (fderiv ℝ (flatGraph G) x)) v = (L.comp (fderiv ℝ (flatGraph G) x)) w :=
    congrArg L e
  rw [h] at eq
  exact eq

theorem flatGraph_injective (h : ℝ × ℝ → ℝ) : Function.Injective (flatGraph h) := by
  intro x y e
  simpa only [flatGraph,articlePregluingVerticalGraphProjection_point] using
    congrArg articlePregluingVerticalGraphProjection e

theorem fullAnnulus_uniqueDiff {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (fullAnnulus ρ) := by
  have half : halfCollar ρ ⊆ fullAnnulus ρ := fun x hx => ⟨hx.2.1,hx.2.2⟩
  have hu := halfCollar_uniqueDiff hρ
  intro x hx
  rcases le_total 0 x.1 with h | h
  · exact (hu x ⟨h,hx.1,hx.2⟩).mono half
  · let N := ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)
    have h1 : UniqueDiffOn ℝ (N '' halfCollar ρ) := N.uniqueDiffOn_image hu
    have sq (y : Plane) : articlePregluingRadiusSq (-y) = articlePregluingRadiusSq y := by
      simp [articlePregluingRadiusSq]
    refine (h1 x ⟨-x,⟨?_,?_,?_⟩,neg_neg x⟩).mono ?_
    · change 0 ≤ -x.1
      linarith
    · rw [sq]
      exact hx.1
    · rw [sq]
      exact hx.2
    · rintro _ ⟨y,hy,rfl⟩
      change articlePregluingRadiusSq (-y) ∈ Icc (ρ^2) ((4*ρ)^2)
      rw [sq]
      exact ⟨hy.2.1,hy.2.2⟩

/-- Horizontal part of the lifted full bridge. -/
def fullHorizontal (χ : ℝ → ℝ) (a k b c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (forcedRadius false χ a k b c p.2 p.1 * Real.cos p.2,
    forcedRadius false χ a k b c p.2 p.1 * Real.sin p.2)

theorem flatGraph_fullLift {χ : ℝ → ℝ} {a k b c : ℝ} {B : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : G (fullHorizontal χ a k b c p) = fullLift χ a k b c B p 2) :
    flatGraph G (fullHorizontal χ a k b c p) = fullLift χ a k b c B p := by
  obtain ⟨h0,h1⟩ := full_horizontal χ a k b c B p
  ext i
  fin_cases i
  · exact (articlePregluingVerticalGraphPoint_coord0 G _).trans h0.symm
  · exact (articlePregluingVerticalGraphPoint_coord1 G _).trans h1.symm
  · exact (articlePregluingVerticalGraphPoint_coord2 G _).trans h

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c R α ρ d s φ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24)

include hc he hs hn hm ha hk hb in
theorem forcedRadius_signed_deriv (hd : |d| = 1) (ht : 1 < d*s) :
    0 < d * deriv (forcedRadius false χ a k b c φ) s := by
  have dd : d*d = 1 := by nlinarith [sq_abs d]
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  have e : forcedRadius false χ a k b c φ = fun t => forcedRadius false χ a (d*k) b c φ (d*t) := by
    funext t
    have := forced_reflect he false a k b c φ (d*t) d hd
    rwa [← mul_assoc,dd,one_mul] at this
  have lo := forced_deriv_lower (half := false) (φ := φ) hc he hs hn hm ha hk' hb (by simp) ht.le
  have hp := Real.sinh_pos_iff.mpr (show 0 < d*s by linarith)
  have pos : 0 < deriv (forcedRadius false χ a (d*k) b c φ) (d*s) :=
    lt_of_lt_of_le (by positivity) lo
  have hf : DifferentiableAt ℝ (forcedRadius false χ a (d*k) b c φ) (d*s) :=
    differentiableAt_of_deriv_ne_zero pos.ne'
  have h1 : HasDerivAt (fun t => d*t) d s := by simpa using (hasDerivAt_id s).const_mul d
  have h2 := HasDerivAt.comp s hf.hasDerivAt h1
  have h3 : deriv (forcedRadius false χ a k b c φ) s =
      deriv (forcedRadius false χ a (d*k) b c φ) (d*s) * d := by
    rw [e]
    exact h2.deriv
  rw [h3,mul_comm _ d,← mul_assoc,dd,one_mul]
  exact pos

include hc he hs hn hm ha hk hb in
/-- The horizontal map of a tail has a derivative of the sign of the tail. -/
theorem fullHorizontal_det (hd : |d| = 1) (ht : 1 < d*s) :
    ContDiff ℝ ∞ (fullHorizontal χ a k b c) ∧
      0 < d * planeDet (fderiv ℝ (fullHorizontal χ a k b c) (s,φ)) := by
  let r := fun p : ℝ × ℝ => forcedRadius false χ a k b c p.2 p.1
  have hr : ContDiff ℝ ∞ r := forced_radius_smooth hc false a k b c
  have sm : ContDiff ℝ ∞ (fullHorizontal χ a k b c) :=
    (hr.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (hr.mul (Real.contDiff_sin.comp contDiff_snd))
  refine ⟨sm,?_⟩
  have hdr : DifferentiableAt ℝ r (s,φ) := hr.contDiffAt.differentiableAt (by simp)
  have hpart : 0 < d*(fderiv ℝ r (s,φ)) (1,0) := by
    have hline : HasDerivAt (fun u => (u,φ)) ((1,0) : ℝ × ℝ) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s φ)
    have H : HasDerivAt (r ∘ fun u => (u,φ)) ((fderiv ℝ r (s,φ)) (1,0)) s :=
      HasFDerivAt.comp_hasDerivAt s (l := r) (f := fun u => (u,φ)) hdr.hasFDerivAt hline
    rw [← H.deriv]
    exact forcedRadius_signed_deriv hc he hs hn hm ha hk hb hd ht
  have hpos : 0 < r (s,φ) := by
    change 0 < forcedRadius false χ a k b c φ s
    linarith [(abs_le.mp (full_deviation hc he hs hn hm ha hk hb s φ)).1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,φ) :=
    hasFDerivAt_snd
  have H : HasFDerivAt (fullHorizontal χ a k b c)
      ((r (s,φ) • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.cos φ • fderiv ℝ r (s,φ)).prod
        (r (s,φ) • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin φ • fderiv ℝ r (s,φ)))
      (s,φ) :=
    (hdr.hasFDerivAt.mul h2.cos).prodMk (hdr.hasFDerivAt.mul h2.sin)
  rw [H.fderiv]
  have := Real.sin_sq_add_cos_sq φ
  have e : planeDet ((r (s,φ) • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
      Real.cos φ • fderiv ℝ r (s,φ)).prod
        (r (s,φ) • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin φ • fderiv ℝ r (s,φ))) =
      r (s,φ) * (fderiv ℝ r (s,φ)) (1,0) := by
    simp [planeDet]
    linear_combination (r (s,φ) * (fderiv ℝ r (s,φ)) (1,0)) * this
  rw [e,mul_left_comm]
  positivity

/-- A smooth plane map with nonzero determinant has a smooth local inverse. -/
theorem planeDet_inverse {H : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {n : WithTop ℕ∞}
    (hH : ContDiffAt ℝ n H p) (h : planeDet (fderiv ℝ H p) ≠ 0) (hn : n ≠ 0 := by simp) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ n g (H p) ∧ g (H p) = p ∧
      (∀ᶠ q in 𝓝 p, g (H q) = q) ∧ ∀ᶠ y in 𝓝 (H p), H (g y) = y := by
  let D := fderiv ℝ H p
  have hi : Function.Injective D.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hv' : v.1 • D (1,0) + v.2 • D (0,1) = 0 := by
      rw [← map_smul,← map_smul,← map_add]
      simpa using hv
    have e1 := congrArg Prod.fst hv'
    have e2 := congrArg Prod.snd hv'
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,
      Prod.snd_zero] at e1 e2
    have z1 : v.1 * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D (0,1)).2 * e1 - (D (0,1)).1 * e2
    have z2 : v.2 * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D (1,0)).1 * e2 - (D (1,0)).2 * e1
    exact Prod.ext ((mul_eq_zero.mp z1).resolve_right h) ((mul_eq_zero.mp z2).resolve_right h)
  let i := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hD : HasFDerivAt H (i : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    (hH.differentiableAt hn).hasFDerivAt
  have st := hH.hasStrictFDerivAt' hD hn
  exact ⟨st.localInverse H i p,hH.to_localInverse hD hn,st.localInverse_apply_image,
    st.eventually_left_inverse,st.eventually_right_inverse⟩

/-- Lifted coordinates of a tail at a point of the annulus. -/
def fullTailPoint (χ : ℝ → ℝ) (a k b c d : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fullCut χ a k b c d (√(articlePregluingRadiusSq x)) (fullAngle x),(fullAngle x).toReal)

variable (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hmatch : R = 5/2*ρ) (hr : a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1)

include hc he hs hn hm ha hk hb hB hmatch hr hd in
/-- Near a point of the annulus a tail is the graph of a regular function. -/
theorem fullTail_extension {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ)
    (hu : articlePregluingRadiusSq x ≤ (2*ρ)^2) :
    let q := fullTailPoint χ a k b c d x
    ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G x ∧
      fullTailHeight χ a k b c d B =ᶠ[𝓝[fullAnnulus ρ] x] G ∧
      1 < d*q.1 ∧ forcedRadius false χ a k b c q.2 q.1 = √(articlePregluingRadiusSq x) ∧
      fullHorizontal χ a k b c q = x ∧
      ∀ᶠ p in 𝓝 q, flatGraph G (fullHorizontal χ a k b c p) = fullLift χ a k b c B p := by
  intro q
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have rad (y : Plane) (hy : y ∈ fullAnnulus ρ) : ρ ≤ √(articlePregluingRadiusSq y) :=
    Real.le_sqrt_of_sq_le hy.1
  obtain ⟨q1,q2,_⟩ := fullCut_spec hc he hs hn hm ha hk hb (hr.trans (rad x hx)) hd (fullAngle x)
  change 1 < d*q.1 at q1
  have q2' : forcedRadius false χ a k b c q.2 q.1 = √(articlePregluingRadiusSq x) := by
    rw [← fullRadius_coe]
    change fullRadius χ a k b c (q.1,((fullAngle x).toReal : Real.Angle)) = _
    rw [Real.Angle.coe_toReal]
    exact q2
  have hq : fullHorizontal χ a k b c q = x := by
    unfold fullHorizontal
    rw [q2']
    have := fullRay_angle x
    unfold fullRay at this
    rw [← Real.Angle.coe_toReal (fullAngle x),Real.Angle.cos_coe,Real.Angle.sin_coe] at this
    exact this
  obtain ⟨sm,det⟩ := fullHorizontal_det (φ := q.2) hc he hs hn hm ha hk hb hd q1
  obtain ⟨g,hg,g0,gl,gr⟩ := planeDet_inverse (n := 6) (p := q) (sm.contDiffAt.of_le (by simp))
    (fun h => by
      change 0 < d * planeDet (fderiv ℝ (fullHorizontal χ a k b c) q) at det
      rw [h,mul_zero] at det
      exact lt_irrefl _ det)
  rw [hq] at hg g0 gr
  have hw : a*Real.cosh q.1 < R := by
    have h1 := (abs_le.mp (full_deviation hc he hs hn hm ha hk hb q.1 q.2)).1
    rw [q2'] at h1
    have h2 : √(articlePregluingRadiusSq x) ≤ 2*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hu⟩
    have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
    linarith
  have hF : ContDiffAt ℝ 6 (fullLift χ a k b c B) (g x) := by
    rw [g0]
    exact fullLift_regular hc ha B hB hw k b c q.2
  let G := fun y => fullLift χ a k b c B (g y) 2
  have hG : ContDiffAt ℝ 6 G x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x
      (hF.comp x hg)
  refine ⟨G,hG,?_,q1,q2',hq,?_⟩
  · have near : ∀ᶠ y in 𝓝 x, 1 < d*(g y).1 := by
      have hcg : ContinuousAt (fun y => d*(g y).1) x :=
        continuousAt_const.mul (continuous_fst.continuousAt.comp hg.continuousAt)
      refine hcg.eventually_const_lt ?_
      change 1 < d*(g x).1
      rw [g0]
      exact q1
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,gr.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y y1 y2 hy
    let r := forcedRadius false χ a k b c (g y).2 (g y).1
    have hrp : 0 < r := by
      linarith [(abs_le.mp (full_deviation hc he hs hn hm ha hk hb (g y).1 (g y).2)).1,
        mul_le_mul_of_nonneg_left (Real.one_le_cosh (g y).1) ha.le]
    have ey : fullRay r ((g y).2 : Real.Angle) = y := by
      unfold fullRay
      rw [Real.Angle.cos_coe,Real.Angle.sin_coe]
      exact y2
    have e1 : √(articlePregluingRadiusSq y) = r := by
      rw [← ey,fullRay_square,Real.sqrt_sq hrp.le]
    have e2 : fullAngle y = ((g y).2 : Real.Angle) := by
      rw [← ey,fullAngle_ray hrp]
      rw [ey]
    have e3 := (fullCut_spec hc he hs hn hm ha hk hb (hr.trans (rad y hy)) hd (fullAngle y)).2.2
      (g y).1 (by linarith) (by rw [e2,fullRadius_coe,e1])
    change fullPoint χ a k b c B (_,_) 2 = fullPoint χ a k b c B ((g y).1,((g y).2 : Real.Angle)) 2
    rw [← e3,e2]
  · filter_upwards [gl] with p hp
    apply flatGraph_fullLift
    change fullLift χ a k b c B (g (fullHorizontal χ a k b c p)) 2 = _
    rw [hp]

/-- A height which is regular up to the edges of the annulus. -/
def annularRegular (ρ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ fullAnnulus ρ, ∃ H, ContDiffAt ℝ 6 H x ∧ h =ᶠ[𝓝[fullAnnulus ρ] x] H

private theorem blend_reg {u v : ℝ} {g h : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ 6 g x) (hh : ContDiffAt ℝ 6 h x) :
    ContDiffAt ℝ 6 (articlePregluingGraphBlend u v g h) x := by
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight u v) x :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  exact (hw.mul hg).add ((contDiffAt_const.sub hw).mul hh)

include hc he hs hn hm ha hk hb hB hmatch hr hd in
/-- The interpolated height of a collar is regular. -/
theorem fullCollar_regular {plateau outer : ℝ × ℝ → ℝ} (hpl : annularRegular ρ plateau)
    (ho : annularRegular ρ outer) :
    annularRegular ρ (articlePregluingThreeStageInterpolation ρ (fullTailHeight χ a k b c d B)
      plateau outer) := by
  intro x hx
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  obtain ⟨P,hP,eP⟩ := hpl x hx
  obtain ⟨O,hO,eO⟩ := ho x hx
  have hout : ContDiffAt ℝ 6 (articlePregluingOuterInterpolation ρ P O) x := blend_reg hP hO
  rcases le_or_gt (articlePregluingRadiusSq x) ((2*ρ)^2) with h | h
  · obtain ⟨G,hG,eG,_⟩ := fullTail_extension hc he hs hn hm ha hk hb B hB hmatch hr hd hx h
    refine ⟨articlePregluingThreeStageInterpolation ρ G P O,blend_reg hG hout,?_⟩
    filter_upwards [eG,eP,eO] with y e1 e2 e3
    simp only [articlePregluingThreeStageInterpolation,articlePregluingOuterInterpolation,
      articlePregluingGraphBlend,e1,e2,e3]
  · refine ⟨_,hout,?_⟩
    filter_upwards [eP,eO,(radiusSq_continuous.continuousAt.eventually_const_lt h).filter_mono
      nhdsWithin_le_nhds] with y e2 e3 e4
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ e4.le]
    simp only [articlePregluingOuterInterpolation,articlePregluingGraphBlend,e2,e3]

/-- The upward normal of a graph over the annulus. -/
def flatNormal (ρ : ℝ) (h : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ExteriorAmbient :=
  unitCross (fderivWithin ℝ (flatGraph h) (fullAnnulus ρ) x)

/-- First order contact determines the normal of a graph over the annulus. -/
theorem flatNormal_contact {ρ : ℝ} (hρ : 0 < ρ) {h G : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ)
    (hG : ContDiffAt ℝ 6 G x) (e : h x = G x)
    (contact : (fun y => h y - G y) =o[𝓝[fullAnnulus ρ] x] fun y => y-x) :
    flatGraph h x = flatGraph G x ∧ flatNormal ρ h x = unitCross (fderiv ℝ (flatGraph G) x) := by
  have ev : flatGraph h x = flatGraph G x := by
    unfold flatGraph articlePregluingVerticalGraphPoint
    rw [e]
  have h1 : (fun y => flatGraph h y - flatGraph G y) =o[𝓝[fullAnnulus ρ] x] fun y => y-x := by
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO contact
    change ‖articlePregluingVerticalGraphPoint h y - articlePregluingVerticalGraphPoint G y‖ ≤ _
    rw [graphPoint_sub,norm_smul]
    simp
  have DG := ((flatGraph_regular hG).1.differentiableAt (by norm_num)).hasFDerivAt
  have DW : HasFDerivWithinAt (flatGraph h) (fderiv ℝ (flatGraph G) x) (fullAnnulus ρ) x := by
    have h4 := DG.hasFDerivWithinAt (s := fullAnnulus ρ)
    refine HasFDerivWithinAt.of_isLittleO ((h1.add h4.isLittleO).congr_left fun y => ?_)
    rw [ev]
    abel
  refine ⟨ev,?_⟩
  unfold flatNormal
  rw [DW.fderivWithin (fullAnnulus_uniqueDiff hρ x hx)]

/-- The continuous normal of a regular graph over the annulus. -/
theorem flat_unitNormal {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ × ℝ → ℝ} (reg : annularRegular ρ h) :
    IsClosed (flatGraph h '' fullAnnulus ρ) ∧
    ∃ ν, unitNormalOn (flatGraph h '' fullAnnulus ρ) ν ∧
      ∀ x ∈ fullAnnulus ρ, ν (flatGraph h x) = flatNormal ρ h x := by
  let K := fullAnnulus ρ
  have un := fullAnnulus_uniqueDiff hρ
  have ext (x) (hx : x ∈ K) : ∃ E : Plane → ExteriorAmbient, ContDiffAt ℝ 6 E x ∧
      Function.Injective (fderiv ℝ E x) ∧ flatGraph h =ᶠ[𝓝[K] x] E := by
    obtain ⟨H,hH,eH⟩ := reg x hx
    obtain ⟨h1,h2⟩ := flatGraph_regular hH
    refine ⟨_,h1,h2,?_⟩
    filter_upwards [eH] with y e
    unfold flatGraph articlePregluingVerticalGraphPoint
    rw [e]
  have cd : ContDiffOn ℝ 6 (flatGraph h) K := by
    intro x hx
    obtain ⟨E,hE,_,eq⟩ := ext x hx
    exact hE.contDiffWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin hx)
  have comp : IsCompact K := by
    refine (isCompact_closedBall (0:Plane) (4*ρ)).of_isClosed_subset
      (isClosed_Icc.preimage radiusSq_continuous) ?_
    intro x hx
    have h1 := hx.2
    unfold articlePregluingRadiusSq at h1
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) (by positivity))
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) (by positivity))
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  have em : IsEmbedding (K.domRestrict (flatGraph h)) :=
    ((continuousOn_iff_continuous_domRestrict.mp cd.continuousOn).isClosedEmbedding
      (injOn_iff_injective.mp (flatGraph_injective h).injOn)).isEmbedding
  exact ⟨(comp.image_of_continuousOn cd.continuousOn).isClosed,
    unitNormalOn_image (K := K) (f := flatGraph h) em
      (fun x hx => ((cd x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt)
      (fun x hx => by
        obtain ⟨E,hE,inj,eq⟩ := ext x hx
        have h1 : fderivWithin ℝ (flatGraph h) K x = fderiv ℝ E x := by
          rw [eq.fderivWithin_eq (eq.self_of_nhdsWithin hx)]
          exact fderivWithin_eq_fderiv (un x hx) (hE.differentiableAt (by norm_num))
        rw [h1]
        exact inj)
      (cd.continuousOn_fderivWithin un (by norm_num))⟩

include hc he hs hn hm ha hk hb hB hmatch hr hd in
/-- At the seam the normal of the core is `d` times the upward normal of the collar. -/
theorem fullSeam_unitCross {plateau outer : ℝ × ℝ → ℝ} (hpl : annularRegular ρ plateau)
    {x : ℝ × ℝ} (hcut : articlePregluingRadiusSq x = ρ^2) :
    let h := articlePregluingThreeStageInterpolation ρ (fullTailHeight χ a k b c d B) plateau outer
    let q := fullTailPoint χ a k b c d x
    flatGraph h x = fullLift χ a k b c B q ∧ (q.1,(q.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ ∧
      unitCross (fderiv ℝ (fullLift χ a k b c B) q) = d • flatNormal ρ h x := by
  intro h q
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hx : x ∈ fullAnnulus ρ := by
    refine ⟨hcut.ge,?_⟩
    rw [hcut]
    nlinarith
  obtain ⟨G,hG,eG,q1,q2,q3,q4⟩ := fullTail_extension hc he hs hn hm ha hk hb B hB hmatch hr hd hx
    (by rw [hcut]; nlinarith)
  change 1 < d*q.1 at q1
  change fullHorizontal χ a k b c q = x at q3
  change forcedRadius false χ a k b c q.2 q.1 = _ at q2
  obtain ⟨P,hP,eP⟩ := hpl x hx
  have pc : ContinuousWithinAt plateau (fullAnnulus ρ) x :=
    hP.continuousAt.continuousWithinAt.congr_of_eventuallyEq eP (eP.self_of_nhdsWithin hx)
  have t0 := eG.self_of_nhdsWithin hx
  have tc : ContinuousWithinAt (fullTailHeight χ a k b c d B) (fullAnnulus ρ) x :=
    hG.continuousAt.continuousWithinAt.congr_of_eventuallyEq eG t0
  obtain ⟨h0,h1⟩ := collar_inner_contact (outer := outer) hρ hcut (pc.isBigO_one ℝ) (tc.isBigO_one ℝ)
  have h2 : (fun y => h y - G y) =o[𝓝[fullAnnulus ρ] x] fun y => y-x :=
    h1.congr' (eG.mono fun y hy => by change h y - _ = _; rw [hy]) EventuallyEq.rfl
  obtain ⟨c1,c2⟩ := flatNormal_contact hρ hx hG (h0.trans t0) h2
  obtain ⟨sm,det⟩ := fullHorizontal_det (φ := q.2) hc he hs hn hm ha hk hb hd q1
  have DG := ((flatGraph_regular hG).1.differentiableAt (by norm_num)).hasFDerivAt
  have DH := (sm.differentiable (by simp) q).hasFDerivAt
  have D2 : HasFDerivAt (fullLift χ a k b c B) ((fderiv ℝ (flatGraph G) x).comp
      (fderiv ℝ (fullHorizontal χ a k b c) q)) q := by
    refine (HasFDerivAt.comp q (g := flatGraph G) (by rw [q3]; exact DG) DH).congr_of_eventuallyEq ?_
    filter_upwards [q4] with p hp using hp.symm
  refine ⟨?_,?_,?_⟩
  · rw [c1,← q4.self_of_nhds]
    change _ = flatGraph G (fullHorizontal χ a k b c q)
    rw [q3]
  · change fullRadius χ a k b c (q.1,(q.2 : Real.Angle)) ≤ ρ
    rw [fullRadius_coe,q2,hcut,Real.sqrt_sq hρ.le]
  · rw [D2.fderiv,c2]
    exact unitCross_comp _ hd det

end SteklovLean.Realization.Finite.BridgeScale
