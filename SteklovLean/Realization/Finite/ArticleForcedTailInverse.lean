module

public import SteklovLean.Realization.Finite.ArticleForcedCoreImmersion
public import SteklovLean.Realization.Finite.ArticleForcedCoreIntersection
public import SteklovLean.Realization.Finite.ArticlePregluingHalfBridgeJointInverseRegularity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Local inverse charts of the corrected horizontal projection on
the outgoing forced tails. Work in the positive longitudinal variable,
reflecting the trace-free coefficient for the negative end. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

def tailPolar (χ : ℝ → ℝ) (a k c : ℝ) (p : ℝ × ℝ) :=
  (forcedFactor χ a k c p.1 p.2,p.2)

def tailHorizontal (χ : ℝ → ℝ) (a k c : ℝ) :=
  articleHalfBridgePolarMap ∘ tailPolar χ a k c

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ s R α ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hφ : |φ| ≤ Real.pi/2) (ht : 1 ≤ s)

include hc in
theorem tailPolar_smooth (a k c : ℝ) : ContDiff ℝ ∞ (tailPolar χ a k c) :=
  (forced_radius_smooth hc true a k 0 c).prodMk contDiff_snd

include hc he hs hn hm ha hk hb hφ ht in
theorem tailPolar_injective_derivative :
    Function.Injective (fderiv ℝ (tailPolar χ a k c) (s,φ)) := by
  let r := fun p : ℝ × ℝ => forcedFactor χ a k c p.1 p.2
  have hd : DifferentiableAt ℝ r (s,φ) :=
    (forced_radius_smooth hc true a k 0 c).contDiffAt.differentiableAt (by simp)
  have hpart : 0 < (fderiv ℝ r (s,φ)) (1,0) := by
    have hline : HasDerivAt (fun u => (u,φ)) ((1,0) : ℝ × ℝ) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s φ)
    have H : HasDerivAt (r ∘ fun u => (u,φ)) ((fderiv ℝ r (s,φ)) (1,0)) s :=
      HasFDerivAt.comp_hasDerivAt s (l := r) (f := fun u => (u,φ)) hd.hasFDerivAt hline
    have hp := Real.sinh_pos_iff.mpr (show 0 < s by linarith)
    rw [← H.deriv]
    change 0 < deriv (forcedRadius true χ a k 0 c φ) s
    exact lt_of_lt_of_le (by positivity)
      (forced_deriv_lower hc he hs hn hm ha hk (by simpa using hb) (fun _ => hφ) ht)
  have H : fderiv ℝ (tailPolar χ a k c) (s,φ) =
      (fderiv ℝ r (s,φ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    change fderiv ℝ (fun x => (r x,x.2)) (s,φ) = _
    simpa only [fderiv_snd] using hd.fderiv_prodMk differentiableAt_snd
  rw [H]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv2 : v.2 = 0 := congrArg Prod.snd hv
  have hv1 : fderiv ℝ r (s,φ) v = 0 := congrArg Prod.fst hv
  have E : v.1 • ((1,0) : ℝ × ℝ) = v := by ext <;> simp [hv2]
  have Z : v.1 • fderiv ℝ r (s,φ) (1,0) = 0 := by rw [← map_smul,E,hv1]
  exact Prod.ext ((smul_eq_zero.mp Z).resolve_right hpart.ne') hv2

include hc he hs hn hm ha hk hb hφ ht in
theorem tailHorizontal_inverse :
    let f := tailHorizontal χ a k c
    let p := (s,φ)
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g (f p) ∧
      (∀ᶠ q in 𝓝 p, g (f q) = q) ∧ (∀ᶠ x in 𝓝 (f p), f (g x) = x) := by
  intro f p
  have hP : ContDiff ℝ ∞ articleHalfBridgePolarMap := by
    unfold articleHalfBridgePolarMap
    fun_prop
  have hT := tailPolar_smooth hc a k c
  have hF : ContDiffAt ℝ ∞ f p := (hP.comp hT).contDiffAt
  have hpos : 0 < (tailPolar χ a k c p).1 := by
    change 0 < forcedFactor χ a k c s φ
    linarith [(abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  let L := fderiv ℝ f p
  have hi : Function.Injective L.toLinearMap := by
    change Function.Injective (fderiv ℝ (articleHalfBridgePolarMap ∘ tailPolar χ a k c) p)
    rw [fderiv_comp _ (hP.differentiable (by simp) _) (hT.differentiable (by simp) _),
      (articleHalfBridgePolarMap_hasFDerivAt _).fderiv]
    exact (articleHalfBridgePolarDerivative_injective hpos).comp
      (tailPolar_injective_derivative hc he hs hn hm ha hk hb hφ ht)
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hD : HasFDerivAt f (i : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    simpa [i,ContinuousLinearEquiv.coe_ofBijective,L] using
      (hF.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hF.hasStrictFDerivAt' hD (by simp)
  exact ⟨hstrict.localInverse f i p,hF.to_localInverse hD (by simp),
    hstrict.eventually_left_inverse,hstrict.eventually_right_inverse⟩

def tailCoordinates (χ : ℝ → ℝ) (a k c d : ℝ) (x : ℝ × ℝ) :=
  (d * tailParam χ a k c d (Real.sqrt (articlePregluingRadiusSq x))
    (articlePregluingHalfAngle x),articlePregluingHalfAngle x)

variable (hr : a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1)

include hc he hs hn hm ha hk hb hr hd in
theorem tailCoordinates_continuous :
    ContinuousOn (tailCoordinates χ a k c d) (halfCollar ρ) := by
  let T := halfCollar ρ
  let r := fun x : T => Real.sqrt (articlePregluingRadiusSq x.val)
  let φ := fun x : T => articlePregluingHalfAngle x.val
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x =>
    (half_angle_continuousAt x.property.1
      ((sq_pos_of_pos hp).trans_le x.property.2.1)).comp continuous_subtype_val.continuousAt
  have hwindow (x : T) : r x ∈ Icc ρ (4*ρ) :=
    ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans x.property.2.1)).mpr x.property.2.1,
      (Real.sqrt_le_iff).mpr ⟨by positivity,x.property.2.2⟩⟩
  have hrr : Continuous r := by unfold r articlePregluingRadiusSq; fun_prop
  have H := tailParam_joint hc he hs hn hm ha hk hb hr hd r φ
    hrr hφ hwindow (fun x => half_angle_bound x.property.1)
  exact continuousOn_iff_continuous_domRestrict.mpr ((continuous_const.mul H).prodMk hφ)

include hc he hs hn hm ha hk hb hr hd in
theorem tailCoordinates_spec {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    let p := tailCoordinates χ a k c d x
    1 < p.1 ∧ |p.2| ≤ Real.pi/2 ∧
    forcedFactor χ a (d*k) c p.1 p.2 = Real.sqrt (articlePregluingRadiusSq x) ∧
    tailHorizontal χ a (d*k) c p = x := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  obtain ⟨r,hrr,φ,rfl⟩ := ray_surjective hp hx
  have hφ := abs_le.mpr φ.property
  have hrp := hp.trans_le hrr.1
  simp only [tailCoordinates,ray_square,Real.sqrt_sq hrp.le,ray_half_angle hrp hφ]
  let t := tailParam χ a k c d r φ
  obtain ⟨ht,heq,_⟩ := tailParam_spec hc he hs hn hm ha hk hb (hr.trans hrr.1) hd hφ
  have E : forcedFactor χ a (d*k) c (d*t) φ = r := by
    change forcedRadius true χ a (d*k) 0 c φ (d*t) = r
    rw [← forced_reflect he true a k 0 c φ (d*t) d hd,← mul_assoc,
      show d*d = 1 by nlinarith [sq_abs d],one_mul]
    exact heq
  refine ⟨ht,hφ,E,?_⟩
  change ray φ (forcedFactor χ a (d*k) c (d*t) φ) = ray φ r
  rw [E]

include hc he hs hn hm ha hk hb hr hd in
theorem tailCoordinates_extension {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    let f := tailHorizontal χ a (d*k) c
    let q := tailCoordinates χ a k c d
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ p in 𝓝 (q x), g (f p) = p) ∧ (∀ᶠ y in 𝓝 x, f (g y) = y) ∧
      q =ᶠ[𝓝[halfCollar ρ] x] g := by
  intro f q
  obtain ⟨h1,h2,_,h4⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hr hd hx
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  obtain ⟨g,hg,hl,hu⟩ := tailHorizontal_inverse hc he hs hn hm ha hk' hb h2 h1.le
  change ContDiffAt ℝ ∞ g (f (q x)) at hg
  change ∀ᶠ p in 𝓝 (q x), g (f p) = p at hl
  change ∀ᶠ y in 𝓝 (f (q x)), f (g y) = y at hu
  change f (q x) = x at h4
  rw [h4] at hg hu
  refine ⟨g,hg,hl,hu,?_⟩
  have hq : ContinuousWithinAt q (halfCollar ρ) x :=
    tailCoordinates_continuous hc he hs hn hm ha hk hb hr hd x hx
  filter_upwards [hq.eventually hl,self_mem_nhdsWithin] with y hy hmem
  have H : f (q y) = y := (tailCoordinates_spec hc he hs hn hm ha hk hb hr hd hmem).2.2.2
  change g (f (q y)) = q y at hy
  rw [H] at hy
  exact hy.symm

def signedLift (χ : ℝ → ℝ) (a k c d : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  forcedHalf χ a k c B (d*p.1) p.2

include he hd in
theorem signedLift_horizontal (a k c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    let X := signedLift χ a k c d B p
    (X 0,X 1) = tailHorizontal χ a (d*k) c p := by
  have h := forced_horizontal true χ a k 0 c B (d*p.1) p.2
  have e : forcedFactor χ a k c (d*p.1) p.2 = forcedFactor χ a (d*k) c p.1 p.2 :=
    forced_reflect he true a k 0 c p.2 p.1 d hd
  change (forcedHalf χ a k c B (d*p.1) p.2 0, forcedHalf χ a k c B (d*p.1) p.2 1) =
    ray p.2 (forcedFactor χ a (d*k) c p.1 p.2)
  rw [← e]
  exact Prod.ext h.1 h.2

variable (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B)) (hmatch : R = 5/2*ρ)

include hc he hs hn hm ha hk hb hr hd hB hmatch in
theorem tailHeight_extension {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ)
    (hu : articlePregluingRadiusSq x ≤ (2*ρ)^2) :
    let f := tailHorizontal χ a (d*k) c
    let q := tailCoordinates χ a k c d
    ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G x ∧
      tailHeight χ a k c d B =ᶠ[𝓝[halfCollar ρ] x] G ∧
      ∀ᶠ p in 𝓝 (q x), articlePregluingVerticalGraphPoint G (f p) =
        signedLift χ a k c d B p := by
  intro f q
  obtain ⟨g,hg,hl,_,heq⟩ := tailCoordinates_extension hc he hs hn hm ha hk hb hr hd hx
  have hgx : g x = q x := (heq.self_of_nhdsWithin hx).symm
  let t := d*(q x).1
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hu' : Real.sqrt (articlePregluingRadiusSq x) ≤ 2*ρ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hu⟩
  obtain ⟨_,hφ,hr',_⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hr hd hx
  have H : forcedFactor χ a k c t (q x).2 = Real.sqrt (articlePregluingRadiusSq x) :=
    (show forcedFactor χ a k c t (q x).2 = forcedFactor χ a (d*k) c (q x).1 (q x).2
      from forced_reflect he true a k 0 c (q x).2 (q x).1 d hd).trans hr'
  have hrad := (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb t hφ)).1
  change forcedFactor χ a k c t (q x).2 - a*Real.cosh t ≥ -(a/2) at hrad
  have hw : a*Real.cosh t < R := by
    have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
    linarith
  let A := fun p : ℝ × ℝ => (d*p.1,p.2)
  have hA : ContDiff ℝ 6 A := by unfold A; fun_prop
  have hF : ContDiffAt ℝ 6 (signedLift χ a k c d B) (g x) := by
    rw [hgx]
    change ContDiffAt ℝ 6 (forcedLift χ a k c B ∘ A) (q x)
    exact (forcedLift_regular hc ha B hB hw k c (q x).2).comp (q x) hA.contDiffAt
  let G := fun y => signedLift χ a k c d B (g y) 2
  have hG : ContDiffAt ℝ 6 G x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x
      (hF.comp x (hg.of_le (by simp)))
  refine ⟨G,hG,?_,?_⟩
  · filter_upwards [heq] with y hy
    unfold G
    rw [← hy]
    simp only [signedLift,tailCoordinates,tailHeight,← mul_assoc,
      show d*d = 1 by nlinarith [sq_abs d],one_mul]
  · filter_upwards [hl] with p hp
    have Hxy : (signedLift χ a k c d B p 0,signedLift χ a k c d B p 1) = f p :=
      signedLift_horizontal he hd a k c B p
    have hheight : G (f p) = signedLift χ a k c d B p 2 := by
      unfold G
      rw [show g (f p) = p from hp]
    ext i
    fin_cases i
    · exact (articlePregluingVerticalGraphPoint_coord0 G (f p)).trans (congrArg Prod.fst Hxy.symm)
    · exact (articlePregluingVerticalGraphPoint_coord1 G (f p)).trans (congrArg Prod.snd Hxy.symm)
    · exact (articlePregluingVerticalGraphPoint_coord2 G (f p)).trans hheight

private theorem blend_reg {u v : ℝ} {g h : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ 6 g x) (hh : ContDiffAt ℝ 6 h x) :
    ContDiffAt ℝ 6 (articlePregluingGraphBlend u v g h) x := by
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight u v) x :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  exact (hw.mul hg).add ((contDiffAt_const.sub hw).mul hh)


theorem graph_chart_regular {G : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiffAt ℝ 6 G x) (hx : x.1 < 1) :
    let F := sphereChart ∘ articlePregluingVerticalGraphPoint G
    ContDiffAt ℝ 6 F x ∧ Function.Injective (fderiv ℝ F x) := by
  let g := articlePregluingVerticalGraphPoint G
  have hd : 0 < sphereChartDenom (g x) := by
    unfold sphereChartDenom g
    rw [articlePregluingVerticalGraphPoint_coord0]
    linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint G x‖]
  have H : ContDiffAt ℝ 6 g x := by
    unfold g articlePregluingVerticalGraphPoint
    fun_prop
  have hdiff := H.differentiableAt (by norm_num)
  refine ⟨((sphereChart_contDiffAt_of_denom_ne _ hd.ne').of_le (by simp)).comp x H,
    chart_immersion hd.ne' hdiff ?_⟩
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).prod
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3))
  have E : L ∘ g = id := by
    funext p
    exact Prod.ext (articlePregluingVerticalGraphPoint_coord0 G p)
      (articlePregluingVerticalGraphPoint_coord1 G p)
  have D := L.hasFDerivAt.comp x hdiff.hasFDerivAt
  rw [E] at D
  have h := D.unique (hasFDerivAt_id x)
  intro v w e
  have eq : (L.comp (fderiv ℝ g x)) v = (L.comp (fderiv ℝ g x)) w := congrArg L e
  rw [h] at eq
  exact eq


include hc he hs hn hm ha hk hb hr hd hB hmatch in
theorem collar_chart_extension {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ)
    {plateau outer : ℝ × ℝ → ℝ} (hpl : ContDiffAt ℝ 6 plateau x)
    (ho : (3*ρ)^2 ≤ articlePregluingRadiusSq x → ContDiffAt ℝ 6 outer x) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G x ∧
      articlePregluingThreeStageInterpolation ρ (tailHeight χ a k c d B) plateau outer
        =ᶠ[𝓝[halfCollar ρ] x] G ∧
      (∀ y, (4*ρ)^2 ≤ articlePregluingRadiusSq y → G y = outer y) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hcont : Continuous articlePregluingRadiusSq := by
    unfold articlePregluingRadiusSq
    fun_prop
  have hOuter : ContDiffAt ℝ 6 (articlePregluingOuterInterpolation ρ plateau outer) x := by
    rcases lt_or_ge (articlePregluingRadiusSq x) ((3*ρ)^2) with h | h
    · apply hpl.congr_of_eventuallyEq
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact articlePregluingGraphBlend_eq_inner (by positivity : 0 ≤ 3*ρ)
        (by linarith : 3*ρ < 4*ρ) plateau outer y (le_of_lt hy)
    · exact blend_reg hpl (ho h)
  rcases le_or_gt (articlePregluingRadiusSq x) ((2*ρ)^2) with h | h
  · obtain ⟨g,hg,heq,_⟩ := tailHeight_extension hc he hs hn hm ha hk hb hr hd B hB hmatch hx h
    refine ⟨articlePregluingThreeStageInterpolation ρ g plateau outer,blend_reg hg hOuter,?_,?_⟩
    · filter_upwards [heq] with y hy
      simp only [articlePregluingThreeStageInterpolation,articlePregluingGraphBlend,hy]
    · intro y hy
      rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (by nlinarith),
        articlePregluingOuterInterpolation_eq_outer hρ _ _ _ hy]
  · refine ⟨_,hOuter,?_,fun y hy => articlePregluingOuterInterpolation_eq_outer hρ _ _ y hy⟩
    filter_upwards [hcont.continuousWithinAt.eventually (lt_mem_nhds h)] with y hy
    exact articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (le_of_lt hy)

include hc he hs hn hm ha hk hb hr hd hB hmatch in
theorem collar_chart_immersion {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ)
    (hsmall : 4*ρ < 1) {plateau outer : ℝ × ℝ → ℝ} (hpl : ContDiffAt ℝ 6 plateau x)
    (ho : (3*ρ)^2 ≤ articlePregluingRadiusSq x → ContDiffAt ℝ 6 outer x) :
    let h := articlePregluingThreeStageInterpolation ρ (tailHeight χ a k c d B) plateau outer
    ∃ F : ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 6 F x ∧
      Function.Injective (fderiv ℝ F x) ∧
      (sphereChart ∘ articlePregluingVerticalGraphPoint h) =ᶠ[𝓝[halfCollar ρ] x] F ∧
      ∀ y, (4*ρ)^2 ≤ articlePregluingRadiusSq y →
        F y = sphereChart (articlePregluingVerticalGraphPoint outer y) := by
  intro h
  obtain ⟨G,hG,heq,hout⟩ := collar_chart_extension hc he hs hn hm ha hk hb hr hd B hB hmatch
    hx hpl ho
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have h1 : x.1 < 1 := by
    have H := hx.2.2
    unfold articlePregluingRadiusSq at H
    nlinarith [sq_nonneg x.2]
  obtain ⟨hcont,hi⟩ := graph_chart_regular hG h1
  refine ⟨_,hcont,hi,?_,?_⟩
  · filter_upwards [heq] with y hy
    change h y = G y at hy
    simp only [Function.comp_apply,articlePregluingVerticalGraphPoint,hy]
  · intro y hy
    simp only [Function.comp_apply,articlePregluingVerticalGraphPoint,hout y hy]

end SteklovLean.Realization.Finite.BridgeScale
