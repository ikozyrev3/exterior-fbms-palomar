module

public import SteklovLean.Realization.Finite.ArticleBridgeCoreSmooth
public import SteklovLean.Realization.Finite.ArticleFullTailNormal
public import SteklovLean.Realization.Finite.ArticleSurfaceFunction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The scale function on a full bridge with its collars, in the model frame. It equals
`a cosh σ` on the bridge and the horizontal radius outside the first interpolation, and it
is a regular function on the patch. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

/-- A real representative of an angle near a given one. -/
def angleLift (φ₀ : ℝ) (φ : Real.Angle) : ℝ := φ₀ + (φ - φ₀).toReal

theorem angleLift_coe (φ₀ : ℝ) (φ : Real.Angle) : (angleLift φ₀ φ : Real.Angle) = φ := by
  unfold angleLift
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,add_sub_cancel]

theorem angleLift_tendsto (φ₀ : ℝ) :
    Tendsto (angleLift φ₀) (𝓝 (φ₀ : Real.Angle)) (𝓝 φ₀) := by
  have h : ContinuousAt (angleLift φ₀) (φ₀ : Real.Angle) := by
    unfold angleLift
    refine continuousAt_const.add (ContinuousAt.comp (g := Real.Angle.toReal) ?_ (by fun_prop))
    rw [sub_self]
    exact angle_toReal_continuousAt_zero
  have e : angleLift φ₀ (φ₀ : Real.Angle) = φ₀ := by simp [angleLift]
  simpa only [ContinuousAt,e] using h

/-- The horizontal radius. -/
def flatRadius (x : ℝ × ℝ) : ℝ := √(articlePregluingRadiusSq x)

/-- The scale function on the collar of the end `d`. -/
def tailScale (χ : ℝ → ℝ) (a k b c ρ d : ℝ) (x : ℝ × ℝ) : ℝ :=
  articlePregluingRadialWeight ρ (2*ρ) x *
      (a*Real.cosh (fullCut χ a k b c d (flatRadius x) (fullAngle x))) +
    (1 - articlePregluingRadialWeight ρ (2*ρ) x) * flatRadius x

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c R α ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1)

include hc he hs hn hm ha hk hb in
theorem cosh_radius_comparison (s : ℝ) (φ : Real.Angle) :
    0 < fullRadius χ a k b c (s,φ) ∧ fullRadius χ a k b c (s,φ)/2 ≤ a*Real.cosh s ∧
      a*Real.cosh s ≤ 2*fullRadius χ a k b c (s,φ) := by
  obtain ⟨h1,h2⟩ := abs_le.mp (full_radius_error hc he hs hn hm ha hk hb s φ)
  have h3 := mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem flatRadius_annulus {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ) : ρ ≤ flatRadius x :=
  Real.le_sqrt_of_sq_le hx.1

include hc he hs hn hm ha hk hb hr hd in
theorem tailScale_bounds {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ) :
    flatRadius x/2 ≤ tailScale χ a k b c ρ d x ∧ tailScale χ a k b c ρ d x ≤ 2*flatRadius x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have r1 := flatRadius_annulus hx
  have h := (fullCut_spec hc he hs hn hm ha hk hb (hr.trans r1) hd (fullAngle x)).2.1
  obtain ⟨_,h1,h2⟩ := cosh_radius_comparison hc he hs hn hm ha hk hb
    (fullCut χ a k b c d (flatRadius x) (fullAngle x)) (fullAngle x)
  change fullRadius χ a k b c (_,_) = flatRadius x at h
  rw [h] at h1 h2
  obtain ⟨w1,w2⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := ρ) (r₁ := 2*ρ) x
  unfold tailScale
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 w1,mul_nonneg (sub_nonneg.mpr w2) (hρ.le.trans r1)]
  · nlinarith [mul_le_mul_of_nonneg_left h2 w1,mul_nonneg (sub_nonneg.mpr w2) (hρ.le.trans r1)]

theorem tailScale_outer (hρ : 0 < ρ) {x : ℝ × ℝ} (hx : (2*ρ)^2 ≤ articlePregluingRadiusSq x) :
    tailScale χ a k b c ρ d x = flatRadius x := by
  unfold tailScale
  rw [articlePregluingRadialWeight_eq_zero_of_radiusSq_ge hρ.le (by linarith) x hx]
  ring

theorem tailScale_inner (hρ : 0 < ρ) {x : ℝ × ℝ} (hx : articlePregluingRadiusSq x ≤ ρ^2) :
    tailScale χ a k b c ρ d x = a*Real.cosh (fullCut χ a k b c d (flatRadius x) (fullAngle x)) := by
  unfold tailScale
  rw [articlePregluingRadialWeight_eq_one_of_radiusSq_le hρ.le (by linarith) x hx]
  ring

include hc he hs hn hm ha hk hb hr hd in
/-- The collar scale is regular up to the edges, and its extension at the inner edge
agrees with `a cosh σ` on the bridge. -/
theorem tailScale_extension {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ S x ∧ tailScale χ a k b c ρ d =ᶠ[𝓝[fullAnnulus ρ] x] S ∧
      (articlePregluingRadiusSq x ≤ ρ^2 → ∀ᶠ p in 𝓝 (fullTailPoint χ a k b c d x),
        articlePregluingRadiusSq (fullHorizontal χ a k b c p) ≤ ρ^2 →
          S (fullHorizontal χ a k b c p) = a*Real.cosh p.1) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hrad : ContDiffAt ℝ ∞ flatRadius x := by
    have h1 : ContDiffAt ℝ ∞ articlePregluingRadiusSq x := by
      unfold articlePregluingRadiusSq
      fun_prop
    exact h1.sqrt ((sq_pos_of_pos hρ).trans_le hx.1).ne'
  rcases le_or_gt (articlePregluingRadiusSq x) ((2*ρ)^2) with hu | hu
  swap
  · refine ⟨flatRadius,hrad,?_,fun h => ?_⟩
    · filter_upwards [(radiusSq_continuous.continuousAt.eventually_const_lt hu).filter_mono
        nhdsWithin_le_nhds] with y hy
      exact tailScale_outer hρ hy.le
    · nlinarith
  let q := fullTailPoint χ a k b c d x
  obtain ⟨q1,q2,_⟩ := fullCut_spec hc he hs hn hm ha hk hb (hr.trans (flatRadius_annulus hx)) hd
    (fullAngle x)
  change 1 < d*q.1 at q1
  have q2' : forcedRadius false χ a k b c q.2 q.1 = flatRadius x := by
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
  obtain ⟨g,hg,g0,gl,gr⟩ := planeDet_inverse (p := q) sm.contDiffAt
    (fun h => by
      change 0 < d * planeDet (fderiv ℝ (fullHorizontal χ a k b c) q) at det
      rw [h,mul_zero] at det
      exact lt_irrefl _ det)
  rw [hq] at hg g0 gr
  have hw : ContDiffAt ℝ ∞ (articlePregluingRadialWeight ρ (2*ρ)) x :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  refine ⟨fun y => articlePregluingRadialWeight ρ (2*ρ) y * (a*Real.cosh (g y).1) +
    (1 - articlePregluingRadialWeight ρ (2*ρ) y) * flatRadius y,?_,?_,?_⟩
  · exact (hw.mul (contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp x hg.fst))).add
      ((contDiffAt_const.sub hw).mul hrad)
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
      have h := (cosh_radius_comparison hc he hs hn hm ha hk hb (g y).1 ((g y).2 : Real.Angle)).1
      rwa [fullRadius_coe] at h
    have ey : fullRay r ((g y).2 : Real.Angle) = y := by
      unfold fullRay
      rw [Real.Angle.cos_coe,Real.Angle.sin_coe]
      exact y2
    have e1 : flatRadius y = r := by
      unfold flatRadius
      rw [← ey,fullRay_square,Real.sqrt_sq hrp.le]
    have e2 : fullAngle y = ((g y).2 : Real.Angle) := by
      rw [← ey,fullAngle_ray hrp]
      rw [ey]
    have e3 := (fullCut_spec hc he hs hn hm ha hk hb (hr.trans (flatRadius_annulus hy)) hd
      (fullAngle y)).2.2 (g y).1 (by linarith) (by rw [e2,fullRadius_coe,e1])
    unfold tailScale
    rw [← e3]
  · intro _
    filter_upwards [gl] with p hp hle
    rw [hp,articlePregluingRadialWeight_eq_one_of_radiusSq_le hρ.le (by linarith) _ hle]
    ring

variable (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ)

/-- The core together with the two graphs over the interpolation annulus. -/
def fullModelPatch (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) :
    Set ExteriorAmbient :=
  range (fullCoreMap χ a k b c ρ B) ∪ flatGraph (f 1) '' fullAnnulus ρ ∪
    flatGraph (f (-1)) '' fullAnnulus ρ

open Classical in
/-- The scale function of a full bridge in the model frame. -/
def fullModelScale (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (X : ExteriorAmbient) : ℝ :=
  if h : ∃ p : fullDomain χ a k b c ρ, fullCoreMap χ a k b c ρ B p = X then
    a*Real.cosh h.choose.val.1
  else if X ∈ flatGraph (f 1) '' fullAnnulus ρ then
    tailScale χ a k b c ρ 1 (articlePregluingVerticalGraphProjection X)
  else tailScale χ a k b c ρ (-1) (articlePregluingVerticalGraphProjection X)

variable {B f} (core : IsClosedEmbedding (fullCoreMap χ a k b c ρ B))

include core in
theorem fullModelScale_core (p : fullDomain χ a k b c ρ) :
    fullModelScale χ a k b c ρ B f (fullCoreMap χ a k b c ρ B p) = a*Real.cosh p.val.1 := by
  have h : ∃ q : fullDomain χ a k b c ρ, fullCoreMap χ a k b c ρ B q = fullCoreMap χ a k b c ρ B p :=
    ⟨p,rfl⟩
  unfold fullModelScale
  rw [dite_eq_left h,core.injective h.choose_spec]

variable (seam : ∀ d : ℝ, |d| = 1 → ∀ φ : Real.Angle, flatGraph (f d) (fullRay ρ φ) =
      fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ))
    (order : ∀ x ∈ fullAnnulus ρ, f (-1) x < f 1 x)

/-- A point of the core over the annulus lies on the inner circle. -/
theorem core_annulus_radius (hρ : 0 < ρ) {p : fullDomain χ a k b c ρ} {x : ℝ × ℝ}
    (hx : x ∈ fullAnnulus ρ) (hp : 0 < fullRadius χ a k b c p.val)
    (e : fullCoreMap χ a k b c ρ B p = flatGraph (f d) x) :
    fullRadius χ a k b c p.val = ρ ∧ x = fullRay ρ p.val.2 := by
  have h := congrArg articlePregluingVerticalGraphProjection e
  unfold fullCoreMap flatGraph at h
  rw [full_projection,articlePregluingVerticalGraphProjection_point] at h
  have h1 := hx.1
  rw [← h,fullRay_square] at h1
  have h2 : fullRadius χ a k b c p.val ≤ ρ := p.property
  have h3 : fullRadius χ a k b c p.val = ρ := by nlinarith
  exact ⟨h3,by rw [← h,h3]⟩

include hc he hs hn hm ha hk hb hr core seam order in
theorem fullModelScale_collar (hd : d = 1 ∨ d = -1) {x : ℝ × ℝ} (hx : x ∈ fullAnnulus ρ) :
    fullModelScale χ a k b c ρ B f (flatGraph (f d) x) = tailScale χ a k b c ρ d x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  by_cases h : ∃ p : fullDomain χ a k b c ρ, fullCoreMap χ a k b c ρ B p = flatGraph (f d) x
  · obtain ⟨p,hp⟩ := h
    obtain ⟨_,ex⟩ := core_annulus_radius (f := f) (d := d) hρ hx
      (cosh_radius_comparison hc he hs hn hm ha hk hb p.val.1 p.val.2).1 hp
    let φ := p.val.2
    have mem : (fullCut χ a k b c d ρ φ,φ) ∈ fullDomain χ a k b c ρ :=
      (fullCut_spec hc he hs hn hm ha hk hb hr hd' φ).2.1.le
    have e1 : fullCoreMap χ a k b c ρ B p = fullCoreMap χ a k b c ρ B ⟨_,mem⟩ := by
      rw [hp,ex]
      exact seam d hd' φ
    rw [← hp,e1,fullModelScale_core core,tailScale_inner hρ (by rw [ex,fullRay_square])]
    have e2 : flatRadius x = ρ := by
      unfold flatRadius
      rw [ex,fullRay_square,Real.sqrt_sq hρ.le]
    rw [e2,ex,fullAngle_ray hρ]
  · unfold fullModelScale
    rw [dite_eq_right h]
    have pr : articlePregluingVerticalGraphProjection (flatGraph (f d) x) = x :=
      articlePregluingVerticalGraphProjection_point _ _
    rw [pr]
    rcases hd with rfl | rfl
    · rw [ite_eq_left (mem_image_of_mem _ hx)]
    · rw [ite_eq_right]
      rintro ⟨y,hy,e⟩
      have e1 := congrArg articlePregluingVerticalGraphProjection e
      rw [pr] at e1
      change articlePregluingVerticalGraphProjection (articlePregluingVerticalGraphPoint _ y) = x at e1
      rw [articlePregluingVerticalGraphProjection_point] at e1
      subst y
      have e2 := congrArg (fun X : ExteriorAmbient => X 2) e
      change articlePregluingVerticalGraphPoint _ _ 2 = articlePregluingVerticalGraphPoint _ _ 2 at e2
      rw [articlePregluingVerticalGraphPoint_coord2,articlePregluingVerticalGraphPoint_coord2] at e2
      exact (order x hx).ne' e2

include hc he hs hn hm ha hk hb hr core seam order in
/-- The scale function is comparable to the horizontal radius on the whole patch. -/
theorem fullModelScale_bounds {X : ExteriorAmbient} (hX : X ∈ fullModelPatch χ a k b c ρ B f) :
    let r := flatRadius (articlePregluingVerticalGraphProjection X)
    0 < r ∧ r/2 ≤ fullModelScale χ a k b c ρ B f X ∧ fullModelScale χ a k b c ρ B f X ≤ 2*r := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have collar (d : ℝ) (hd : d = 1 ∨ d = -1) (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ) :
      let r := flatRadius (articlePregluingVerticalGraphProjection (flatGraph (f d) x))
      0 < r ∧ r/2 ≤ fullModelScale χ a k b c ρ B f (flatGraph (f d) x) ∧
        fullModelScale χ a k b c ρ B f (flatGraph (f d) x) ≤ 2*r := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
    rw [fullModelScale_collar hc he hs hn hm ha hk hb hr core seam order hd hx,
      show articlePregluingVerticalGraphProjection (flatGraph (f d) x) = x from
        articlePregluingVerticalGraphProjection_point _ _]
    exact ⟨hρ.trans_le (flatRadius_annulus hx),tailScale_bounds hc he hs hn hm ha hk hb hr hd' hx⟩
  rcases hX with (⟨p,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
  · have h := cosh_radius_comparison hc he hs hn hm ha hk hb p.val.1 p.val.2
    have e : flatRadius (articlePregluingVerticalGraphProjection (fullCoreMap χ a k b c ρ B p)) =
        fullRadius χ a k b c p.val := by
      unfold fullCoreMap flatRadius
      rw [full_projection,fullRay_square,Real.sqrt_sq h.1.le]
    rw [fullModelScale_core core,e]
    exact h
  · exact collar 1 (.inl rfl) x hx
  · exact collar (-1) (.inr rfl) x hx

variable (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hmatch : R = 5/2*ρ)
    (closed : ∀ d : ℝ, |d| = 1 → IsClosed (flatGraph (f d) '' fullAnnulus ρ))

/-- The angular lift of the core near a point. -/
theorem core_lift_tendsto {p : fullDomain χ a k b c ρ} {φ : ℝ} (hφ : (φ : Real.Angle) = p.val.2) :
    Tendsto (fun q : fullDomain χ a k b c ρ => ((q.val.1,angleLift φ q.val.2) : ℝ × ℝ)) (𝓝 p)
      (𝓝 (p.val.1,φ)) := by
  refine (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.prodMk_nhds ?_
  refine (angleLift_tendsto φ).comp ?_
  rw [hφ]
  exact (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto

theorem fullLift_angleLift (φ : ℝ) (q : ℝ × Real.Angle) :
    fullLift χ a k b c B (q.1,angleLift φ q.2) = fullPoint χ a k b c B q := by
  unfold fullLift
  rw [angleLift_coe]

include hc he hs hn hm ha hk hb hr core seam order hB hM hz hmatch closed in
/-- The scale function is a smooth function on the bridge with its collars. -/
theorem fullModelScale_regular
    (hS : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) (5/2*ρ), ContDiffAt ℝ ∞ (Function.uncurry B) x) {X : ExteriorAmbient} (hX : X ∈ fullModelPatch χ a k b c ρ B f) :
    surfaceRegularAt ∞ (fullModelPatch χ a k b c ρ B f) (fullModelScale χ a k b c ρ B f) X := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  let C := range (fullCoreMap χ a k b c ρ B)
  let E := fun d : ℝ => flatGraph (f d) '' fullAnnulus ρ
  let s := fullModelScale χ a k b c ρ B f
  have away {K : Set ExteriorAmbient} (hK : IsClosed K) (h : X ∉ K) (G : ExteriorAmbient → ℝ) :
      s =ᶠ[𝓝[K] X] G := by
    have e : 𝓝[K] X = ⊥ := by
      rwa [← notMem_closure_iff_nhdsWithin_eq_bot,hK.closure_eq]
    rw [e]
    exact Filter.eventually_bot
  have glue {G : ExteriorAmbient → ℝ} (hG : ContDiffAt ℝ ∞ G X) (h0 : s =ᶠ[𝓝[C] X] G)
      (h1 : s =ᶠ[𝓝[E 1] X] G) (h2 : s =ᶠ[𝓝[E (-1)] X] G) :
      surfaceRegularAt ∞ (fullModelPatch χ a k b c ρ B f) s X := by
    refine ⟨G,hG,?_⟩
    change ∀ᶠ Y in 𝓝[(C ∪ E 1) ∪ E (-1)] X, s Y = G Y
    rw [nhdsWithin_union,nhdsWithin_union,eventually_sup,eventually_sup]
    exact ⟨⟨h0,h1⟩,h2⟩
  have prc : Continuous articlePregluingVerticalGraphProjection := by
    unfold articlePregluingVerticalGraphProjection
    fun_prop
  have prs : ContDiff ℝ ∞ articlePregluingVerticalGraphProjection := by
    unfold articlePregluingVerticalGraphProjection
    fun_prop
  -- points of the collars
  have collar (d : ℝ) (hd : d = 1 ∨ d = -1) (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ)
      (e : flatGraph (f d) x = X) : ∃ G : ExteriorAmbient → ℝ, ContDiffAt ℝ ∞ G X ∧
        s =ᶠ[𝓝[C] X] G ∧ s =ᶠ[𝓝[E d] X] G := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
    have ex : articlePregluingVerticalGraphProjection X = x := by
      rw [← e]
      exact articlePregluingVerticalGraphProjection_point _ _
    obtain ⟨S,hS,eS,inn⟩ := tailScale_extension hc he hs hn hm ha hk hb hr hd' hx
    refine ⟨S ∘ articlePregluingVerticalGraphProjection,
      ContDiffAt.comp X (g := S) (by rw [ex]; exact hS) prs.contDiffAt,?_,?_⟩
    · by_cases hC : X ∈ C
      swap
      · exact away core.isClosed_range hC _
      obtain ⟨p,hp⟩ := hC
      obtain ⟨pr,ex'⟩ := core_annulus_radius (f := f) (d := d) hρ hx
        (cosh_radius_comparison hc he hs hn hm ha hk hb p.val.1 p.val.2).1 (hp.trans e.symm)
      have ang : fullAngle x = p.val.2 := by rw [ex',fullAngle_ray hρ]
      have rad : flatRadius x = ρ := by
        unfold flatRadius
        rw [ex',fullRay_square,Real.sqrt_sq hρ.le]
      have mem : (fullCut χ a k b c d ρ p.val.2,p.val.2) ∈ fullDomain χ a k b c ρ :=
        (fullCut_spec hc he hs hn hm ha hk hb hr hd' p.val.2).2.1.le
      have e1 : p = ⟨_,mem⟩ := by
        apply core.injective
        rw [hp,← e,ex']
        exact seam d hd' p.val.2
      have cut : p.val.1 = fullCut χ a k b c d ρ p.val.2 :=
        congrArg (fun q : fullDomain χ a k b c ρ => q.val.1) e1
      let φ := (fullAngle x).toReal
      have hφ : (φ : Real.Angle) = p.val.2 := (Real.Angle.coe_toReal _).trans ang
      have pt : fullTailPoint χ a k b c d x = (p.val.1,φ) := by
        unfold fullTailPoint
        change (fullCut χ a k b c d (flatRadius x) (fullAngle x),_) = _
        rw [rad,ang,← cut]
        simp only [φ,ang]
      have ev := inn (by rw [ex',fullRay_square])
      rw [pt] at ev
      have ev' := (core_lift_tendsto hφ).eventually ev
      change ∀ᶠ Y in 𝓝[range (fullCoreMap χ a k b c ρ B)] X, _
      rw [← hp,← core.isInducing.map_nhds_eq,eventually_map]
      filter_upwards [ev'] with q hq
      have hor : articlePregluingVerticalGraphProjection (fullCoreMap χ a k b c ρ B q) =
          fullHorizontal χ a k b c (q.val.1,angleLift φ q.val.2) := by
        unfold fullCoreMap fullHorizontal
        rw [full_projection,← fullRadius_coe,← Real.Angle.cos_coe,← Real.Angle.sin_coe,angleLift_coe]
        rfl
      have pos := (cosh_radius_comparison hc he hs hn hm ha hk hb q.val.1 q.val.2).1
      change s _ = S (articlePregluingVerticalGraphProjection _)
      rw [hor,hq]
      · exact fullModelScale_core core q
      · rw [← hor]
        unfold fullCoreMap
        rw [full_projection,fullRay_square]
        exact pow_le_pow_left₀ pos.le q.property 2
    · have t : Tendsto articlePregluingVerticalGraphProjection (𝓝[E d] X) (𝓝[fullAnnulus ρ] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · rw [← ex]
          exact prc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with Y hY
          obtain ⟨y,hy,rfl⟩ := hY
          change articlePregluingVerticalGraphProjection (articlePregluingVerticalGraphPoint _ y) ∈ _
          rwa [articlePregluingVerticalGraphProjection_point]
      filter_upwards [t.eventually eS,self_mem_nhdsWithin] with Y h1 hY
      obtain ⟨y,hy,rfl⟩ := hY
      have ey : articlePregluingVerticalGraphProjection (flatGraph (f d) y) = y :=
        articlePregluingVerticalGraphProjection_point _ _
      change s _ = S (articlePregluingVerticalGraphProjection _)
      rw [ey] at h1 ⊢
      exact (fullModelScale_collar hc he hs hn hm ha hk hb hr core seam order hd hy).trans h1
  have dis : Disjoint (E 1) (E (-1)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,_,e⟩
    have e1 := congrArg articlePregluingVerticalGraphProjection e
    change articlePregluingVerticalGraphProjection (articlePregluingVerticalGraphPoint _ _) =
      articlePregluingVerticalGraphProjection (articlePregluingVerticalGraphPoint _ _) at e1
    rw [articlePregluingVerticalGraphProjection_point,
      articlePregluingVerticalGraphProjection_point] at e1
    subst y
    have e2 := congrArg (fun X : ExteriorAmbient => X 2) e
    change articlePregluingVerticalGraphPoint _ _ 2 = articlePregluingVerticalGraphPoint _ _ 2 at e2
    rw [articlePregluingVerticalGraphPoint_coord2,articlePregluingVerticalGraphPoint_coord2] at e2
    exact (order x hx).ne e2
  have c1 := closed 1 abs_one
  have c2 := closed (-1) (by norm_num)
  by_cases h1 : X ∈ E 1
  · obtain ⟨x,hx,e⟩ := h1
    obtain ⟨G,hG,a1,a2⟩ := collar 1 (.inl rfl) x hx e
    exact glue hG a1 a2 (away c2 (disjoint_left.mp dis ⟨x,hx,e⟩) _)
  by_cases h2 : X ∈ E (-1)
  · obtain ⟨x,hx,e⟩ := h2
    obtain ⟨G,hG,a1,a2⟩ := collar (-1) (.inr rfl) x hx e
    exact glue hG a1 (away c1 h1 _) a2
  -- interior points of the bridge
  have hC : X ∈ C := (hX.resolve_right h2).resolve_right h1
  obtain ⟨p,rfl⟩ := hC
  let φ := p.val.2.toReal
  have hφ : (φ : Real.Angle) = p.val.2 := Real.Angle.coe_toReal _
  let D : Set Plane := {y | (y.1,(y.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ}
  have e0 : fullLift χ a k b c B (p.val.1,φ) = fullCoreMap χ a k b c ρ B p := by
    unfold fullLift fullCoreMap
    rw [hφ]
  obtain ⟨_,r2⟩ := fullCore_regular hc he hs hn hm ha hk hb B hB hM hz hsize hmatch
    (s := p.val.1) (φ := φ) (by rw [hφ]; exact p.property)
  have lt : Tendsto (fun q : fullDomain χ a k b c ρ => ((q.val.1,angleLift φ q.val.2) : ℝ × ℝ))
      (𝓝 p) (𝓝[D] (p.val.1,φ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨core_lift_tendsto hφ,Eventually.of_forall fun q => ?_⟩
    have h : (q.val.1,(angleLift φ q.val.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ := by
      rw [angleLift_coe]
      exact q.property
    exact h
  have nb := patch_nhds_le (M := C) core.isInducing (Φ := fullLift χ a k b c B) lt
    (Eventually.of_forall fun q => fullLift_angleLift φ q.val) self_mem_nhdsWithin
  have reg : surfaceRegularAt ∞ C s (fullLift χ a k b c B (p.val.1,φ)) := by
    refine surfaceRegularAt.of_parameters (D := D) (φ := fun y => a*Real.cosh y.1) (by simp)
      (fullLift_smooth hc (hS _ (ray_mem_ball ha (hmatch ▸ (full_domain_bounds hc he hs hn hm ha hk hb
        hsize hmatch (p := (p.val.1,(φ : Real.Angle))) (by rw [hφ]; exact p.property)).2.1)))) r2 ?_ (by rw [e0]; exact nb) ?_
    · exact contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp _ contDiffAt_fst)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fullModelScale_core core ⟨_,hy⟩
  rw [e0] at reg
  obtain ⟨G,hG,eG⟩ := reg
  exact glue hG eG (away c1 h1 _) (away c2 h2 _)

end SteklovLean.Realization.Finite.BridgeScale
