module

public import SteklovLean.Realization.Finite.ArticleFullBridgeScale

@[expose] public section

/-! The scale function on a half bridge with its collars, in the sphere chart, up to the
free boundary. It equals `a cosh σ` on the bridge and the horizontal radius of the chart
outside the first interpolation. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Horizontal coordinates of a point in the sphere chart. -/
def chartPlane (X : ExteriorAmbient) : ℝ × ℝ :=
  articlePregluingVerticalGraphProjection (sphereChartInverse X)

theorem chartPlane_chart {Y : ExteriorAmbient} (h : Y.ofLp 0 < 1) :
    chartPlane (sphereChart Y) = articlePregluingVerticalGraphProjection Y ∧
      ContDiffAt ℝ ∞ chartPlane (sphereChart Y) := by
  have hd : 0 < sphereChartDenom Y := by
    unfold sphereChartDenom
    linarith [sq_nonneg ‖Y‖]
  have hne : sphereChart Y + sphereChartXAxis ≠ 0 := by
    intro e
    have e0 := congrArg (fun Z : ExteriorAmbient => Z.ofLp 0) e
    have e1 : (sphereChart Y).ofLp 0 + 1 = 0 := by
      simpa [sphereChartXAxis] using e0
    rw [sphereChart_axis_coord] at e1
    field_simp at e1
    unfold sphereChartDenom at e1
    linarith
  constructor
  · unfold chartPlane
    rw [sphereChartInverse_leftInverse_of_denom_pos _ hd]
  · have h1 : ContDiff ℝ ∞ articlePregluingVerticalGraphProjection := by
      unfold articlePregluingVerticalGraphProjection
      fun_prop
    exact h1.contDiffAt.comp _ ((sphereChartInverse_contDiffAt_of_not_southPole _ hne).of_le le_top)

theorem halfCollar_first {ρ : ℝ} (hsmall : 4*ρ < 1) (hρ : 0 < ρ) {x : ℝ × ℝ}
    (hx : x ∈ halfCollar ρ) : x.1 < 1 := by
  have h := hx.2.2
  unfold articlePregluingRadiusSq at h
  nlinarith [sq_nonneg x.2]

theorem chartPlane_graph {ρ : ℝ} (hsmall : 4*ρ < 1) (hρ : 0 < ρ) (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ}
    (hx : x ∈ halfCollar ρ) :
    chartPlane (chartGraph f x) = x ∧ ContDiffAt ℝ ∞ chartPlane (chartGraph f x) := by
  obtain ⟨h1,h2⟩ := chartPlane_chart (Y := articlePregluingVerticalGraphPoint f x)
    (by rw [articlePregluingVerticalGraphPoint_coord0]; exact halfCollar_first hsmall hρ hx)
  exact ⟨h1.trans (articlePregluingVerticalGraphProjection_point _ _),h2⟩

/-- The scale function on the collar of the end `d` of a half bridge. -/
def halfTailScale (χ : ℝ → ℝ) (a k c ρ d : ℝ) (x : ℝ × ℝ) : ℝ :=
  articlePregluingRadialWeight ρ (2*ρ) x * (a*Real.cosh (tailCoordinates χ a k c d x).1) +
    (1 - articlePregluingRadialWeight ρ (2*ρ) x) * flatRadius x

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c R α ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1)

include hc he hs hn hm ha hk hb in
theorem half_cosh_comparison (s : ℝ) {φ : ℝ} (hφ : |φ| ≤ Real.pi/2) :
    0 < forcedFactor χ a k c s φ ∧ forcedFactor χ a k c s φ/2 ≤ a*Real.cosh s ∧
      a*Real.cosh s ≤ 2*forcedFactor χ a k c s φ := by
  obtain ⟨h1,h2⟩ := abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)
  have h3 := mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem halfCollar_annulus {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) : x ∈ fullAnnulus ρ := hx.2

include hc he hs hn hm ha hk hb hr hd in
theorem halfTailScale_bounds {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    flatRadius x/2 ≤ halfTailScale χ a k c ρ d x ∧
      halfTailScale χ a k c ρ d x ≤ 2*flatRadius x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have r1 := flatRadius_annulus (halfCollar_annulus hx)
  obtain ⟨_,h1,h2,_⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hr hd hx
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  obtain ⟨_,h3,h4⟩ := half_cosh_comparison hc he hs hn hm ha hk' hb (tailCoordinates χ a k c d x).1 h1
  rw [h2] at h3 h4
  change flatRadius x/2 ≤ _ at h3
  change _ ≤ 2*flatRadius x at h4
  obtain ⟨w1,w2⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := ρ) (r₁ := 2*ρ) x
  unfold halfTailScale
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 w1,mul_nonneg (sub_nonneg.mpr w2) (hρ.le.trans r1)]
  · nlinarith [mul_le_mul_of_nonneg_left h4 w1,mul_nonneg (sub_nonneg.mpr w2) (hρ.le.trans r1)]

theorem halfTailScale_outer (hρ : 0 < ρ) {x : ℝ × ℝ} (hx : (2*ρ)^2 ≤ articlePregluingRadiusSq x) :
    halfTailScale χ a k c ρ d x = flatRadius x := by
  unfold halfTailScale
  rw [articlePregluingRadialWeight_eq_zero_of_radiusSq_ge hρ.le (by linarith) x hx]
  ring

theorem halfTailScale_inner (hρ : 0 < ρ) {x : ℝ × ℝ} (hx : articlePregluingRadiusSq x ≤ ρ^2) :
    halfTailScale χ a k c ρ d x = a*Real.cosh (tailCoordinates χ a k c d x).1 := by
  unfold halfTailScale
  rw [articlePregluingRadialWeight_eq_one_of_radiusSq_le hρ.le (by linarith) x hx]
  ring

include hc he hs hn hm ha hk hb hr hd in
/-- The collar scale is regular up to the edges, and its extension at the inner edge
agrees with `a cosh σ` on the bridge. -/
theorem halfTailScale_extension {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ S x ∧ halfTailScale χ a k c ρ d =ᶠ[𝓝[halfCollar ρ] x] S ∧
      ∀ᶠ p in 𝓝 (tailCoordinates χ a k c d x),
        articlePregluingRadiusSq (tailHorizontal χ a (d*k) c p) ≤ ρ^2 →
          S (tailHorizontal χ a (d*k) c p) = a*Real.cosh p.1 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hrad : ContDiffAt ℝ ∞ flatRadius x := by
    have h1 : ContDiffAt ℝ ∞ articlePregluingRadiusSq x := by
      unfold articlePregluingRadiusSq
      fun_prop
    exact h1.sqrt ((sq_pos_of_pos hρ).trans_le hx.2.1).ne'
  have hw : ContDiffAt ℝ ∞ (articlePregluingRadialWeight ρ (2*ρ)) x :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  obtain ⟨g,hg,gl,_,eg⟩ := tailCoordinates_extension hc he hs hn hm ha hk hb hr hd hx
  have hg6 : ContDiffAt ℝ ∞ g x := hg.of_le (by simp)
  refine ⟨fun y => articlePregluingRadialWeight ρ (2*ρ) y * (a*Real.cosh (g y).1) +
    (1 - articlePregluingRadialWeight ρ (2*ρ) y) * flatRadius y,?_,?_,?_⟩
  · exact (hw.mul (contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp x hg6.fst))).add
      ((contDiffAt_const.sub hw).mul hrad)
  · filter_upwards [eg] with y hy
    unfold halfTailScale
    rw [hy]
  · filter_upwards [gl] with p hp hle
    rw [hp,articlePregluingRadialWeight_eq_one_of_radiusSq_le hρ.le (by linarith) _ hle]
    ring

variable (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ)

/-- The core together with the two collar graphs in the sphere chart. -/
def halfModelPatch (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) :
    Set ExteriorAmbient :=
  range (coreMap χ a k c ρ B) ∪ chartGraph (f 1) '' halfCollar ρ ∪
    chartGraph (f (-1)) '' halfCollar ρ

open Classical in
/-- The scale function of a half bridge in the sphere chart. -/
def halfModelScale (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (X : ExteriorAmbient) : ℝ :=
  if h : ∃ p : coreDomain χ a k c ρ, coreMap χ a k c ρ B p = X then
    a*Real.cosh h.choose.val.1
  else if X ∈ chartGraph (f 1) '' halfCollar ρ then halfTailScale χ a k c ρ 1 (chartPlane X)
  else halfTailScale χ a k c ρ (-1) (chartPlane X)

variable {B f} (hsmall : 4*ρ < 1) (core : IsClosedEmbedding (coreMap χ a k c ρ B))

include core in
theorem halfModelScale_core (p : coreDomain χ a k c ρ) :
    halfModelScale χ a k c ρ B f (coreMap χ a k c ρ B p) = a*Real.cosh p.val.1 := by
  have h : ∃ q : coreDomain χ a k c ρ, coreMap χ a k c ρ B q = coreMap χ a k c ρ B p := ⟨p,rfl⟩
  unfold halfModelScale
  rw [dite_eq_left h,core.injective h.choose_spec]

include hc he hs hn hm ha hk hb hr hsmall in
/-- Horizontal coordinates of the points of the core. -/
theorem chartPlane_core (p : coreDomain χ a k c ρ) :
    chartPlane (coreMap χ a k c ρ B p) = ray p.val.2 (forcedFactor χ a k c p.val.1 p.val.2) := by
  have hp := (half_cosh_comparison hc he hs hn hm ha hk hb p.val.1 p.property.1).1
  have h1 : (forcedHalf χ a k c B p.val.1 p.val.2).ofLp 0 < 1 := by
    have h2 := forced_first χ a k c B p.val.1 p.val.2
    have h3 := mul_le_of_le_one_left hp.le (Real.cos_le_one p.val.2)
    have h4 : forcedFactor χ a k c p.val.1 p.val.2 ≤ ρ := p.property.2
    change (forcedHalf χ a k c B p.val.1 p.val.2) 0 < 1
    rw [h2]
    linarith
  refine (chartPlane_chart h1).1.trans ?_
  apply Prod.ext
  · exact (forced_first χ a k c B p.val.1 p.val.2).trans (mul_comm _ _)
  · exact (forced_horizontal true χ a k 0 c B p.val.1 p.val.2).2

variable (seam : ∀ d : ℝ, |d| = 1 → ∀ φ : coreAngles, chartGraph (f d) (ray φ ρ) =
      sphereChart (forcedHalf χ a k c B (tailParam χ a k c d ρ φ) φ))
    (order : Disjoint (chartGraph (f 1) '' halfCollar ρ) (chartGraph (f (-1)) '' halfCollar ρ))

include hc he hs hn hm ha hk hb hr hd core seam hsmall in
/-- A point of the core over the collar lies on the inner circle and is its cut. -/
theorem half_core_collar {p : coreDomain χ a k c ρ} {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ)
    (e : coreMap χ a k c ρ B p = chartGraph (f d) x) :
    x = ray p.val.2 ρ ∧ p.val.1 = tailParam χ a k c d ρ p.val.2 := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hp := (half_cosh_comparison hc he hs hn hm ha hk hb p.val.1 p.property.1).1
  have h := chartPlane_core (B := B) hc he hs hn hm ha hk hb hr hsmall p
  rw [e,(chartPlane_graph hsmall hρ (f d) hx).1] at h
  have h1 := hx.2.1
  rw [h,ray_square] at h1
  have h2 : forcedFactor χ a k c p.val.1 p.val.2 ≤ ρ := p.property.2
  have h3 : forcedFactor χ a k c p.val.1 p.val.2 = ρ := by nlinarith
  rw [h3] at h
  refine ⟨h,?_⟩
  let φ : coreAngles := ⟨p.val.2,abs_le.mp p.property.1⟩
  have mem : (tailParam χ a k c d ρ p.val.2,p.val.2) ∈ coreDomain χ a k c ρ :=
    ⟨p.property.1,(tailParam_spec hc he hs hn hm ha hk hb hr hd p.property.1).2.1.le⟩
  have e1 : p = ⟨_,mem⟩ := by
    apply core.injective
    rw [e,h]
    exact seam d hd φ
  exact congrArg (fun q : coreDomain χ a k c ρ => q.val.1) e1

include hc he hs hn hm ha hk hb hr hsmall core seam order in
theorem halfModelScale_collar (hd : d = 1 ∨ d = -1) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    halfModelScale χ a k c ρ B f (chartGraph (f d) x) = halfTailScale χ a k c ρ d x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have pr := (chartPlane_graph hsmall hρ (f d) hx).1
  by_cases h : ∃ p : coreDomain χ a k c ρ, coreMap χ a k c ρ B p = chartGraph (f d) x
  · obtain ⟨p,hp⟩ := h
    obtain ⟨ex,cut⟩ := half_core_collar hc he hs hn hm ha hk hb hr hd' hsmall core seam hx hp
    rw [← hp,halfModelScale_core core,halfTailScale_inner hρ (by rw [ex,ray_square])]
    have e2 : (tailCoordinates χ a k c d x).1 = d*p.val.1 := by
      unfold tailCoordinates
      rw [ex,ray_square,Real.sqrt_sq hρ.le,ray_half_angle hρ p.property.1,cut]
    rw [e2]
    rcases hd with rfl | rfl <;> simp
  · unfold halfModelScale
    rw [dite_eq_right h,pr]
    rcases hd with rfl | rfl
    · rw [ite_eq_left (mem_image_of_mem _ hx)]
    · rw [ite_eq_right (disjoint_right.mp order (mem_image_of_mem _ hx))]

include hc he hs hn hm ha hk hb hr hsmall core seam order in
theorem halfModelScale_bounds {X : ExteriorAmbient} (hX : X ∈ halfModelPatch χ a k c ρ B f) :
    let r := flatRadius (chartPlane X)
    0 < r ∧ r/2 ≤ halfModelScale χ a k c ρ B f X ∧ halfModelScale χ a k c ρ B f X ≤ 2*r := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have collar (d : ℝ) (hd : d = 1 ∨ d = -1) (x : ℝ × ℝ) (hx : x ∈ halfCollar ρ) :
      let r := flatRadius (chartPlane (chartGraph (f d) x))
      0 < r ∧ r/2 ≤ halfModelScale χ a k c ρ B f (chartGraph (f d) x) ∧
        halfModelScale χ a k c ρ B f (chartGraph (f d) x) ≤ 2*r := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
    rw [halfModelScale_collar hc he hs hn hm ha hk hb hr hsmall core seam order hd hx,
      (chartPlane_graph hsmall hρ (f d) hx).1]
    exact ⟨hρ.trans_le (flatRadius_annulus (halfCollar_annulus hx)),
      halfTailScale_bounds hc he hs hn hm ha hk hb hr hd' hx⟩
  rcases hX with (⟨p,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
  · have h := half_cosh_comparison hc he hs hn hm ha hk hb p.val.1 p.property.1
    have e : flatRadius (chartPlane (coreMap χ a k c ρ B p)) =
        forcedFactor χ a k c p.val.1 p.val.2 := by
      unfold flatRadius
      rw [chartPlane_core hc he hs hn hm ha hk hb hr hsmall,ray_square,Real.sqrt_sq h.1.le]
    rw [halfModelScale_core core,e]
    exact h
  · exact collar 1 (.inl rfl) x hx
  · exact collar (-1) (.inr rfl) x hx

variable (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hmatch : R = 5/2*ρ)
    (closed : ∀ d : ℝ, |d| = 1 → IsClosed (chartGraph (f d) '' halfCollar ρ))

include hc he hs hn hm ha hk hb hr hsmall core seam order hB hM hz hmatch closed in
/-- The scale function is regular on the half bridge with its collars, up to the edges. -/
theorem halfModelScale_regular
    (hS : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) (5/2*ρ), ContDiffAt ℝ ∞ (Function.uncurry B) x) {X : ExteriorAmbient} (hX : X ∈ halfModelPatch χ a k c ρ B f) :
    surfaceRegularAt ∞ (halfModelPatch χ a k c ρ B f) (halfModelScale χ a k c ρ B f) X := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  let C := range (coreMap χ a k c ρ B)
  let E := fun d : ℝ => chartGraph (f d) '' halfCollar ρ
  let s := halfModelScale χ a k c ρ B f
  have away {K : Set ExteriorAmbient} (hK : IsClosed K) (h : X ∉ K) (G : ExteriorAmbient → ℝ) :
      s =ᶠ[𝓝[K] X] G := by
    have e : 𝓝[K] X = ⊥ := by
      rwa [← notMem_closure_iff_nhdsWithin_eq_bot,hK.closure_eq]
    rw [e]
    exact Filter.eventually_bot
  have glue {G : ExteriorAmbient → ℝ} (hG : ContDiffAt ℝ ∞ G X) (h0 : s =ᶠ[𝓝[C] X] G)
      (h1 : s =ᶠ[𝓝[E 1] X] G) (h2 : s =ᶠ[𝓝[E (-1)] X] G) :
      surfaceRegularAt ∞ (halfModelPatch χ a k c ρ B f) s X := by
    refine ⟨G,hG,?_⟩
    change ∀ᶠ Y in 𝓝[(C ∪ E 1) ∪ E (-1)] X, s Y = G Y
    rw [nhdsWithin_union,nhdsWithin_union,eventually_sup,eventually_sup]
    exact ⟨⟨h0,h1⟩,h2⟩
  have collar (d : ℝ) (hd : d = 1 ∨ d = -1) (x : ℝ × ℝ) (hx : x ∈ halfCollar ρ)
      (e : chartGraph (f d) x = X) : ∃ G : ExteriorAmbient → ℝ, ContDiffAt ℝ ∞ G X ∧
        s =ᶠ[𝓝[C] X] G ∧ s =ᶠ[𝓝[E d] X] G := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
    have dd : d*d = 1 := by nlinarith [sq_abs d]
    obtain ⟨ex,prs⟩ := chartPlane_graph hsmall hρ (f d) hx
    rw [e] at ex prs
    obtain ⟨S,hS,eS,inn⟩ := halfTailScale_extension hc he hs hn hm ha hk hb hr hd' hx
    refine ⟨S ∘ chartPlane,ContDiffAt.comp X (g := S) (by rw [ex]; exact hS) prs,?_,?_⟩
    · by_cases hC : X ∈ C
      swap
      · exact away core.isClosed_range hC _
      obtain ⟨p,hp⟩ := hC
      obtain ⟨ex',cut⟩ := half_core_collar hc he hs hn hm ha hk hb hr hd' hsmall core seam hx
        (hp.trans e.symm)
      have pt : tailCoordinates χ a k c d x = (d*p.val.1,p.val.2) := by
        unfold tailCoordinates
        rw [ex',ray_square,Real.sqrt_sq hρ.le,ray_half_angle hρ p.property.1,cut]
      rw [pt] at inn
      have lt : Tendsto (fun q : coreDomain χ a k c ρ => ((d*q.val.1,q.val.2) : ℝ × ℝ)) (𝓝 p)
          (𝓝 (d*p.val.1,p.val.2)) :=
        (show Continuous (fun q : coreDomain χ a k c ρ => ((d*q.val.1,q.val.2) : ℝ × ℝ)) by
          fun_prop).continuousAt
      have ev' := lt.eventually inn
      change ∀ᶠ Y in 𝓝[range (coreMap χ a k c ρ B)] X, _
      rw [← hp,← core.isInducing.map_nhds_eq,eventually_map]
      filter_upwards [ev'] with q hq
      have fac : forcedFactor χ a (d*k) c (d*q.val.1) q.val.2 =
          forcedFactor χ a k c q.val.1 q.val.2 := by
        change forcedRadius true χ a (d*k) 0 c q.val.2 (d*q.val.1) =
          forcedRadius true χ a k 0 c q.val.2 q.val.1
        rw [← forced_reflect he true a k 0 c q.val.2 (d*q.val.1) d hd',← mul_assoc,dd,one_mul]
      have hor : chartPlane (coreMap χ a k c ρ B q) =
          tailHorizontal χ a (d*k) c (d*q.val.1,q.val.2) := by
        rw [chartPlane_core hc he hs hn hm ha hk hb hr hsmall]
        change _ = ray q.val.2 (forcedFactor χ a (d*k) c (d*q.val.1) q.val.2)
        rw [fac]
      have pos := (half_cosh_comparison hc he hs hn hm ha hk hb q.val.1 q.property.1).1
      change s _ = S (chartPlane _)
      rw [hor,hq]
      · refine (halfModelScale_core core q).trans ?_
        rcases hd with rfl | rfl <;> simp
      · rw [← hor,chartPlane_core hc he hs hn hm ha hk hb hr hsmall,ray_square]
        exact pow_le_pow_left₀ pos.le q.property.2 2
    · have t : Tendsto chartPlane (𝓝[E d] X) (𝓝[halfCollar ρ] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have h := prs.continuousAt.tendsto
          rw [ex] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with Y hY
          obtain ⟨y,hy,rfl⟩ := hY
          rwa [(chartPlane_graph hsmall hρ (f d) hy).1]
      filter_upwards [t.eventually eS,self_mem_nhdsWithin] with Y h1 hY
      obtain ⟨y,hy,rfl⟩ := hY
      change s _ = S (chartPlane _)
      rw [(chartPlane_graph hsmall hρ (f d) hy).1] at h1 ⊢
      exact (halfModelScale_collar hc he hs hn hm ha hk hb hr hsmall core seam order hd hy).trans h1
  have c1 := closed 1 abs_one
  have c2 := closed (-1) (by norm_num)
  by_cases h1 : X ∈ E 1
  · obtain ⟨x,hx,e⟩ := h1
    obtain ⟨G,hG,a1,a2⟩ := collar 1 (.inl rfl) x hx e
    exact glue hG a1 a2 (away c2 (disjoint_left.mp order ⟨x,hx,e⟩) _)
  by_cases h2 : X ∈ E (-1)
  · obtain ⟨x,hx,e⟩ := h2
    obtain ⟨G,hG,a1,a2⟩ := collar (-1) (.inr rfl) x hx e
    exact glue hG a1 (away c1 h1 _) a2
  obtain ⟨p,rfl⟩ := (hX.resolve_right h2).resolve_right h1
  obtain ⟨_,r2⟩ := core_immersion hc he hs hn hm ha hk hb B hB hM hz hsize hmatch
    (by linarith) p.property
  have lt : Tendsto (fun q : coreDomain χ a k c ρ => q.val) (𝓝 p) (𝓝[coreDomain χ a k c ρ] p.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun q => q.property⟩
  have nb := patch_nhds_le (M := C) core.isInducing (Φ := sphereChart ∘ forcedLift χ a k c B) lt
    (Eventually.of_forall fun q => rfl) self_mem_nhdsWithin
  have reg : surfaceRegularAt ∞ C s ((sphereChart ∘ forcedLift χ a k c B) p.val) := by
    refine surfaceRegularAt.of_parameters (D := coreDomain χ a k c ρ)
      (φ := fun y => a*Real.cosh y.1) (by simp)
      (core_smooth hc he hs hn hm ha hk hb hsize (by linarith) hS p.property) r2 ?_ nb ?_
    · exact contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp _ contDiffAt_fst)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact halfModelScale_core core ⟨_,hy⟩
  obtain ⟨G,hG,eG⟩ := reg
  exact glue hG eG (away c1 h1 _) (away c2 h2 _)

end SteklovLean.Realization.Finite.BridgeScale
