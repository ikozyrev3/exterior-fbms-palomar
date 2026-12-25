module

public import SteklovLean.Realization.Finite.ArticleCollarBlend
public import SteklovLean.Realization.Finite.ArticleCollarContact
public import SteklovLean.Realization.Finite.ArticleForcedTailInverse
public import SteklovLean.Realization.Finite.ArticleNormalPieces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Normals of the core and of the collars of a half bridge in the sphere chart.
At the lower seam the normal of the core parametrization is opposite to the
upward normal of the collar, at the upper seam it is equal to it. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

theorem halfCollar_uniqueDiff {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (halfCollar ρ) := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hx
  unfold articlePregluingRadiusSq at h2 h3
  let r := √(x.1^2+x.2^2)
  have hr2 : r^2 = x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have hr : ρ ≤ r := Real.le_sqrt_of_sq_le h2
  have hr4 : r ≤ 4*ρ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,h3⟩
  have hr0 : 0 < r := hρ.trans_le hr
  let S : Set Plane := {y | 0 ≤ y.1 ∧ ρ*r ≤ y.1*x.1+y.2*x.2 ∧ y.1^2+y.2^2 ≤ (4*ρ)^2}
  have conv : Convex ℝ S := by
    have c1 : Convex ℝ {y : Plane | 0 ≤ y.1} :=
      convex_halfSpace_ge (f := fun y : Plane => y.1) (LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have c2 : Convex ℝ {y : Plane | ρ*r ≤ y.1*x.1+y.2*x.2} := by
      refine convex_halfSpace_ge (f := fun y : Plane => y.1*x.1+y.2*x.2) ⟨?_,?_⟩ _
      · intro y z; simp; ring
      · intro c y; simp; ring
    have c3 : Convex ℝ {y : Plane | y.1^2+y.2^2 ≤ (4*ρ)^2} := by
      intro y hy z hz s t hs ht hst
      simp only [mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
      have : s*t*((y.1-z.1)^2+(y.2-z.2)^2) ≥ 0 := by positivity
      have e : t = 1-s := by linarith
      subst e
      nlinarith
    exact c1.inter (c2.inter c3)
  have sub : S ⊆ halfCollar ρ := by
    rintro y ⟨g1,g2,g3⟩
    refine ⟨g1,?_,g3⟩
    unfold articlePregluingRadiusSq
    have cs : (y.1*x.1+y.2*x.2)^2 ≤ (y.1^2+y.2^2)*r^2 := by
      rw [hr2]
      nlinarith [sq_nonneg (y.1*x.2-y.2*x.1)]
    have : (ρ*r)^2 ≤ (y.1^2+y.2^2)*r^2 :=
      (pow_le_pow_left₀ (by positivity) g2 2).trans cs
    rw [mul_pow] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have mem : x ∈ S := ⟨h1,by nlinarith,h3⟩
  let z : Plane := (2*ρ*(x.1/r)+ρ/2,2*ρ*(x.2/r))
  have hz : z ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    have u : (x.1/r)^2+(x.2/r)^2 = 1 := by
      field_simp
      linarith
    have u1 : 0 ≤ x.1/r := by positivity
    have u2 : x.1/r ≤ 1 := by nlinarith [sq_nonneg (x.2/r)]
    have e1 : ∀ᶠ y : Plane in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.eventually_const_lt (by simp only [z]; positivity)
    have e2 : ∀ᶠ y : Plane in 𝓝 z, ρ*r < y.1*x.1+y.2*x.2 := by
      have hc : Continuous fun y : Plane => y.1*x.1+y.2*x.2 := by fun_prop
      refine (hc.tendsto z).eventually_const_lt ?_
      have : z.1*x.1+z.2*x.2 = 2*ρ*r + ρ/2*x.1 := by
        simp only [z]
        field_simp
        linear_combination (-4)*hr2
      rw [this]
      have : 0 ≤ ρ/2*x.1 := by positivity
      nlinarith [mul_pos hρ hr0]
    have e3 : ∀ᶠ y : Plane in 𝓝 z, y.1^2+y.2^2 < (4*ρ)^2 := by
      have hc : Continuous fun y : Plane => y.1^2+y.2^2 := by fun_prop
      refine (hc.tendsto z).eventually_lt_const ?_
      have : z.1^2+z.2^2 = 4*ρ^2 + 2*ρ^2*(x.1/r) + ρ^2/4 := by
        simp only [z]
        linear_combination (4*ρ^2)*u
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left u2 (by positivity : 0 ≤ 2*ρ^2),sq_pos_of_pos hρ]
    filter_upwards [e1,e2,e3] with y g1 g2 g3 using ⟨g1.le,g2.le,g3.le⟩
  exact (uniqueDiffWithinAt_convex conv ⟨z,hz⟩ (subset_closure mem)).mono sub

/-- Determinant of a linear map of the plane. -/
def planeDet (A : Plane →L[ℝ] Plane) : ℝ :=
  (A (1,0)).1*(A (0,1)).2 - (A (1,0)).2*(A (0,1)).1

theorem crossOf_comp (D : Plane →L[ℝ] ExteriorAmbient) (A : Plane →L[ℝ] Plane) :
    crossOf (D.comp A) = planeDet A • crossOf D := by
  have h (w : Plane) : D w = w.1 • D (1,0) + w.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  unfold crossOf planeDet
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h (A (1,0)),h (A (0,1)),
    articleAmbientCross_change_frame]

theorem unitCross_comp (D : Plane →L[ℝ] ExteriorAmbient) {A : Plane →L[ℝ] Plane} {d : ℝ}
    (hd : |d| = 1) (h : 0 < d * planeDet A) : unitCross (D.comp A) = d • unitCross D := by
  have hA : |planeDet A| = d * planeDet A := by
    rw [← abs_of_pos h,abs_mul,hd,one_mul]
  have h0 : planeDet A ≠ 0 := by
    rintro h0
    rw [h0,mul_zero] at h
    exact lt_irrefl _ h
  have dd : d*d = 1 := by nlinarith [sq_abs d]
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at dd
  unfold unitCross
  rw [crossOf_comp,norm_smul,Real.norm_eq_abs,hA,smul_smul,smul_smul]
  congr 1
  rw [mul_inv,mul_inv]
  field_simp
  linear_combination -‖crossOf D‖⁻¹*dd

/-- The height over the half annulus extends to a function of class `C⁶` near each
point of the closed half annulus. -/
def edgeRegular (ρ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ halfAnnulus ρ, ∃ H : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 H x ∧ h =ᶠ[𝓝[halfAnnulus ρ] x] H

/-- The plateau over the closed half collar extends to a function of class `C⁶` near
each of its points. -/
def collarRegular (ρ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ halfCollar ρ, ∃ H : ℝ × ℝ → ℝ, ContDiffAt ℝ 6 H x ∧ h =ᶠ[𝓝[halfCollar ρ] x] H

/-- Only the restriction of the plateau to the half collar enters the collar. -/
theorem interpolation_plateau_congr {ρ : ℝ} (tail outer : ℝ × ℝ → ℝ) {plateau H : ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (e : plateau =ᶠ[𝓝[halfCollar ρ] x] H) :
    articlePregluingThreeStageInterpolation ρ tail plateau outer =ᶠ[𝓝[halfCollar ρ] x]
      articlePregluingThreeStageInterpolation ρ tail H outer := by
  filter_upwards [e] with y hy
  simp only [articlePregluingThreeStageInterpolation,articlePregluingOuterInterpolation,
    articlePregluingGraphBlend,hy]

theorem chartGraph_congr {h h' : ℝ × ℝ → ℝ} {l : Filter (ℝ × ℝ)} (e : h =ᶠ[l] h') :
    chartGraph h =ᶠ[l] chartGraph h' := by
  filter_upwards [e] with y hy
  unfold chartGraph articlePregluingVerticalGraphPoint
  rw [hy]

/-- Only the restriction of the outer height to the half annulus enters the collar. -/
theorem edgeRegular.interpolation {ρ : ℝ} {outer : ℝ × ℝ → ℝ} (h : edgeRegular ρ outer)
    (hρ : 0 < ρ) (tail plateau : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    ∃ H : ℝ × ℝ → ℝ, ((3*ρ)^2 ≤ articlePregluingRadiusSq x → ContDiffAt ℝ 6 H x ∧
        outer =ᶠ[𝓝[halfAnnulus ρ] x] H) ∧
      articlePregluingThreeStageInterpolation ρ tail plateau outer =ᶠ[𝓝[halfCollar ρ] x]
        articlePregluingThreeStageInterpolation ρ tail plateau H := by
  by_cases hc : (3*ρ)^2 ≤ articlePregluingRadiusSq x
  · obtain ⟨H,hH,e⟩ := h x (halfCollar_outer hρ hx hc)
    refine ⟨H,fun _ => ⟨hH,e⟩,?_⟩
    filter_upwards [(eventually_nhdsWithin_iff.mp e).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with y hy hyc
    have : articlePregluingOuterInterpolation ρ plateau outer y =
        articlePregluingOuterInterpolation ρ plateau H y := by
      rcases le_total ((3*ρ)^2) (articlePregluingRadiusSq y) with h1 | h1
      · have h2 := hy (halfCollar_outer hρ hyc h1)
        unfold articlePregluingOuterInterpolation articlePregluingGraphBlend
        rw [h2]
      · exact (articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ h1).trans
          (articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ h1).symm
    unfold articlePregluingThreeStageInterpolation
    unfold articlePregluingGraphBlend at this ⊢
    simp only [this]
  · exact ⟨outer,fun h => (hc h).elim,EventuallyEq.rfl⟩

section Tail
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ s R α ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24)

include hc he hs hn hm ha hk hb in
/-- The horizontal map of a bridge tail preserves the orientation of the plane. -/
theorem tailHorizontal_det (hφ : |φ| ≤ Real.pi/2) (ht : 1 ≤ s) :
    DifferentiableAt ℝ (tailHorizontal χ a k c) (s,φ) ∧
      0 < planeDet (fderiv ℝ (tailHorizontal χ a k c) (s,φ)) := by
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
  have hpos : 0 < r (s,φ) := by
    change 0 < forcedFactor χ a k c s φ
    linarith [(abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s,φ) :=
    hasFDerivAt_snd
  have H : HasFDerivAt (tailHorizontal χ a k c)
      ((r (s,φ) • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.cos φ • fderiv ℝ r (s,φ)).prod
        (r (s,φ) • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin φ • fderiv ℝ r (s,φ)))
      (s,φ) :=
    (hd.hasFDerivAt.mul h2.cos).prodMk (hd.hasFDerivAt.mul h2.sin)
  refine ⟨H.differentiableAt,?_⟩
  rw [H.fderiv]
  have := Real.sin_sq_add_cos_sq φ
  have e : planeDet ((r (s,φ) • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
      Real.cos φ • fderiv ℝ r (s,φ)).prod
        (r (s,φ) • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin φ • fderiv ℝ r (s,φ))) =
      r (s,φ) * (fderiv ℝ r (s,φ)) (1,0) := by
    simp [planeDet]
    linear_combination (r (s,φ) * (fderiv ℝ r (s,φ)) (1,0)) * this
  rw [e]
  positivity


variable (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hmatch : R = 5/2*ρ)
    (hr : a*(Real.cosh 1+1) ≤ ρ) (hsmall : 4*ρ < 1)

/-- The core parametrization in the sphere chart. -/
def coreLift (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) : Plane → ExteriorAmbient :=
  sphereChart ∘ forcedLift χ a k c B

include hc he hs hn hm ha hk hb hB hM hz hmatch hr hsmall in
/-- The continuous unit normal of the core. -/
theorem core_unitNormal (emb : IsClosedEmbedding (coreMap χ a k c ρ B)) :
    ∃ ν, unitNormalOn (forcedPatch χ a k c ρ B) ν ∧ ∀ p ∈ coreDomain χ a k c ρ,
      ν (coreLift χ a k c B p) = unitCross (fderiv ℝ (coreLift χ a k c B) p) := by
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have hρ : 0 < ρ := by linarith
  have reg (p) (hp : p ∈ coreDomain χ a k c ρ) :=
    core_immersion hc he hs hn hm ha hk hb B hB hM hz hsize hmatch (by linarith) hp
  have im : coreLift χ a k c B '' coreDomain χ a k c ρ = forcedPatch χ a k c ρ B := by
    rw [← coreMap_range,image_eq_range]
    rfl
  rw [← im]
  exact unitNormalOn_image (K := coreDomain χ a k c ρ) (f := coreLift χ a k c B) emb.isEmbedding
    (fun p hp => ((reg p hp).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp => (reg p hp).2)
    (fun p hp => ((reg p hp).1.continuousAt_fderiv (by norm_num)).continuousWithinAt)

include hc he hs hn hm ha hk hb hB hmatch hr hsmall in
/-- The continuous upward unit normal of a collar. -/
theorem collar_unitNormal (hd : |d| = 1) {plateau outer : Plane → ℝ}
    (hpl : collarRegular ρ plateau)
    (ho : edgeRegular ρ outer) :
    let h := articlePregluingThreeStageInterpolation ρ (tailHeight χ a k c d B) plateau outer
    IsClosedEmbedding (collarMap ρ h) →
    (∀ x ∈ halfCollar ρ, HasFDerivWithinAt (chartGraph h)
      (fderivWithin ℝ (chartGraph h) (halfCollar ρ) x) (halfCollar ρ) x) ∧
    ∃ ν, unitNormalOn (collarImage ρ h) ν ∧ ∀ x ∈ halfCollar ρ,
      ν (chartGraph h x) = unitCross (fderivWithin ℝ (chartGraph h) (halfCollar ρ) x) := by
  intro h emb
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have un := halfCollar_uniqueDiff hρ
  have ext (x) (hx : x ∈ halfCollar ρ) : ∃ E : Plane → ExteriorAmbient, ContDiffAt ℝ 6 E x ∧
      Function.Injective (fderiv ℝ E x) ∧ chartGraph h =ᶠ[𝓝[halfCollar ρ] x] E := by
    obtain ⟨Pl,hPl,ePl⟩ := hpl x hx
    obtain ⟨H,hH,eH'⟩ := ho.interpolation hρ (tailHeight χ a k c d B) Pl hx
    have eH := (interpolation_plateau_congr (tailHeight χ a k c d B) outer ePl).trans eH'
    obtain ⟨E,h1,h2,h3,_⟩ := collar_chart_immersion hc he hs hn hm ha hk hb hr hd B
      hB hmatch hx hsmall hPl (fun h => (hH h).1)
    refine ⟨E,h1,h2,?_⟩
    filter_upwards [eH,h3] with y e1 e2
    rw [← e2]
    change sphereChart _ = sphereChart _
    unfold articlePregluingVerticalGraphPoint
    rw [show h y = _ from e1]
  have cd : ContDiffOn ℝ 6 (chartGraph h) (halfCollar ρ) := by
    intro x hx
    obtain ⟨E,hE,_,eq⟩ := ext x hx
    exact hE.contDiffWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin hx)
  have hD (x) (hx : x ∈ halfCollar ρ) :=
    ((cd x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  refine ⟨hD,?_⟩
  exact unitNormalOn_image (K := halfCollar ρ) (f := chartGraph h) emb.isEmbedding hD
    (fun x hx => by
      obtain ⟨E,hE,inj,eq⟩ := ext x hx
      have h1 : fderivWithin ℝ (chartGraph h) (halfCollar ρ) x = fderiv ℝ E x := by
        have eq' : chartGraph h =ᶠ[𝓝[halfCollar ρ] x] E := eq
        rw [eq'.fderivWithin_eq (eq'.self_of_nhdsWithin hx)]
        exact fderivWithin_eq_fderiv (un x hx) (hE.differentiableAt (by norm_num))
      rw [h1]
      exact inj)
    (cd.continuousOn_fderivWithin un (by norm_num))

include hc he hs hn hm ha hk hb hB hmatch hr hsmall in
/-- The signed seam identity: at the seam the normal of the core is `d` times the
upward normal of the collar with sign `d`. -/
theorem seam_unitCross (hd : |d| = 1) {plateau outer : Plane → ℝ} {x : Plane}
    (hx : x ∈ halfCollar ρ) (hcut : articlePregluingRadiusSq x = ρ^2)
    (hpl : collarRegular ρ plateau) :
    let h := articlePregluingThreeStageInterpolation ρ (tailHeight χ a k c d B) plateau outer
    let q := tailCoordinates χ a k c d x
    DifferentiableWithinAt ℝ (chartGraph h) (halfCollar ρ) x →
    chartGraph h x = coreLift χ a k c B (d*q.1,q.2) ∧ (d*q.1,q.2) ∈ coreDomain χ a k c ρ ∧
    unitCross (fderiv ℝ (coreLift χ a k c B) (d*q.1,q.2)) =
      d • unitCross (fderivWithin ℝ (chartGraph h) (halfCollar ρ) x) := by
  intro h q diff
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have un := halfCollar_uniqueDiff hρ
  have dd : d*d = 1 := by nlinarith [sq_abs d]
  obtain ⟨G,hG,eG,hp⟩ := tailHeight_extension hc he hs hn hm ha hk hb hr hd B hB hmatch hx
    (by rw [hcut]; nlinarith)
  obtain ⟨q1,q2,q3,q4⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hr hd hx
  change 1 < q.1 at q1
  change |q.2| ≤ Real.pi/2 at q2
  change forcedFactor χ a (d*k) c q.1 q.2 = _ at q3
  change tailHorizontal χ a (d*k) c q = x at q4
  have hk' : a*(14+3*|d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  have x1 : x.1 < 1 := by
    unfold articlePregluingRadiusSq at hcut
    nlinarith [sq_nonneg x.2]
  obtain ⟨regG,_⟩ := graph_chart_regular hG x1
  change ContDiffAt ℝ 6 (chartGraph G) x at regG
  -- the core through the graph of the tail
  let T : Plane →L[ℝ] Plane := (d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have Tval (y : Plane) : T y = (d*y.1,y.2) := by simp [T]
  have TT (y : Plane) : T (T y) = y := by
    rw [Tval,Tval]
    exact Prod.ext (by simp only; rw [← mul_assoc,dd,one_mul]) rfl
  have q0 : T (T q) = q := TT q
  have local_eq : coreLift χ a k c B =ᶠ[𝓝 (T q)]
      chartGraph G ∘ tailHorizontal χ a (d*k) c ∘ T := by
    have lim : Tendsto T (𝓝 (T q)) (𝓝 q) := by
      have := T.continuous.tendsto (T q)
      rwa [q0] at this
    filter_upwards [lim.eventually hp] with y hy
    change sphereChart (forcedLift χ a k c B y) =
      sphereChart (articlePregluingVerticalGraphPoint G (tailHorizontal χ a (d*k) c (T y)))
    rw [hy]
    congr 1
    change forcedHalf χ a k c B y.1 y.2 = forcedHalf χ a k c B (d*(T y).1) (T y).2
    rw [Tval]
    simp only
    rw [← mul_assoc,dd,one_mul]
  obtain ⟨dA,pA⟩ := tailHorizontal_det hc he hs hn hm ha hk' hb q2 q1.le
  have DG := (regG.differentiableAt (by norm_num)).hasFDerivAt
  have D1 : HasFDerivAt (tailHorizontal χ a (d*k) c ∘ T)
      ((fderiv ℝ (tailHorizontal χ a (d*k) c) q).comp T) (T q) :=
    HasFDerivAt.comp (T q) (by rw [q0]; exact dA.hasFDerivAt) T.hasFDerivAt
  have val : (tailHorizontal χ a (d*k) c ∘ T) (T q) = x := by
    change tailHorizontal χ a (d*k) c (T (T q)) = x
    rw [q0,q4]
  have D2 : HasFDerivAt (coreLift χ a k c B) ((fderiv ℝ (chartGraph G) x).comp
      ((fderiv ℝ (tailHorizontal χ a (d*k) c) q).comp T)) (T q) :=
    (HasFDerivAt.comp (T q) (by rw [val]; exact DG) D1).congr_of_eventuallyEq local_eq
  have eT : (d*q.1,q.2) = T q := (Tval q).symm
  -- the collar has the derivative of the tail graph
  have tail0 : tailHeight χ a k c d B x = G x := eG.self_of_nhdsWithin hx
  have gc : ContinuousWithinAt G (halfCollar ρ) x := hG.continuousAt.continuousWithinAt
  have tc : ContinuousWithinAt (tailHeight χ a k c d B) (halfCollar ρ) x :=
    gc.congr_of_eventuallyEq eG tail0
  have plc : ContinuousWithinAt plateau (halfCollar ρ) x := by
    obtain ⟨Pl,hPl,ePl⟩ := hpl x hx
    exact hPl.continuousAt.continuousWithinAt.congr_of_eventuallyEq ePl (ePl.self_of_nhdsWithin hx)
  obtain ⟨h0,h1⟩ := collar_inner_contact (outer := outer) hρ hcut
    (plc.isBigO_one ℝ) (tc.isBigO_one ℝ)
  have h2 : (fun y => h y - G y) =o[𝓝[halfCollar ρ] x] fun y => y-x :=
    h1.congr' (eG.mono fun y hy => by change h y - _ = _; rw [hy]) EventuallyEq.rfl
  have hh : h x = G x := h0.trans tail0
  have hden : sphereChartDenom (articlePregluingVerticalGraphPoint G x) ≠ 0 := by
    apply ne_of_gt
    unfold sphereChartDenom
    rw [articlePregluingVerticalGraphPoint_coord0]
    nlinarith [sq_nonneg ‖articlePregluingVerticalGraphPoint G x‖]
  have h3 := chartGraph_contact hh h2 gc hden
  have ev : chartGraph h x = chartGraph G x := by
    unfold chartGraph articlePregluingVerticalGraphPoint
    rw [hh]
  have DW : HasFDerivWithinAt (chartGraph h) (fderiv ℝ (chartGraph G) x) (halfCollar ρ) x := by
    have h4 := DG.hasFDerivWithinAt (s := halfCollar ρ)
    refine HasFDerivWithinAt.of_isLittleO ((h3.add h4.isLittleO).congr_left fun y => ?_)
    rw [ev]
    abel
  have eD : fderivWithin ℝ (chartGraph h) (halfCollar ρ) x = fderiv ℝ (chartGraph G) x :=
    DW.fderivWithin (un x hx)
  rw [eT]
  refine ⟨?_,?_,?_⟩
  · rw [ev,local_eq.self_of_nhds]
    change _ = chartGraph G ((tailHorizontal χ a (d*k) c ∘ T) (T q))
    rw [val]
  · rw [Tval]
    refine ⟨q2,?_⟩
    change forcedFactor χ a k c (d*q.1) q.2 ≤ ρ
    have : forcedFactor χ a k c (d*q.1) q.2 = forcedFactor χ a (d*k) c q.1 q.2 :=
      forced_reflect he true a k 0 c q.2 q.1 d hd
    rw [this,q3,hcut,Real.sqrt_sq hρ.le]
  · rw [D2.fderiv,eD]
    refine unitCross_comp _ hd ?_
    have : planeDet ((fderiv ℝ (tailHorizontal χ a (d*k) c) q).comp T) =
        d * planeDet (fderiv ℝ (tailHorizontal χ a (d*k) c) q) := by
      have e1 : T (1,0) = d • (1,0) := by rw [Tval]; simp
      have e2 : T (0,1) = (0,1) := by rw [Tval]; simp
      unfold planeDet
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e1,e2,map_smul]
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [this,← mul_assoc,dd,one_mul]
    exact pA

end Tail

end SteklovLean.Realization.Finite.BridgeScale
