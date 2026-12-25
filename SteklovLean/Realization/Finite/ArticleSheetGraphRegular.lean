module

public import SteklovLean.Realization.Finite.ArticleCollarContact
public import SteklovLean.Realization.Finite.ArticleStackingCollarGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The height of a sheet over the interpolation half annulus of a bridge is of
class `C⁶` up to the edges of the annulus: it extends to a full neighbourhood of
every point. -/
noncomputable section
open Set Filter Topology Metric Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
private abbrev Plane := ℝ × ℝ

theorem halfRing_uniqueDiff {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h01 : r₀ < r₁) :
    UniqueDiffOn ℝ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1^2+x.2^2 ∈ Icc (r₀^2) (r₁^2)} := by
  rintro x ⟨h1,h2,h3⟩
  let r := √(x.1^2+x.2^2)
  have hr2 : r^2 = x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have hr : r₀ ≤ r := Real.le_sqrt_of_sq_le h2
  have hr0 : 0 < r := h0.trans_le hr
  have h1' : 0 < r₁ := h0.trans h01
  let S : Set Plane := {y | 0 ≤ y.1 ∧ r₀*r ≤ y.1*x.1+y.2*x.2 ∧ y.1^2+y.2^2 ≤ r₁^2}
  have conv : Convex ℝ S := by
    have c1 : Convex ℝ {y : Plane | 0 ≤ y.1} :=
      convex_halfSpace_ge (f := fun y : Plane => y.1) (LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have c2 : Convex ℝ {y : Plane | r₀*r ≤ y.1*x.1+y.2*x.2} := by
      refine convex_halfSpace_ge (f := fun y : Plane => y.1*x.1+y.2*x.2) ⟨?_,?_⟩ _
      · intro y z; simp; ring
      · intro c y; simp; ring
    have c3 : Convex ℝ {y : Plane | y.1^2+y.2^2 ≤ r₁^2} := by
      intro y hy z hz s t hs ht hst
      simp only [mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
      have : s*t*((y.1-z.1)^2+(y.2-z.2)^2) ≥ 0 := by positivity
      have e : t = 1-s := by linarith
      subst e
      nlinarith
    exact c1.inter (c2.inter c3)
  have sub : S ⊆ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1^2+x.2^2 ∈ Icc (r₀^2) (r₁^2)} := by
    rintro y ⟨g1,g2,g3⟩
    refine ⟨g1,?_,g3⟩
    have cs : (y.1*x.1+y.2*x.2)^2 ≤ (y.1^2+y.2^2)*r^2 := by
      rw [hr2]
      nlinarith [sq_nonneg (y.1*x.2-y.2*x.1)]
    have : (r₀*r)^2 ≤ (y.1^2+y.2^2)*r^2 := (pow_le_pow_left₀ (by positivity) g2 2).trans cs
    rw [mul_pow] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have mem : x ∈ S := ⟨h1,by nlinarith,h3⟩
  let m := (r₀+r₁)/2
  let e := (r₁-r₀)/4
  have he : 0 < e := by unfold e; linarith
  have hm : r₀ < m := by unfold m; linarith
  have hme : m+e < r₁ := by unfold m e; linarith
  let z : Plane := (m*(x.1/r)+e,m*(x.2/r))
  have hz : z ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    have u : (x.1/r)^2+(x.2/r)^2 = 1 := by
      field_simp
      linarith
    have u1 : 0 ≤ x.1/r := by positivity
    have u2 : x.1/r ≤ 1 := by nlinarith [sq_nonneg (x.2/r)]
    have hm0 : 0 < m := h0.trans hm
    have e1 : ∀ᶠ y : Plane in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.eventually_const_lt (by simp only [z]; positivity)
    have e2 : ∀ᶠ y : Plane in 𝓝 z, r₀*r < y.1*x.1+y.2*x.2 := by
      have hc : Continuous fun y : Plane => y.1*x.1+y.2*x.2 := by fun_prop
      refine (hc.tendsto z).eventually_const_lt ?_
      have h4 : (x.1/r)*x.1+(x.2/r)*x.2 = r := by
        field_simp
        linarith
      have : z.1*x.1+z.2*x.2 = m*r + e*x.1 := by
        simp only [z]
        linear_combination m*h4
      rw [this]
      have : 0 ≤ e*x.1 := by positivity
      nlinarith [mul_lt_mul_of_pos_right hm hr0]
    have e3 : ∀ᶠ y : Plane in 𝓝 z, y.1^2+y.2^2 < r₁^2 := by
      have hc : Continuous fun y : Plane => y.1^2+y.2^2 := by fun_prop
      refine (hc.tendsto z).eventually_lt_const ?_
      have : z.1^2+z.2^2 = m^2 + 2*m*e*(x.1/r) + e^2 := by
        simp only [z]
        linear_combination (m^2)*u
      rw [this]
      have h5 : 2*m*e*(x.1/r) ≤ 2*m*e := mul_le_of_le_one_right (by positivity) u2
      nlinarith [pow_lt_pow_left₀ hme (by positivity) (two_ne_zero)]
    filter_upwards [e1,e2,e3] with y g1 g2 g3 using ⟨g1.le,g2.le,g3.le⟩
  exact (uniqueDiffWithinAt_convex conv ⟨z,hz⟩ (subset_closure mem)).mono sub

theorem halfAnnulus_uniqueDiff {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (halfAnnulus ρ) := by
  have e : halfAnnulus ρ = {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1^2+x.2^2 ∈ Icc ((3*ρ)^2) ((4*ρ)^2)} := by
    ext x
    have hp := physicalRadiusFlatDisplacement_nonneg x
    have hs := physicalRadiusFlatDisplacement_sq x
    change (0 ≤ x.1 ∧ _ ∧ _) ↔ (0 ≤ x.1 ∧ _ ∧ _)
    rw [← hs,sq_le_sq₀ (by positivity) hp,sq_le_sq₀ hp (by positivity)]
  rw [e]
  exact halfRing_uniqueDiff (by positivity) (by linarith)

/-- A regular map with a Lipschitz section over a set with unique derivatives is a
local diffeomorphism, and the section is the restriction of the local inverse. -/
theorem section_regular {A : Set (ℝ × ℝ)} {y₀ : ℝ × ℝ} (hA : UniqueDiffWithinAt ℝ A y₀)
    (hy : y₀ ∈ A) {P g : ℝ × ℝ → ℝ × ℝ} (hP : ContDiffAt ℝ 6 P (g y₀)) {L : ℝ}
    (hL : ∀ᶠ y in 𝓝[A] y₀, ‖g y - g y₀‖ ≤ L*‖y-y₀‖) (hs : ∀ᶠ y in 𝓝[A] y₀, P (g y) = y) :
    ∃ I : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ 6 I y₀ ∧ I y₀ = g y₀ ∧ (∀ᶠ y in 𝓝[A] y₀, g y = I y) ∧
      ∀ᶠ y in 𝓝 y₀, P (I y) = y := by
  let D := fderiv ℝ P (g y₀)
  have hD : HasFDerivAt P D (g y₀) := (hP.differentiableAt (by norm_num)).hasFDerivAt
  have h0 : P (g y₀) = y₀ := hs.self_of_nhdsWithin hy
  have big : (fun y => g y - g y₀) =O[𝓝[A] y₀] fun y => y-y₀ := IsBigO.of_bound L hL
  have lim : Tendsto g (𝓝[A] y₀) (𝓝 (g y₀)) := by
    have h1 : Tendsto (fun y : Plane => y-y₀) (𝓝[A] y₀) (𝓝 0) := by
      have : Tendsto (fun y : Plane => y-y₀) (𝓝 y₀) (𝓝 (y₀-y₀)) :=
        (continuous_id.sub continuous_const).tendsto y₀
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_sub_nhds_zero_iff.mp (big.trans_tendsto h1)
  have small : (fun y => y - y₀ - D (g y - g y₀)) =o[𝓝[A] y₀] fun y => y-y₀ := by
    have h1 := (hD.isLittleO.comp_tendsto lim).trans_isBigO big
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [hs] with y e
    simp only [Function.comp_apply,e,h0]
  have sur : LinearMap.range D.toLinearMap = ⊤ := by
    by_contra hne
    obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let l' : Plane →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
    have k (v) : l' (D v) = 0 := hker ⟨v,rfl⟩
    have h1 : HasFDerivWithinAt l' (0 : Plane →L[ℝ] ℝ) A y₀ := by
      refine HasFDerivWithinAt.of_isLittleO ?_
      refine ((l'.isBigO_comp _ _).trans_isLittleO small).congr_left fun y => ?_
      rw [map_sub,k,map_sub,zero_apply]
    have h2 : l' = 0 := hA.eq l'.hasFDerivWithinAt h1
    exact hl (LinearMap.ext fun v => DFunLike.congr_fun h2 v)
  have inj : Function.Injective D.toLinearMap :=
    LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp sur)
  let i := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj) sur
  have hi : HasFDerivAt P (i : Plane →L[ℝ] Plane) (g y₀) := hD
  have st := hP.hasStrictFDerivAt' hi (by norm_num)
  refine ⟨st.localInverse P i (g y₀),?_,?_,?_,?_⟩
  · have := hP.to_localInverse hi (by norm_num)
    rwa [h0] at this
  · have := st.localInverse_apply_image
    rwa [h0] at this
  · filter_upwards [lim.eventually st.eventually_left_inverse,hs] with y e1 e2
    rw [e2] at e1
    exact e1.symm
  · have := st.eventually_right_inverse
    rwa [h0] at this

/-- Inverse stereographic coordinates in an orthonormal frame. -/
def framedCoord (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Z : ExteriorAmbient) :
    ExteriorAmbient := sphereChartInverse (L.symm Z)

theorem framedCoord_ne {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z : ExteriorAmbient}
    (h : horizontalCoord (framedCoord L Z) ≠ 0) : L.symm Z + sphereChartXAxis ≠ 0 := by
  intro he
  apply h
  change ((sphereChartInverse (L.symm Z)).ofLp 0,(sphereChartInverse (L.symm Z)).ofLp 1) = 0
  simp [sphereChartInverse,he]

theorem framedCoord_regular {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z : ExteriorAmbient}
    (h : horizontalCoord (framedCoord L Z) ≠ 0) : ContDiffAt ℝ 6 (framedCoord L) Z := by
  have h1 := (sphereChartInverse_contDiffAt_of_not_southPole _ (framedCoord_ne h)).of_le
    (m := 6) (by simp)
  exact ContDiffAt.comp (g := sphereChartInverse) (f := L.symm) Z h1
    L.symm.contDiff.contDiffAt

theorem framed_chart {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {Z : ExteriorAmbient}
    (h : horizontalCoord (framedCoord L Z) ≠ 0) (H : Plane → ℝ)
    (e : H (horizontalCoord (framedCoord L Z)) = (framedCoord L Z).ofLp 2) :
    L (chartGraph H (horizontalCoord (framedCoord L Z))) = Z := by
  have hp : articlePregluingVerticalGraphPoint H (horizontalCoord (framedCoord L Z)) =
      sphereChartInverse (L.symm Z) := by
    have h0 : (horizontalCoord (framedCoord L Z)).1 = (sphereChartInverse (L.symm Z)).ofLp 0 := rfl
    have h1 : (horizontalCoord (framedCoord L Z)).2 = (sphereChartInverse (L.symm Z)).ofLp 1 := rfl
    have h2 : H (horizontalCoord (framedCoord L Z)) = (sphereChartInverse (L.symm Z)).ofLp 2 := e
    ext k
    fin_cases k <;> simp [articlePregluingVerticalGraphPoint,h0,h1,h2]
  unfold chartGraph
  rw [hp,sphereChart_rightInverse _ (framedCoord_ne h),LinearIsometryEquiv.apply_symm_apply]

/-- A sheet over the interpolation half annulus of a boundary mark `θ` as a graph in the
sphere chart of the orthonormal frame `L`. The base map is close to `c⁻¹` times the identity. -/
structure framedGraph {c : ℝ} (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (ρ : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) (g : ℝ × ℝ → HalfCylinder (Real.artanh c))
    (h : ℝ × ℝ → ℝ) : Prop where
  lipschitz : LipschitzOnWith 8 g (halfAnnulus ρ)
  base_lift : ∀ y ∈ halfAnnulus ρ, ‖collarLift θ (g y)‖ ≤ 3
  near_identity : ∀ x ∈ halfAnnulus ρ, ∀ y ∈ halfAnnulus ρ,
    ‖y - x - c • (collarLift θ (g y) - collarLift θ (g x))‖ ≤
      1/8*‖collarLift θ (g y) - collarLift θ (g x)‖
  horizontal : ∀ y ∈ halfAnnulus ρ, horizontalCoord (framedCoord L (outerSheet c f (g y))) = y
  graph : ∀ y ∈ halfAnnulus ρ, L (chartGraph h y) = outerSheet c f (g y)

theorem stackSheetGraph.framed {θ : Real.Angle} {b p ρ : ℝ} {f : stackCylinder → ℝ}
    {S : Set stackCylinder} {g : Plane → stackCylinder} {h : Plane → ℝ}
    (G : stackSheetGraph θ b p ρ f S g h) (hsmall : 4*ρ < 1) :
    framedGraph θ (stackFrame θ b p) ρ f g h where
  lipschitz := G.lipschitz_base.weaken (by norm_num)
  base_lift y hy := (G.base_lift y hy).trans (by linarith)
  near_identity x hx y hy := (G.near_identity x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  horizontal y hy := by
    have e : stackCutFrame θ b p = (stackFrame θ b p).symm := by
      funext Z
      symm
      rw [LinearIsometryEquiv.symm_apply_eq,stackFrame_cutFrame]
    have h1 := G.horizontal y hy
    unfold stackCollarCoord at h1
    rw [e] at h1
    exact h1
  graph := G.graph

/-- Local lift of a cylinder valued map. -/
def cylinderLift {c : ℝ} (q₀ q : HalfCylinder (Real.artanh c)) : ℝ × ℝ :=
  ((q.1 : ℝ),Real.Angle.toReal q₀.2+Real.Angle.toReal (q.2-q₀.2))

theorem cylinderLift_coe {c : ℝ} (q₀ q : HalfCylinder (Real.artanh c)) :
    ((⟨(cylinderLift q₀ q).1,q.1.property⟩,((cylinderLift q₀ q).2 : AddCircle (2*Real.pi))) :
      HalfCylinder (Real.artanh c)) = q := by
  refine Prod.ext rfl ?_
  change ((Real.Angle.toReal q₀.2+Real.Angle.toReal (q.2-q₀.2) : ℝ) : AddCircle (2*Real.pi)) = q.2
  rw [AddCircle.coe_add,show ((Real.Angle.toReal q₀.2 : ℝ) : AddCircle (2*Real.pi)) = q₀.2 from
      Real.Angle.coe_toReal _,show ((Real.Angle.toReal (q.2-q₀.2) : ℝ) : AddCircle (2*Real.pi)) =
      q.2-q₀.2 from Real.Angle.coe_toReal _,add_sub_cancel]

theorem cylinderLift_dist {c : ℝ} (q₀ q : HalfCylinder (Real.artanh c)) :
    ‖cylinderLift q₀ q - cylinderLift q₀ q₀‖ = dist q q₀ := by
  let t := Real.Angle.toReal (q.2-q₀.2)
  have ht : (t : AddCircle (2*Real.pi)) = q.2-q₀.2 := Real.Angle.coe_toReal _
  have hb : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
  have hn : ‖(t : AddCircle (2*Real.pi))‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) Real.two_pi_pos.ne').2
      (by rw [abs_of_pos Real.two_pi_pos]; linarith)
  have h0 : Real.Angle.toReal (q₀.2-q₀.2) = 0 := by
    rw [sub_self]; exact Real.Angle.toReal_zero
  rw [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,dist_eq_norm q.2,← ht,hn]
  simp only [cylinderLift,h0,Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs]
  congr 2
  change _ + t - _ = t
  ring

/-- A sheet graph over the half annulus extends, near every point of the closed
half annulus, to a graph of class `C⁶` which parametrizes the immersed extension of
the sheet. -/
theorem framedGraph.regular {c : ℝ} {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    {ρ : ℝ} {f : HalfCylinder (Real.artanh c) → ℝ} {g : Plane → HalfCylinder (Real.artanh c)}
    {h : Plane → ℝ} (G : framedGraph θ L ρ f g h) (hρ : 0 < ρ) (hsmall : 4*ρ < 1) {y₀ : Plane}
    (hy : y₀ ∈ halfAnnulus ρ) {Φ : Plane → ExteriorAmbient}
    (hΦ : ContDiffAt ℝ 6 Φ (cylinderLift (g y₀) (g y₀)))
    (ext : ∀ᶠ y : ℝ × ℝ in 𝓝 (cylinderLift (g y₀) (g y₀)), ∀ h : Real.artanh c ≤ y.1,
      outerSheet c f (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = Φ y) :
    ∃ (H : Plane → ℝ) (I : Plane → Plane), ContDiffAt ℝ 6 H y₀ ∧ ContDiffAt ℝ 6 I y₀ ∧
      h =ᶠ[𝓝[halfAnnulus ρ] y₀] H ∧
      (∀ᶠ y in 𝓝[halfAnnulus ρ] y₀, cylinderLift (g y₀) (g y) = I y) ∧
      (∀ᶠ y in 𝓝 y₀, L (chartGraph H y) = Φ (I y)) ∧
      ∀ᶠ y in 𝓝 y₀, horizontalCoord (framedCoord L (Φ (I y))) = y := by
  let A := halfAnnulus ρ
  let l : Plane → Plane := fun y => cylinderLift (g y₀) (g y)
  have lip : ∀ y ∈ A, ‖l y - l y₀‖ ≤ 8*‖y-y₀‖ := by
    intro y hyA
    have := G.lipschitz.dist_le_mul y hyA y₀ hy
    rw [dist_eq_norm y y₀] at this
    exact (cylinderLift_dist _ _).trans_le this
  have lim : Tendsto l (𝓝[A] y₀) (𝓝 (l y₀)) := by
    have h1 : ContinuousWithinAt g A y₀ := G.lipschitz.continuousOn y₀ hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [l,cylinderLift_dist]
    exact tendsto_iff_dist_tendsto_zero.mp h1
  have val : ∀ᶠ y in 𝓝[A] y₀, outerSheet c f (g y) = Φ (l y) := by
    filter_upwards [lim.eventually ext] with y hy'
    have := hy' (g y).1.property
    rwa [show ((⟨(l y).1,(g y).1.property⟩,((l y).2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) = g y
      from cylinderLift_coe _ _] at this
  have v0 : outerSheet c f (g y₀) = Φ (l y₀) := val.self_of_nhdsWithin hy
  have ne0 : y₀ ≠ 0 := by
    intro e
    have := (halfAnnulus_norm hy).1
    rw [e,norm_zero] at this
    linarith
  have hc0 : horizontalCoord (framedCoord L (Φ (l y₀))) = y₀ := by rw [← v0]; exact G.horizontal y₀ hy
  let Q : Plane → ExteriorAmbient := fun x => framedCoord L (Φ x)
  have hQ : ContDiffAt ℝ 6 Q (l y₀) :=
    ContDiffAt.comp (g := framedCoord L) (f := Φ) (l y₀) (framedCoord_regular (by rwa [hc0])) hΦ
  have hQi (i : Fin 3) : ContDiffAt ℝ 6 (fun x => (Q x).ofLp i) (l y₀) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (l y₀) hQ
  have hP : ContDiffAt ℝ 6 (fun x => horizontalCoord (framedCoord L (Φ x))) (l y₀) :=
    (hQi 0).prodMk (hQi 1)
  obtain ⟨I,hI,I0,gI,PI⟩ := section_regular (halfAnnulus_uniqueDiff hρ y₀ hy) hy hP (L := 8)
    (eventually_mem_nhdsWithin.mono lip) (by
      filter_upwards [val,eventually_mem_nhdsWithin] with y e hyA
      change horizontalCoord (framedCoord L (Φ (l y))) = y
      rw [← e]
      exact G.horizontal y hyA)
  let H : Plane → ℝ := fun y => (Q (I y)).ofLp 2
  have hH : ContDiffAt ℝ 6 H y₀ :=
    ContDiffAt.comp (g := fun x => (Q x).ofLp 2) (f := I) y₀ (by rw [I0]; exact hQi 2) hI
  refine ⟨H,I,hH,hI,?_,gI,?_,PI⟩
  · filter_upwards [val,gI,eventually_mem_nhdsWithin] with y e1 e2 hyA
    have e3 := G.graph y hyA
    have hd : 0 < sphereChartDenom (articlePregluingVerticalGraphPoint h y) := by
      have h1 : y.1 < 1 := ((le_abs_self _).trans
        ((norm_fst_le y).trans (halfAnnulus_norm hyA).2)).trans_lt hsmall
      unfold sphereChartDenom
      rw [articlePregluingVerticalGraphPoint_coord0]
      linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint h y‖]
    have e4 : framedCoord L (Φ (I y)) = articlePregluingVerticalGraphPoint h y := by
      rw [← e2,← e1,← e3]
      unfold framedCoord chartGraph
      rw [LinearIsometryEquiv.symm_apply_apply,sphereChartInverse_leftInverse_of_denom_pos _ hd]
    change h y = (framedCoord L (Φ (I y))).ofLp 2
    rw [e4,articlePregluingVerticalGraphPoint_coord2]
  · filter_upwards [PI,isOpen_ne.mem_nhds ne0] with y e hne
    have := framed_chart (L := L) (Z := Φ (I y)) (by rw [e]; exact hne) H (by rw [e])
    rwa [e] at this

end SteklovLean.Realization.Finite.BridgeScale
