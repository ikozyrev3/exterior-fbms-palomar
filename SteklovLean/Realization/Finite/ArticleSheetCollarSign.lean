module

public import SteklovLean.Realization.Finite.ArticleHalfBridgeNormal
public import SteklovLean.Realization.Finite.ArticleSheetNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! On the outer arc of a bridge collar the normal of the sheet is the upward normal
of the collar in the frame of the mark, up to a sign depending on the frame only. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
private abbrev Plane := ℝ × ℝ
variable {c : ℝ}

/-- Near a base point the two lifts of the cylinder differ by a constant. -/
theorem cylinderLift_collarLift (θ : Real.Angle) {q₀ : HalfCylinder (Real.artanh c)}
    (h : ‖collarLift θ q₀‖ < Real.pi) :
    ∀ᶠ q in 𝓝 q₀, cylinderLift q₀ q - cylinderLift q₀ q₀ = collarLift θ q - collarLift θ q₀ := by
  let a : Real.Angle := q₀.2 - (show AddCircle (2*Real.pi) from θ)
  have ha : |a.toReal| < Real.pi := (norm_snd_le (collarLift θ q₀)).trans_lt h
  have cd : ContinuousAt (fun q : HalfCylinder (Real.artanh c) => Real.Angle.toReal (q.2-q₀.2)) q₀ := by
    have h0 : ContinuousAt Real.Angle.toReal (q₀.2-q₀.2) := by
      rw [sub_self]
      exact angle_toReal_continuousAt_zero
    exact ContinuousAt.comp (g := Real.Angle.toReal) (f := fun q : HalfCylinder (Real.artanh c) => q.2-q₀.2)
      h0 (continuous_snd.continuousAt.sub continuousAt_const)
  have z0 : Real.Angle.toReal (q₀.2-q₀.2) = 0 := by rw [sub_self]; exact Real.Angle.toReal_zero
  have small := cd.norm.eventually_lt_const (show ‖Real.Angle.toReal (q₀.2-q₀.2)‖ <
    Real.pi-|a.toReal| by rw [z0,norm_zero]; linarith)
  filter_upwards [small] with q hq
  let t := Real.Angle.toReal (q.2-q₀.2)
  change |t| < Real.pi-|a.toReal| at hq
  have e : Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ)) = a.toReal+t := by
    have h1 : (q.2-(show AddCircle (2*Real.pi) from θ) : Real.Angle) = ((a.toReal+t : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
      change _ = q₀.2 - _ + (q.2-q₀.2)
      abel
    rw [h1]
    have h2 := abs_lt.mp ((abs_add_le a.toReal t).trans_lt (by linarith : |a.toReal|+|t| < Real.pi))
    exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨h2.1,h2.2.le⟩
  refine Prod.ext ?_ ?_
  · change (q.1 : ℝ) - q₀.1 = (q.1 - Real.artanh c) - (q₀.1 - Real.artanh c)
    ring
  · change (_ + t) - (_ + Real.Angle.toReal (q₀.2-q₀.2)) =
      Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ)) - a.toReal
    rw [z0,e]
    ring

/-- The open half annulus accumulates at every point of the outer arc. -/
theorem halfAnnulus_outer_closure {ρ : ℝ} (hρ : 0 < ρ) {y : ℝ × ℝ} (hy : 0 ≤ y.1)
    (hr : articlePregluingRadiusSq y = (4*ρ)^2) :
    y ∈ closure {z : ℝ × ℝ | 0 < z.1 ∧ (3*ρ)^2 < articlePregluingRadiusSq z ∧
      articlePregluingRadiusSq z < (4*ρ)^2} := by
  unfold articlePregluingRadiusSq at hr
  let m : Plane := (7/8*y.1+ρ/8,7/8*y.2)
  let s : ℝ → Plane := fun t => ((1-t)*y.1+t*m.1,(1-t)*y.2+t*m.2)
  have hs : Continuous s := by fun_prop
  have s0 : s 0 = y := by simp [s]
  have y1 : y.1 ≤ 4*ρ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y.2]) (by positivity) |>.2
  have m1 : m.1^2+m.2^2 < (4*ρ)^2 := by
    have : m.1^2+m.2^2 = 49/64*(y.1^2+y.2^2)+7/32*y.1*ρ+ρ^2/64 := by simp only [m]; ring
    rw [this,hr]
    nlinarith [mul_le_mul_of_nonneg_right y1 hρ.le,sq_pos_of_pos hρ]
  have hlow : ∀ᶠ t in 𝓝 (0:ℝ), (3*ρ)^2 < (s t).1^2+(s t).2^2 := by
    have hc : Continuous fun t => (s t).1^2+(s t).2^2 := by fun_prop
    refine (hc.tendsto 0).eventually_const_lt ?_
    rw [s0,hr]
    nlinarith [sq_pos_of_pos hρ]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0:ℝ)) (f := s) ?_ ?_
  · have := (hs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [s0] at this
  filter_upwards [hlow.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with t h1 h2 h3
  change 0 < t at h2
  refine ⟨?_,h1,?_⟩
  · change 0 < (1-t)*y.1+t*(7/8*y.1+ρ/8)
    have : 0 ≤ (1-t)*y.1 := mul_nonneg (by linarith) hy
    positivity
  · change ((1-t)*y.1+t*m.1)^2+((1-t)*y.2+t*m.2)^2 < _
    nlinarith [mul_pos h2 (sub_pos.mpr m1),
      mul_nonneg (mul_nonneg h2.le (by linarith : (0:ℝ) ≤ 1-t)) (sq_nonneg (y.1-m.1)),
      mul_nonneg (mul_nonneg h2.le (by linarith : (0:ℝ) ≤ 1-t)) (sq_nonneg (y.2-m.2))]

/-- The base map of a sheet graph preserves the orientation at the outer arc. -/
theorem framedGraph.orientation {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    {ρ : ℝ} {f : HalfCylinder (Real.artanh c) → ℝ} {g : ℝ × ℝ → HalfCylinder (Real.artanh c)}
    {h : ℝ × ℝ → ℝ} (G : framedGraph θ L ρ f g h) (hc : 1/2 ≤ c) (hc1 : c < 1) (hρ : 0 < ρ) (hsmall : 4*ρ < 1) {y₀ : ℝ × ℝ}
    (hy : y₀ ∈ halfAnnulus ρ) (hr : articlePregluingRadiusSq y₀ = (4*ρ)^2)
    {I : ℝ × ℝ → ℝ × ℝ} (hI : ContDiffAt ℝ 6 I y₀)
    (e : ∀ᶠ y in 𝓝[halfAnnulus ρ] y₀, cylinderLift (g y₀) (g y) = I y) :
    0 < planeDet (fderiv ℝ I y₀) := by
  let O := {z : Plane | 0 < z.1 ∧ (3*ρ)^2 < articlePregluingRadiusSq z ∧
    articlePregluingRadiusSq z < (4*ρ)^2}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const radiusSq_continuous).inter
      (isOpen_lt radiusSq_continuous continuous_const))
  have hOA : O ⊆ halfAnnulus ρ := by
    intro z hz
    refine ⟨hz.1.le,?_,?_⟩
    · exact Real.le_sqrt_of_sq_le hz.2.1.le
    · exact (Real.sqrt_le_left (by positivity)).mpr hz.2.2.le
  have clift := cylinderLift_collarLift θ (q₀ := g y₀)
    ((G.base_lift y₀ hy).trans_lt Real.pi_gt_three)
  have eq : ∀ᶠ y in 𝓝[halfAnnulus ρ] y₀,
      I y = cylinderLift (g y₀) (g y₀) + (collarLift θ (g y) - collarLift θ (g y₀)) := by
    filter_upwards [e,(G.lipschitz.continuousOn y₀ hy).eventually clift] with y h1 h2
    rw [← h1,← h2]
    abel
  let J : Plane → Plane := fun y => y - c • I y
  have key : ∀ᶠ y in 𝓝[O] y₀, ‖fderiv ℝ J y‖ ≤ 1/3 := by
    have h1 := (eventually_eventually_nhdsWithin.mpr eq).filter_mono (nhdsWithin_mono y₀ hOA)
    filter_upwards [h1,(hI.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y h2 h3 hyO
    have nA : halfAnnulus ρ ∈ 𝓝 y := mem_of_superset (hO.mem_nhds hyO) hOA
    rw [nhdsWithin_eq_nhds.mpr nA] at h2
    have dJ : DifferentiableAt ℝ J y := by
      have := h3.differentiableAt (by simp)
      unfold J
      fun_prop
    refine dJ.hasFDerivAt.le_of_lip' (by norm_num) ?_
    filter_upwards [h2,nA] with x hx hxA
    let w := collarLift θ (g x) - collarLift θ (g y)
    have h4 := G.near_identity y (hOA hyO) x hxA
    change ‖x - y - c • w‖ ≤ 1/8*‖w‖ at h4
    have h5 : J x - J y = x - y - c • w := by
      simp only [J]
      rw [hx,h2.self_of_nhds]
      simp only [w]
      module
    have h6 := norm_sub_norm_le (c • w) (x-y)
    rw [norm_sub_rev (c • w) (x-y),norm_smul,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < c)] at h6
    rw [h5]
    linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg w)]
  have dJ0 : ContDiffAt ℝ 6 J y₀ := by
    unfold J
    fun_prop
  have hcl : (𝓝[O] y₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (halfAnnulus_outer_closure hρ hy.1 hr)
  have bound : ‖fderiv ℝ J y₀‖ ≤ 1/3 := by
    have hc : ContinuousAt (fderiv ℝ J) y₀ :=
      (dJ0.fderiv_right (m := 5) (by norm_num)).continuousAt
    exact le_of_tendsto (hc.norm.tendsto.mono_left nhdsWithin_le_nhds) key
  have dI := hI.differentiableAt (by simp)
  have eJ (v : Plane) : fderiv ℝ J y₀ v = v - c • fderiv ℝ I y₀ v := by
    have := (hasFDerivAt_id (𝕜 := ℝ) y₀).sub (dI.hasFDerivAt.const_smul c)
    rw [show fderiv ℝ J y₀ = _ from this.fderiv]
    rfl
  have ent (v : Plane) (hv : ‖v‖ = 1) :
      |v.1 - c*(fderiv ℝ I y₀ v).1| ≤ 1/3 ∧ |v.2 - c*(fderiv ℝ I y₀ v).2| ≤ 1/3 := by
    have h1 := (fderiv ℝ J y₀).le_opNorm v
    rw [hv,mul_one,eJ] at h1
    exact ⟨(norm_fst_le _).trans (h1.trans bound),(norm_snd_le _).trans (h1.trans bound)⟩
  obtain ⟨a1,a2⟩ := ent (1,0) (by simp [Prod.norm_def])
  obtain ⟨a3,a4⟩ := ent (0,1) (by simp [Prod.norm_def])
  unfold planeDet
  simp only [zero_sub,abs_neg] at a1 a2 a3 a4
  rw [abs_le] at a1 a2 a3 a4
  let A := fderiv ℝ I y₀
  let p₁ := c*(A (1,0)).1
  let p₂ := c*(A (1,0)).2
  let p₃ := c*(A (0,1)).1
  let p₄ := c*(A (0,1)).2
  have b1 : 2/3 ≤ p₁ := by change _ ∧ 1 - p₁ ≤ _ at a1; linarith [a1.2]
  have b4 : 2/3 ≤ p₄ := by change _ ∧ 1 - p₄ ≤ _ at a4; linarith [a4.2]
  have b2 : |p₂| ≤ 1/3 := by change _ ≤ p₂ ∧ p₂ ≤ _ at a2; exact abs_le.mpr a2
  have b3 : |p₃| ≤ 1/3 := by change _ ≤ p₃ ∧ p₃ ≤ _ at a3; exact abs_le.mpr a3
  have c1 : 2/3*(2/3) ≤ p₁*p₄ := mul_le_mul b1 b4 (by norm_num) (by linarith)
  have c2 : p₂*p₃ ≤ 1/3*(1/3) := (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_mul b2 b3 (abs_nonneg _) (by norm_num)))
  change 0 < (A (1,0)).1*(A (0,1)).2 - (A (1,0)).2*(A (0,1)).1
  have e : p₁*p₄-p₂*p₃ = c^2*((A (1,0)).1*(A (0,1)).2 - (A (1,0)).2*(A (0,1)).1) := by
    simp only [p₁,p₂,p₃,p₄]; ring
  exact pos_of_mul_pos_right (e ▸ (by linarith : 0 < p₁*p₄-p₂*p₃)) (sq_nonneg c)

/-- On the outer arc the sheet normal is the upward collar normal in the frame of the
mark, up to the sign `d` of the frame. -/
theorem framedGraph.normal_match {θ : Real.Angle} {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    {ρ : ℝ} {f : HalfCylinder (Real.artanh c) → ℝ} {g : ℝ × ℝ → HalfCylinder (Real.artanh c)}
    {h : ℝ × ℝ → ℝ} (G : framedGraph θ L ρ f g h) (hc : 1/2 ≤ c) (hc1 : c < 1) (hρ : 0 < ρ) (hsmall : 4*ρ < 1) {y₀ : ℝ × ℝ}
    (hy : y₀ ∈ halfAnnulus ρ) (hr : articlePregluingRadiusSq y₀ = (4*ρ)^2)
    {Φ : ℝ × ℝ → ExteriorAmbient} (hΦ : sheetExt f (cylinderLift (g y₀) (g y₀)) Φ)
    (tail : ℝ × ℝ → ℝ) {plateau : ℝ × ℝ → ℝ} (hpl : collarRegular ρ plateau) {d : ℝ} (hd : |d| = 1)
    (sign : ∀ D : ℝ × ℝ →L[ℝ] ExteriorAmbient,
      unitCross ((L.toContinuousLinearEquiv :
        ExteriorAmbient →L[ℝ] ExteriorAmbient).comp D) = d • L (unitCross D)) :
    let F := articlePregluingThreeStageInterpolation ρ tail plateau h
    L (chartGraph F y₀) = outerSheet c f (g y₀) ∧
    unitCross (fderiv ℝ Φ (cylinderLift (g y₀) (g y₀))) =
      d • L (upNormal ρ F y₀) := by
  intro F
  obtain ⟨H,I,hH,hI,eh,eg,comm,_⟩ := G.regular hρ hsmall hy hΦ.smooth hΦ.extends_
  have hx : y₀ ∈ halfCollar ρ := by
    refine ⟨hy.1,?_,hr.le⟩
    rw [hr]
    nlinarith
  obtain ⟨c1,c2⟩ := collar_outer_unitCross_within (tail := tail) hρ hsmall hx hr hpl hH eh
  have hI0 : I y₀ = cylinderLift (g y₀) (g y₀) := (eg.self_of_nhdsWithin hy).symm
  have hy1 : y₀.1 < 1 := by
    unfold articlePregluingRadiusSq at hr
    nlinarith [sq_nonneg y₀.2]
  have dc : DifferentiableAt ℝ (chartGraph H) y₀ := by
    have h1 := (graph_chart_regular hH hy1).1
    change ContDiffAt ℝ 6 (chartGraph H) y₀ at h1
    exact h1.differentiableAt (by simp)
  have pos := G.orientation hc hc1 hρ hsmall hy hr hI eg
  have d1 := (L.toContinuousLinearEquiv.hasFDerivAt (x := chartGraph H y₀)).comp y₀ dc.hasFDerivAt
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (I y₀)) (I y₀) := by
    rw [hI0]
    exact (hΦ.smooth.differentiableAt (by simp)).hasFDerivAt
  have d2 := hΦ'.comp y₀ (hI.differentiableAt (by simp)).hasFDerivAt
  have eq := (d2.congr_of_eventuallyEq (f₁ := fun y => L (chartGraph H y)) comm).unique d1
  constructor
  · change L (chartGraph F y₀) = _
    rw [c1]
    have h1 := comm.self_of_nhds
    rw [h1,hI0,← hΦ.extends_.self_of_nhds (g y₀).1.property,cylinderLift_coe]
  · rw [c2,← sign,← hI0]
    have h2 := unitCross_comp (fderiv ℝ Φ (I y₀)) (A := fderiv ℝ I y₀) (d := 1) (by simp)
      (by rw [one_mul]; exact pos)
    rw [one_smul] at h2
    rw [← h2,eq]

end SteklovLean.Realization.Finite.BridgeScale
