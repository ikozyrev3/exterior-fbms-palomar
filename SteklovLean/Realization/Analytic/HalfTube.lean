module

public import SteklovLean.Realization.Analytic.HalfInverse
public import SteklovLean.Realization.Finite.AnnulusBoundaryVariation
public import SteklovLean.Realization.Finite.ArticleAnnulusTubeLocal
public import SteklovLean.Realization.Finite.ArticleTubeProjection
public import SteklovLean.Realization.Finite.ArticleVerticalCollarChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the normal tube of the catenoid at a half centre.** The exact auxiliary normal tube of the critical catenoid near a boundary point, read in the
marked conformal coordinate `w = c ((t - artanh c) + i (θ' - θ))` of the base, the auxiliary distance `s`, and the ambient sphere chart in the frame of the half centre,
satisfies all hypotheses of `chart_map_of_tube`. The auxiliary unit normal is `|X| N` near the unit sphere, since `Ω = 1/|X|` there; with the Euclidean normal height
instead of the auxiliary distance the conormal direction would not be preserved. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "V" => ℂ × ℝ

/-- The coordinates `(x + i y, z)` of the ambient chart. -/
def chartSplit : ExteriorAmbient →L[ℝ] V :=
  ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))

/-- The point of the parameter domain with marked conformal coordinate `w`. -/
def markPoint (c θ : ℝ) (w : ℂ) : ℝ × ℝ := (Real.artanh c + w.re / c, θ + w.im / c)

/-- The position and the auxiliary unit normal. -/
def halfPhase (c θ : ℝ) (w : ℂ) : ExteriorAmbient × ExteriorAmbient :=
  ((normalPhase c (markPoint c θ w)).1, ‖(normalPhase c (markPoint c θ w)).1‖ • (normalPhase c (markPoint c θ w)).2)

/-- The normal tube in the ambient chart of the half centre. -/
def halfTube (c θ : ℝ) (y : V) : V := chartSplit (sphereChartInverse (articleAnnulusInverseFrameLinear c θ 0 (endpoint (halfPhase c θ y.1, y.2))))

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)

theorem chartSplit_axis : chartSplit sphereChartXAxis = ((1, 0) : V) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · change (sphereChartXAxis).ofLp 0 = 1; simp [sphereChartXAxis]
  · change (sphereChartXAxis).ofLp 1 = 0; simp [sphereChartXAxis]
  · change (sphereChartXAxis).ofLp 2 = 0; simp [sphereChartXAxis]

theorem chartSplit_re (X : ExteriorAmbient) : (chartSplit X).1.re = X.ofLp 0 := rfl

include hc hc1 in
theorem markPhase_smooth (θ : ℝ) (w : ℂ) : ContDiffAt ℝ ∞ (fun w => normalPhase c (markPoint c θ w)) w := by
  have h1 : ContDiffAt ℝ ∞ (markPoint c θ) w := by
    have h2 : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
    have h3 : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
    exact ((contDiff_const.add (h2.div_const c)).prodMk (contDiff_const.add (h3.div_const c))).contDiffAt
  have h4 := tube_phase_smooth hc hc1 (markPoint c θ w).1 (markPoint c θ w).2
  exact ContDiffAt.comp w (g := fun z : ℝ × (ℝ × ℝ) × ℝ => normalPhase z.1 z.2.1) (f := fun w => (c, markPoint c θ w, (0 : ℝ))) h4
    (contDiffAt_const.prodMk (h1.prodMk contDiffAt_const))

theorem markPoint_zero (c θ : ℝ) : markPoint c θ 0 = (Real.artanh c, θ) := by simp [markPoint]

theorem markPoint_edge (c θ : ℝ) {w : ℂ} (hw : w.re = 0) : markPoint c θ w = (Real.artanh c, θ + w.im / c) := by simp [markPoint, hw]

include hc hc1 in
/-- The boundary: position of length one, unit normal tangent to the sphere. -/
theorem boundary_phase (φ : ℝ) : ‖annulusPosition c (Real.artanh c) φ‖ = 1 ∧ ‖annulusNormal (Real.artanh c) φ‖ = 1 ∧
    inner ℝ (annulusPosition c (Real.artanh c) φ) (annulusNormal (Real.artanh c) φ) = 0 := by
  have h1 := annulus_boundary_norm_sq hc hc1 φ
  have h2 := annulusNormal_unit (Real.artanh c) φ
  have h3 := annulusNormal_inner_time hc hc1 (Real.artanh c) φ
  rw [real_inner_self_eq_norm_sq] at h1 h2
  rw [annulusTimeVector_boundary c hc hc1 φ, real_inner_smul_right] at h3
  refine ⟨by nlinarith [norm_nonneg (annulusPosition c (Real.artanh c) φ)], by nlinarith [norm_nonneg (annulusNormal (Real.artanh c) φ)], ?_⟩
  rw [real_inner_comm]
  exact (mul_eq_zero.mp h3).resolve_left hc.ne'

include hc hc1 in
theorem halfPhase_edge (θ : ℝ) {w : ℂ} (hw : w.re = 0) :
    halfPhase c θ w = (annulusPosition c (Real.artanh c) (θ + w.im / c), annulusNormal (Real.artanh c) (θ + w.im / c)) := by
  simp only [halfPhase, markPoint_edge c θ hw, normalPhase, (boundary_phase hc hc1 _).1, one_smul]

include hc hc1 in
/-- The derivative of the phase in the conormal direction is minus the initial value of the radial Jacobi field. -/
theorem halfPhase_conormal (θ : ℝ) {w : ℂ} (hw : w.re = 0) :
    fderiv ℝ (halfPhase c θ) w 1 = -(-(halfPhase c θ w).1, (-(Real.sqrt (1 - c ^ 2) / c)) • (halfPhase c θ w).1 - (halfPhase c θ w).2) := by
  let φ := θ + w.im / c
  let T := Real.artanh c
  obtain ⟨n1, n2, n3⟩ := boundary_phase hc hc1 φ
  have dt : HasDerivAt (fun u : ℝ => T + u / c) (1 / c) 0 := ((hasDerivAt_id (0 : ℝ)).div_const c).const_add T
  have t0 : T + 0 / c = T := by simp
  have d1 : HasDerivAt (fun u : ℝ => annulusPosition c (T + u / c) φ) (annulusPosition c T φ) 0 := by
    have h := (show HasDerivAt (fun u => annulusPosition c u φ) (annulusTimeVector c T φ) (T + 0 / c) by rw [t0]; exact annulus_time_derivative c T φ).scomp (0 : ℝ) dt
    refine h.congr_deriv ?_
    rw [annulusTimeVector_boundary c hc hc1, smul_smul, one_div, inv_mul_cancel₀ hc.ne', one_smul]
  have d2 : HasDerivAt (fun u : ℝ => annulusNormal (T + u / c) φ) ((Real.sqrt (1 - c ^ 2) / c) • annulusPosition c T φ) 0 := by
    have h := (show HasDerivAt (fun u => annulusNormal u φ) (annulusNormalTimeVector T φ) (T + 0 / c) by rw [t0]; exact annulusNormal_time_derivative T φ).scomp (0 : ℝ) dt
    refine h.congr_deriv ?_
    rw [annulusNormalTimeVector_boundary c hc hc1, smul_smul]
    congr 1; ring
  have d3 : HasDerivAt (fun u : ℝ => ‖annulusPosition c (T + u / c) φ‖) 1 0 := by
    have h := d1.norm_sq.sqrt (by simp only [t0]; rw [n1]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _), t0, real_inner_self_eq_norm_sq] at h
    refine h.congr_deriv ?_
    rw [show ‖annulusPosition c T φ‖ = 1 from n1]; norm_num
  have d4 := d1.prodMk (d3.smul d2)
  have cd : ContDiffAt ℝ ∞ (halfPhase c θ) w := by
    have h := markPhase_smooth hc hc1 θ w
    have h5 : (normalPhase c (markPoint c θ w)).1 ≠ 0 := by
      rw [markPoint_edge c θ hw]
      exact fun e => by have : ‖annulusPosition c T φ‖ = 0 := by rw [show annulusPosition c T φ = 0 from e, norm_zero]
                        rw [n1] at this; exact one_ne_zero this
    exact h.fst.prodMk ((h.fst.norm ℝ h5).smul h.snd)
  have line : HasDerivAt (fun u : ℝ => w + (u : ℂ)) 1 0 := by
    have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    exact h.const_add w
  have d5 := (cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line (by simp)
  have eq : (halfPhase c θ ∘ fun u : ℝ => w + (u : ℂ)) = fun u : ℝ => (annulusPosition c (T + u / c) φ, ‖annulusPosition c (T + u / c) φ‖ • annulusNormal (T + u / c) φ) := by
    funext u
    simp [halfPhase, markPoint, normalPhase, hw, φ, T]
  rw [eq] at d5
  rw [d5.unique d4, halfPhase_edge hc hc1 θ hw]
  simp only [t0]
  rw [show ‖annulusPosition c T φ‖ = 1 from n1]
  refine Prod.ext ?_ ?_
  · simp [T, φ]
  · simp only [T, φ, one_smul, Prod.snd_neg, neg_smul]; abel

theorem axis_double : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

/-- The conditions on a point of the tube, for a flow `β` on `U × (-η, η)`. -/
def tubeGood (η : ℝ) (U : Set (ExteriorAmbient × ExteriorAmbient)) (β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient) (c θ : ℝ) (y : V) : Prop :=
  (normalPhase c (markPoint c θ y.1)).1 ≠ 0 ∧ halfPhase c θ y.1 ∈ U ∧ |y.2| < η / 2 ∧
    articleAnnulusInverseFrameLinear c θ 0 (β (halfPhase c θ y.1, y.2)).1 + sphereChartXAxis ≠ 0

include hc hc1 in
/-- **The normal tube at a half centre**, on a given radius. All hypotheses of `chart_map_of_tube`. -/
theorem half_tube_on (θ : ℝ) {η : ℝ} {U : Set (ExteriorAmbient × ExteriorAmbient)} {β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient}
    (hη : 0 < η) (oU : IsOpen U) (sβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) (β0 : ∀ z ∈ U, β (z, 0) = z)
    (flow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℝ) η, (β (z, t)).1 ≠ 0 ∧ HasDerivAt (fun s => β (z, s)) (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t))) t)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ∀ y ∈ ball (0 : V) r₀, tubeGood η U β c θ y) :
    ContDiffOn ℝ ∞ (halfTube c θ) (tube true r₀) ∧ halfTube c θ 0 = 0 ∧
    fderivWithin ℝ (halfTube c θ) (tube true r₀) 0 = ContinuousLinearMap.id ℝ V ∧
    (∀ y ∈ tube true r₀, y.1.re = 0 → (halfTube c θ y).1.re = 0) ∧
    ∀ y ∈ tube true r₀, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ (halfTube c θ) (tube true r₀) y (1, 0) = k • ((1, 0) : V) := by
  let T := Real.artanh c
  let L := articleAnnulusInverseFrameLinear c θ 0
  have Lnorm (X : ExteriorAmbient) : ‖L X‖ = ‖X‖ := by
    change ‖articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0
      ((articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm X)‖ = ‖X‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  obtain ⟨n1, n2, n3⟩ := boundary_phase hc hc1 θ
  have p0 : halfPhase c θ 0 = (annulusPosition c T θ, annulusNormal T θ) := by
    have h := halfPhase_edge hc hc1 θ (w := 0) rfl
    simpa using h
  have x0 : (normalPhase c (markPoint c θ 0)).1 ≠ 0 := by
    rw [markPoint_zero]
    intro e
    have : ‖annulusPosition c T θ‖ = 0 := by rw [show annulusPosition c T θ = 0 from e, norm_zero]
    rw [show ‖annulusPosition c T θ‖ = 1 from n1] at this; exact one_ne_zero this
  have phase_smooth (w : ℂ) (h : (normalPhase c (markPoint c θ w)).1 ≠ 0) : ContDiffAt ℝ ∞ (halfPhase c θ) w := by
    have h' := markPhase_smooth hc hc1 θ w
    exact h'.fst.prodMk ((h'.fst.norm ℝ h).smul h'.snd)
  have m0 : halfPhase c θ 0 ∈ U := (hball 0 (mem_ball_self hr₀)).2.1
  have value (q : ExteriorAmbient × ExteriorAmbient) (hq : q ∈ U) (s : ℝ) (hs : |s| < η / 2) : endpoint (q, s) = (β (q, s)).1 := by
    refine (flow_endpoint (z := (q, s)) (g := fun u => β (q, u)) (β0 q hq) fun u hu => flow q hq _ ?_).1
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
    change |s| * |u| < η
    linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr hu).le (abs_nonneg s)]
  let Y : V → ExteriorAmbient := fun y => L (β (halfPhase c θ y.1, y.2)).1
  have hball : ∀ y ∈ ball (0 : V) r₀, (normalPhase c (markPoint c θ y.1)).1 ≠ 0 ∧ halfPhase c θ y.1 ∈ U ∧ |y.2| < η / 2 ∧ Y y + sphereChartXAxis ≠ 0 := hball
  have Y0 : Y 0 = sphereChartXAxis := by
    change L (β (halfPhase c θ 0, 0)).1 = _
    rw [β0 _ m0, p0]
    simp only [L, articleAnnulusInverseFrameLinear_apply]
    exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  have cY (y : V) (h1 : (normalPhase c (markPoint c θ y.1)).1 ≠ 0) (h2 : halfPhase c θ y.1 ∈ U) (h3 : |y.2| < η / 2) :
      ContDiffAt ℝ ∞ (fun y : V => β (halfPhase c θ y.1, y.2)) y := by
    have h4 : ContDiffAt ℝ ∞ β (halfPhase c θ y.1, y.2) := sβ.contDiffAt ((oU.prod isOpen_ball).mem_nhds ⟨h2, by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith⟩)
    exact ContDiffAt.comp y (g := β) (f := fun y : V => (halfPhase c θ y.1, y.2)) h4
      ((ContDiffAt.comp y (g := halfPhase c θ) (f := fun y : V => y.1) (phase_smooth _ h1) contDiffAt_fst).prodMk contDiffAt_snd)
  have good : ∀ᶠ y : V in 𝓝 0, (normalPhase c (markPoint c θ y.1)).1 ≠ 0 ∧ halfPhase c θ y.1 ∈ U ∧ |y.2| < η / 2 ∧ Y y + sphereChartXAxis ≠ 0 :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) hball
  have eqY (y : V) (hy : y ∈ ball (0 : V) r₀) : halfTube c θ y = chartSplit (sphereChartInverse (Y y)) := by
    obtain ⟨-, g2, g3, -⟩ := hball y hy
    simp only [halfTube, Y, L, value _ g2 _ g3]
  have evY (y : V) (hy : y ∈ ball (0 : V) r₀) : halfTube c θ =ᶠ[𝓝 y] fun y => chartSplit (sphereChartInverse (Y y)) :=
    eventually_of_mem (isOpen_ball.mem_nhds hy) eqY
  have sI (X : ExteriorAmbient) (h : X + sphereChartXAxis ≠ 0) : ContDiffAt ℝ ∞ sphereChartInverse X := (sphereChartInverse_contDiffAt_of_not_southPole X h).of_le (by simp)
  have sY (y : V) (hy : y ∈ ball (0 : V) r₀) : ContDiffAt ℝ ∞ Y y := by
    obtain ⟨g1, g2, g3, -⟩ := hball y hy
    exact L.contDiff.contDiffAt.comp y (cY y g1 g2 g3).fst
  have sH (y : V) (hy : y ∈ ball (0 : V) r₀) : ContDiffAt ℝ ∞ (halfTube c θ) y :=
    (chartSplit.contDiff.contDiffAt.comp y ((sI _ (hball y hy).2.2.2).comp y (sY y hy))).congr_of_eventuallyEq (evY y hy)
  have dw (y : V) (hy : y ∈ tube true r₀) : fderivWithin ℝ (halfTube c θ) (tube true r₀) y = fderiv ℝ (halfTube c θ) y :=
    ((sH y hy.2).differentiableAt (by simp)).fderivWithin (tube_unique true r₀ y hy)
  have z0 := zero_mem_tube true hr₀
  -- on the edge
  have edge (y : V) (hy : y ∈ ball (0 : V) r₀) (h0 : y.1.re = 0) : ‖Y y‖ ^ 2 = 1 := by
    obtain ⟨-, g2, g3, -⟩ := hball y hy
    obtain ⟨e1, e2, e3⟩ := boundary_phase hc hc1 (θ + y.1.im / c)
    have pe := halfPhase_edge hc hc1 θ h0
    have h := (articleSectionTwoAuxiliaryAmbientGeodesicSpray_preserves_unitSphere η U β hη β0 flow _ g2
      (by rw [pe, real_inner_self_eq_norm_sq, e1]; norm_num) (by rw [pe]; exact e3) y.2 (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)).1
    rw [real_inner_self_eq_norm_sq] at h
    simp only [Y, Lnorm]; exact h
  refine ⟨fun y hy => (sH y hy.2).contDiffWithinAt, ?_, ?_, fun y hy h0 => ?_, fun y hy h0 => ?_⟩
  · rw [eqY 0 z0.2, Y0]
    have : sphereChartInverse sphereChartXAxis = 0 := by
      have h := sphereChartInverse_leftInverse 0 (by simp)
      rwa [sphereChart_zero] at h
    rw [this, map_zero]
  · rw [dw 0 z0]
    have dH := ((sH 0 z0.2).differentiableAt (by simp)).hasFDerivAt
    -- the base
    let em : ℂ → (ℝ × ℝ) × ℝ := fun w => ((w.re / c, w.im / c), 0)
    have lin1 := collarChart_linear hc hc1 θ
    have lin2 := verticalCollar_linear hc hc1 θ
    have sm1 : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ => collarChart (edgeMark c θ, w)) (c • ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) 0 := by
      have h : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => collarChart (edgeMark c θ, w)) 0 :=
        (collarChart_smooth hc hc1 θ).comp (0 : (ℝ × ℝ) × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
      rw [← lin1]; exact (h.differentiableAt (by simp)).hasFDerivAt
    have sm2 : HasFDerivAt (fun w : (ℝ × ℝ) × ℝ => verticalCollar (edgeMark c θ, w)) (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)) 0 := by
      have h : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => verticalCollar (edgeMark c θ, w)) 0 :=
        (verticalCollar_smooth hc hc1 θ).comp (0 : (ℝ × ℝ) × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
      rw [← lin2]; exact (h.differentiableAt (by simp)).hasFDerivAt
    -- both charts have the same values on the base and on the central normal line
    have join (q : (ℝ × ℝ) × ℝ) (E : ExteriorAmbient) (hE : endpoint (normalPhase c ((T, θ) + q.1), q.2) = E) :
        chartSplit (sphereChartInverse (L E)) = (⟨(collarChart (edgeMark c θ, q)).1.1, (collarChart (edgeMark c θ, q)).1.2⟩, (verticalCollar (edgeMark c θ, q)).2) := by
      rw [← hE]; rfl
    have path (q : V) (l : (ℝ × ℝ) × ℝ) (hl1 : c * l.1.1 = q.1.re) (hl2 : c * l.1.2 = q.1.im) (hl3 : l.2 = q.2)
        (hv : ∀ᶠ u : ℝ in 𝓝 0, (β (halfPhase c θ (u • q).1, (u • q).2)).1 = endpoint (normalPhase c ((T, θ) + (u • l).1), (u • l).2)) :
        fderiv ℝ (halfTube c θ) 0 q = q := by
      have p1 : HasDerivAt (fun u : ℝ => u • q) q 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const q
      have p2 : HasDerivAt (fun u : ℝ => u • l) l 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const l
      have a1 := dH.comp_hasDerivAt_of_eq (0 : ℝ) p1 (by simp)
      have a2 := sm1.comp_hasDerivAt_of_eq (0 : ℝ) p2 (by simp)
      have a3 := sm2.comp_hasDerivAt_of_eq (0 : ℝ) p2 (by simp)
      have a4 : HasDerivAt (fun u : ℝ => ((Complex.equivRealProdCLM.symm (collarChart (edgeMark c θ, u • l)).1, (verticalCollar (edgeMark c θ, u • l)).2) : V))
          (Complex.equivRealProdCLM.symm (c • l).1, l.2) 0 :=
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a2.fst).prodMk a3.snd
      have ev : (halfTube c θ ∘ fun u : ℝ => u • q) =ᶠ[𝓝 0] fun u : ℝ => ((Complex.equivRealProdCLM.symm (collarChart (edgeMark c θ, u • l)).1, (verticalCollar (edgeMark c θ, u • l)).2) : V) := by
        have nb : ∀ᶠ u : ℝ in 𝓝 0, u • q ∈ ball (0 : V) r₀ := p1.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : V) hr₀)
        filter_upwards [nb, hv] with u h1 h2
        rw [Function.comp_apply, eqY _ h1]
        exact join (u • l) _ h2.symm
      rw [a1.unique (a4.congr_of_eventuallyEq ev)]
      exact Prod.ext (Complex.ext hl1 hl2) hl3
    refine ContinuousLinearMap.ext fun q => ?_
    have split : q = (q.1, 0) + (0, q.2) := by simp
    have b1 : fderiv ℝ (halfTube c θ) 0 (q.1, 0) = (q.1, 0) := by
      refine path (q.1, 0) ((q.1.re / c, q.1.im / c), 0) (mul_div_cancel₀ _ hc.ne') (mul_div_cancel₀ _ hc.ne') rfl ?_
      have line : Tendsto (fun u : ℝ => u • ((q.1, 0) : V)) (𝓝 0) (𝓝 0) := by
        have h : Tendsto (fun u : ℝ => u • ((q.1, 0) : V)) (𝓝 0) (𝓝 ((0 : ℝ) • ((q.1, 0) : V))) := (continuous_id.smul continuous_const).tendsto (0 : ℝ)
        rwa [zero_smul] at h
      have near : ∀ᶠ y : V in 𝓝 0, normalPhase c (markPoint c θ y.1) ∈ U := by
        have h1 : ContinuousAt (fun y : V => normalPhase c (markPoint c θ y.1)) 0 :=
          ContinuousAt.comp (g := fun w => normalPhase c (markPoint c θ w)) (f := fun y : V => y.1) (markPhase_smooth hc hc1 θ 0).continuousAt continuousAt_fst
        refine h1.preimage_mem_nhds (oU.mem_nhds ?_)
        change normalPhase c (markPoint c θ 0) ∈ U
        rw [markPoint_zero]; rw [p0] at m0; exact m0
      filter_upwards [line.eventually near, line.eventually good] with u h1 h2
      have e2 : (T, θ) + (u • (((q.1.re / c, q.1.im / c), 0) : (ℝ × ℝ) × ℝ)).1 = markPoint c θ (u • ((q.1, 0) : V)).1 := by
        refine Prod.ext ?_ ?_ <;> simp [markPoint, T, mul_div_assoc]
      have e3 : (u • ((q.1, 0) : V)).2 = 0 := by simp
      have e4 : (u • (((q.1.re / c, q.1.im / c), 0) : (ℝ × ℝ) × ℝ)).2 = 0 := by simp
      rw [e2, e3, e4, β0 _ h2.2.1, value _ h1 0 (by simpa using hη), β0 _ h1]
      rfl
    have b2 : fderiv ℝ (halfTube c θ) 0 (0, q.2) = (0, q.2) := by
      refine path (0, q.2) (0, q.2) (by simp) (by simp) rfl ?_
      have line : Tendsto (fun u : ℝ => u • ((0, q.2) : V)) (𝓝 0) (𝓝 0) := by
        have h : Tendsto (fun u : ℝ => u • ((0, q.2) : V)) (𝓝 0) (𝓝 ((0 : ℝ) • ((0, q.2) : V))) := (continuous_id.smul continuous_const).tendsto (0 : ℝ)
        rwa [zero_smul] at h
      filter_upwards [line.eventually good] with u h2
      have e1 : (u • ((0, q.2) : V)).1 = 0 := by simp
      have e2 : (T, θ) + (u • ((0, q.2) : (ℝ × ℝ) × ℝ)).1 = (T, θ) := by simp
      have h3 := value _ h2.2.1 _ h2.2.2.1
      rw [e1] at h3 ⊢
      rw [e2, ← h3, p0]; rfl
    conv_lhs => rw [split]
    rw [map_add, b1, b2, ← split]; rfl
  · rw [eqY y hy.2, chartSplit_re, sphereChartInverse_axis_coord, edge y hy.2 h0, sub_self, mul_zero]
  · obtain ⟨g1, g2, g3, g4⟩ := hball y hy.2
    obtain ⟨e1, e2, e3⟩ := boundary_phase hc hc1 (θ + y.1.im / c)
    have pe := halfPhase_edge hc hc1 θ h0
    have hs : y.2 ∈ ball (0 : ℝ) η := by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
    let k := -(Real.sqrt (1 - c ^ 2) / c)
    have jac := FreeBoundary.jacobi_fibre hη oU sβ β0 flow (x := (halfPhase c θ y.1).1) (v := (halfPhase c θ y.1).2) g2 (by rw [pe]; exact e1) (by rw [pe]; exact e3) k hs
    have dβ : HasFDerivAt β (fderiv ℝ β (halfPhase c θ y.1, y.2)) (halfPhase c θ y.1, y.2) :=
      ((sβ.contDiffAt ((oU.prod isOpen_ball).mem_nhds ⟨g2, hs⟩)).differentiableAt (by simp)).hasFDerivAt
    have line : HasDerivAt (fun u : ℝ => y + u • ((1, 0) : V)) (1, 0) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : V)).const_add y
    have dp : HasDerivAt (fun u : ℝ => halfPhase c θ (y + u • ((1, 0) : V)).1) (fderiv ℝ (halfPhase c θ) y.1 1) 0 :=
      ((phase_smooth _ g1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line.fst (by simp)
    have ds : HasDerivAt (fun u : ℝ => (y + u • ((1, 0) : V)).2) 0 0 := line.snd
    have d1 := dβ.comp_hasDerivAt_of_eq (0 : ℝ) (dp.prodMk ds) (by simp)
    have val : (fderiv ℝ β (halfPhase c θ y.1, y.2) (fderiv ℝ (halfPhase c θ) y.1 1, 0)).1 = -((k * y.2 - 1) • (β (halfPhase c θ y.1, y.2)).1) := by
      rw [halfPhase_conormal hc hc1 θ h0, ← jac]
      rw [show ((-(-(halfPhase c θ y.1).1, k • (halfPhase c θ y.1).1 - (halfPhase c θ y.1).2), (0 : ℝ)) : (ExteriorAmbient × ExteriorAmbient) × ℝ) =
        -((-(halfPhase c θ y.1).1, k • (halfPhase c θ y.1).1 - (halfPhase c θ y.1).2), 0) by simp, map_neg]
      rfl
    have d2 : HasDerivAt (fun u : ℝ => Y (y + u • ((1, 0) : V))) (-((k * y.2 - 1) • Y y)) 0 := by
      have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d1.fst
      refine (show HasDerivAt (fun u : ℝ => Y (y + u • ((1, 0) : V))) _ 0 from h).congr_deriv ?_
      rw [val, map_neg, map_smul]
    have d3 := ((sI _ g4).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d2 (by simp)
    have d4 := chartSplit.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d3
    have d5 := ((sH y hy.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line (by simp)
    have ev : (halfTube c θ ∘ fun u : ℝ => y + u • ((1, 0) : V)) =ᶠ[𝓝 0] fun u : ℝ => chartSplit (sphereChartInverse (Y (y + u • ((1, 0) : V)))) :=
      by
        have h : Tendsto (fun u : ℝ => y + u • ((1, 0) : V)) (𝓝 0) (𝓝 y) := by
          have h := line.continuousAt.tendsto
          rwa [zero_smul, add_zero] at h
        exact h.eventually (evY y hy.2)
    have e := d5.unique (HasDerivAt.congr_of_eventuallyEq d4 ev)
    refine ⟨-((k * y.2 - 1) * (4 / ‖Y y + sphereChartXAxis‖ ^ 2)), ?_⟩
    rw [dw y hy, e, map_neg, map_smul, sphereChartInverse_fderiv_radial_unit _ (edge y hy.2 h0) g4, map_neg, map_smul, map_smul, chartSplit_axis, smul_smul, neg_smul]

/-- The tube is smooth jointly in `c`, `θ` and the point, on one open set. -/
theorem half_tube_joint : ∃ (η : ℝ) (U : Set (ExteriorAmbient × ExteriorAmbient)) (β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient)
    (O : Set ((ℝ × ℝ) × V)), 0 < η ∧ IsOpen U ∧ ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η) ∧ (∀ z ∈ U, β (z, 0) = z) ∧
    (∀ z ∈ U, ∀ t ∈ ball (0 : ℝ) η, (β (z, t)).1 ≠ 0 ∧ HasDerivAt (fun s => β (z, s)) (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t))) t) ∧
    IsOpen O ∧ (∀ c θ : ℝ, 0 < c → c < 1 → ((c, θ), (0 : V)) ∈ O) ∧ ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × V => halfTube z.1.1 z.1.2 z.2) O ∧
    ∀ z ∈ O, tubeGood η U β z.1.1 z.1.2 z.2 := by
  obtain ⟨η, U, β, hη, oU, KU, sβ, β0, flow⟩ := articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  have value (q : ExteriorAmbient × ExteriorAmbient) (hq : q ∈ U) (s : ℝ) (hs : |s| < η / 2) : endpoint (q, s) = (β (q, s)).1 := by
    refine (flow_endpoint (z := (q, s)) (g := fun u => β (q, u)) (β0 q hq) fun u hu => flow q hq _ ?_).1
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
    change |s| * |u| < η
    linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr hu).le (abs_nonneg s)]
  let Z := (ℝ × ℝ) × V
  let O₁ : Set Z := {z | 0 < z.1.1 ∧ z.1.1 < 1}
  have oO₁ : IsOpen O₁ := (isOpen_lt continuous_const continuous_fst.fst).inter (isOpen_lt continuous_fst.fst continuous_const)
  let N : Z → ExteriorAmbient × ExteriorAmbient := fun z => normalPhase z.1.1 (markPoint z.1.1 z.1.2 z.2.1)
  have sN : ContDiffOn ℝ ∞ N O₁ := by
    intro z hz
    have hz1 : z.1.1 ≠ 0 := hz.1.ne'
    have a1 : ContDiffAt ℝ ∞ (fun z : Z => z.1.1) z := contDiffAt_fst.fst
    have a2 : ContDiffAt ℝ ∞ (fun z : Z => Real.artanh z.1.1) z := by
      have h : ContDiffAt ℝ ∞ (fun u : ℝ => Real.artanh u) z.1.1 := by
        have hp : 0 < (1 + z.1.1) / (1 - z.1.1) := div_pos (by linarith [hz.1]) (by linarith [hz.2])
        have hq : 1 - z.1.1 ≠ 0 := by linarith [hz.2]
        unfold Real.artanh
        exact (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hq).sqrt hp.ne').log (Real.sqrt_pos.mpr hp).ne'
      exact ContDiffAt.comp z (g := fun u : ℝ => Real.artanh u) (f := fun z : Z => z.1.1) h a1
    have a3 : ContDiffAt ℝ ∞ (fun z : Z => z.2.1.re) z := (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    have a4 : ContDiffAt ℝ ∞ (fun z : Z => z.2.1.im) z := (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    have a5 : ContDiffAt ℝ ∞ (fun z : Z => (z.1.1, markPoint z.1.1 z.1.2 z.2.1, (0 : ℝ))) z :=
      a1.prodMk (((a2.add (a3.div a1 hz1)).prodMk (contDiffAt_fst.snd.add (a4.div a1 hz1))).prodMk contDiffAt_const)
    exact (ContDiffAt.comp z (g := fun z : ℝ × (ℝ × ℝ) × ℝ => normalPhase z.1 z.2.1) (f := fun z : Z => (z.1.1, markPoint z.1.1 z.1.2 z.2.1, (0 : ℝ)))
      (tube_phase_smooth hz.1 hz.2 _ _) a5).contDiffWithinAt
  let O₂ : Set Z := O₁ ∩ N ⁻¹' {q | q.1 ≠ 0}
  have oO₂ : IsOpen O₂ := sN.continuousOn.isOpen_inter_preimage oO₁ (isOpen_ne_fun continuous_fst continuous_const)
  let Φ : Z → (ExteriorAmbient × ExteriorAmbient) × ℝ := fun z => (halfPhase z.1.1 z.1.2 z.2.1, z.2.2)
  have sΦ : ContDiffOn ℝ ∞ Φ O₂ := by
    have h := sN.mono (inter_subset_left : O₂ ⊆ O₁)
    exact (h.fst.prodMk ((h.fst.norm ℝ fun z hz => hz.2).smul h.snd)).prodMk contDiff_snd.snd.contDiffOn
  let O₃ : Set Z := O₂ ∩ Φ ⁻¹' (U ×ˢ ball (0 : ℝ) (η / 2))
  have oO₃ : IsOpen O₃ := sΦ.continuousOn.isOpen_inter_preimage oO₂ (oU.prod isOpen_ball)
  let Y : Z → ExteriorAmbient := fun z => articleAnnulusInverseFrameLinear z.1.1 z.1.2 0 (β (Φ z)).1
  have sY : ContDiffOn ℝ ∞ Y O₃ := by
    intro z hz
    have b1 : ContDiffAt ℝ ∞ Φ z := sΦ.contDiffAt (oO₂.mem_nhds hz.1)
    have b2 : ContDiffAt ℝ ∞ (fun z => β (Φ z)) z := ContDiffAt.comp z (g := β) (f := Φ)
      (sβ.contDiffAt ((oU.prod isOpen_ball).mem_nhds ⟨hz.2.1, ball_subset_ball (by linarith) hz.2.2⟩)) b1
    have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hz.1.1.1 hz.1.1.2).comp z (show ContDiffAt ℝ ∞ (fun z : Z => z.1.1) z from contDiffAt_fst.fst)
    have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp z ((show ContDiffAt ℝ ∞ (fun z : Z => -z.1.2) z from contDiffAt_fst.snd.neg).prodMk b2.fst)
    have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp z ((hm.prodMk (contDiffAt_const (c := (0 : ℝ)))).prodMk hR)
    simp only [Y, articleAnnulusInverseFrameLinear_apply, articleAnnulusHalfCenterFrame_inverse_apply]
    exact hQ.contDiffWithinAt
  let O : Set Z := O₃ ∩ Y ⁻¹' {X | X + sphereChartXAxis ≠ 0}
  refine ⟨η, U, β, O, hη, oU, sβ, β0, flow, sY.continuousOn.isOpen_inter_preimage oO₃ (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const), ?_, ?_, ?_⟩
  · intro c θ hc hc1
    obtain ⟨n1, n2, n3⟩ := boundary_phase hc hc1 θ
    have p0 : halfPhase c θ 0 = (annulusPosition c (Real.artanh c) θ, annulusNormal (Real.artanh c) θ) := by
      have h := halfPhase_edge hc hc1 θ (w := 0) rfl
      simpa using h
    have m0 : halfPhase c θ 0 ∈ U := KU (phase_ball (by rw [p0]; exact n1.ge) (by rw [p0]; exact (n1.trans_le (by norm_num))) (by rw [p0]; exact n2.le)
      (subset_closure (mem_ball_self (by norm_num))))
    refine ⟨⟨⟨⟨hc, hc1⟩, ?_⟩, m0, mem_ball_self (by positivity)⟩, ?_⟩
    · change (normalPhase c (markPoint c θ 0)).1 ≠ 0
      rw [markPoint_zero]
      intro e
      have : ‖annulusPosition c (Real.artanh c) θ‖ = 0 := by rw [show annulusPosition c (Real.artanh c) θ = 0 from e, norm_zero]
      rw [n1] at this; exact one_ne_zero this
    · change articleAnnulusInverseFrameLinear c θ 0 (β (halfPhase c θ 0, 0)).1 + sphereChartXAxis ≠ 0
      rw [β0 _ m0, p0, articleAnnulusInverseFrameLinear_apply, articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0]
      exact axis_double
  · have h : ContDiffOn ℝ ∞ (fun z => chartSplit (sphereChartInverse (Y z))) O := fun z hz =>
      (chartSplit.contDiff.contDiffAt.comp z (((sphereChartInverse_contDiffAt_of_not_southPole _ hz.2).of_le (by simp)).comp z (sY.contDiffAt (oO₃.mem_nhds hz.1)))).contDiffWithinAt
    refine h.congr fun z hz => ?_
    have h2 := value _ hz.1.2.1 z.2.2 (by have := hz.1.2.2; rwa [mem_ball, dist_zero_right, Real.norm_eq_abs] at this)
    simp only [halfTube, Y, Φ, h2]
  · exact fun z hz => ⟨hz.1.1.2, hz.1.2.1, by have := hz.1.2.2; rwa [mem_ball, dist_zero_right, Real.norm_eq_abs] at this, hz.2⟩


end Steklov.Realization.Analytic.Collar
