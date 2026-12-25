module

public import SteklovLean.Realization.Analytic.HalfRotation
public import SteklovLean.Realization.Analytic.RecentreBack
public import SteklovLean.Realization.Analytic.TubeForce

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The collar charts of the stackings are locally one function of continuous data

`stack_collar_local`: let the collars of one end of a bridge be given for every point `x` of a space, in the explicit form of
`stacking_collar_explicit`, and let their profiles `f x` be locally one function of `L x` and the point, where `L x` lies in a finite
dimensional space and is continuous. Then the charts of the collars are locally one function of `L x` and the point, with six derivatives up
to and across the straight edge. The proof follows that for the doublings (`doubling_half_chart_and_force`); the tube is recentred. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
open Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "spray" => articleSectionTwoAuxiliaryAmbientGeodesicSpray

/-- **The normals and the tubes of the stackings at all angles**: `half_tube_turn` for `c = 4/5`. -/
theorem stack_tube_turn : ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, c = 4 / 5 →
    (∀ y : V, ‖y‖ < r → ContDiffAt ℝ ∞ (halfTube c 0) y ∧ ContDiffAt ℝ ∞ (fun y : V => endpoint (halfPhase c 0 y.1, y.2)) y) ∧
    ∀ (θ : ℝ) (y : V), ‖y‖ < r → endpoint (halfPhase c θ y.1, y.2) = Collar.turn θ (endpoint (halfPhase c 0 y.1, y.2)) ∧ halfTube c θ y = halfTube c 0 y := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  let K : Set (ℝ × ℝ) := {(4 / 5 : ℝ)} ×ˢ {0}
  have hK : IsCompact K := isCompact_singleton.prod isCompact_singleton
  obtain ⟨r, hr, mO, bd⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (by rw [show p.1 = 4 / 5 from hp.1]; norm_num) (by rw [show p.1 = 4 / 5 from hp.1]; norm_num)
  refine ⟨r, hr, fun c c1 => ?_⟩
  have mK : ((c, 0) : ℝ × ℝ) ∈ K := ⟨c1, rfl⟩
  have good (y : V) (hy : ‖y‖ < r) : tubeGood η U β c 0 y := gO _ (mO _ mK y (mem_ball_zero_iff.mpr hy))
  have hc : 0 < c := by rw [c1]; norm_num
  have fl (y : V) (hy : ‖y‖ < r) : ∀ t ∈ Ioo (-2 : ℝ) 2, (β (halfPhase c 0 y.1, y.2 * t)).1 ≠ 0 ∧ HasDerivAt (fun s => β (halfPhase c 0 y.1, s)) (spray (β (halfPhase c 0 y.1, y.2 * t))) (y.2 * t) := fun t ht => by
    obtain ⟨-, g2, g3, -⟩ := good y hy
    refine flow _ g2 _ ?_
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
    linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg y.2)]
  have val (y : V) (hy : ‖y‖ < r) : endpoint (halfPhase c 0 y.1, y.2) = (β (halfPhase c 0 y.1, y.2)).1 :=
    (flow_endpoint (z := (halfPhase c 0 y.1, y.2)) (g := fun s => β (halfPhase c 0 y.1, s)) (β0 _ (good y hy).2.1) (fl y hy)).1
  refine ⟨fun y hy => ⟨((bd 0).choose_spec.2 0 le_rfl _ mK y (mem_ball_zero_iff.mpr hy)).1, ?_⟩, fun θ y hy => ?_⟩
  · obtain ⟨g1, g2, g3, -⟩ := good y hy
    have ev : ∀ᶠ y : V in 𝓝 y, ‖y‖ < r := continuous_norm.continuousAt.eventually (gt_mem_nhds hy)
    refine ContDiffAt.congr_of_eventuallyEq ?_ (ev.mono fun y hy => val y hy)
    have m : ContDiff ℝ ∞ fun y : V => markPoint c 0 y.1 := by
      have re : ContDiff ℝ ∞ fun y : V => y.1.re := Complex.reCLM.contDiff.comp contDiff_fst
      have im : ContDiff ℝ ∞ fun y : V => y.1.im := Complex.imCLM.contDiff.comp contDiff_fst
      exact (contDiff_const.add (re.div_const c)).prodMk (contDiff_const.add (im.div_const c))
    obtain ⟨p1, p2⟩ := annulusVectors_contDiff c
    have n1 : ContDiff ℝ ∞ fun y : V => (normalPhase c (markPoint c 0 y.1)).1 := p1.comp m
    have n2 : ContDiff ℝ ∞ fun y : V => (normalPhase c (markPoint c 0 y.1)).2 := p2.comp m
    have ph : ContDiffAt ℝ ∞ (fun y : V => (halfPhase c 0 y.1, y.2)) y := (n1.contDiffAt.prodMk ((n1.contDiffAt.norm ℝ g1).smul n2.contDiffAt)).prodMk contDiffAt_snd
    have b : ContDiffAt ℝ ∞ β (halfPhase c 0 y.1, y.2) := sβ.contDiffAt ((oU.prod isOpen_ball).mem_nhds ⟨g2, by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith⟩)
    exact (ContDiffAt.comp y (g := β) (f := fun y : V => (halfPhase c 0 y.1, y.2)) b ph).fst
  · have e : endpoint (halfPhase c θ y.1, y.2) = Collar.turn θ (endpoint (halfPhase c 0 y.1, y.2)) := by
      rw [turn_halfPhase c θ y.1]
      exact endpoint_isometry (Collar.turn θ) (z := (halfPhase c 0 y.1, y.2)) (g := fun s => β (halfPhase c 0 y.1, s)) (β0 _ (good y hy).2.1) (fl y hy)
    refine ⟨e, ?_⟩
    have fr (X : ExteriorAmbient) : articleAnnulusInverseFrameLinear c θ 0 (Collar.turn θ X) = articleAnnulusInverseFrameLinear c 0 0 X := by
      have h1 : (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm (Collar.turn θ X) = X := (Collar.turn θ).symm_apply_apply X
      have h2 : (articleAnnulusAzimuthRotationLinearIsometryEquiv ((0 : ℝ) : Real.Angle)).symm X = X := by
        refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
        change X = articleAnnulusAzimuthRotation _ X
        ext i
        fin_cases i <;> simp [articleAnnulusAzimuthRotation]
      change articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0 ((articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm (Collar.turn θ X)) =
        articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0 ((articleAnnulusAzimuthRotationLinearIsometryEquiv ((0 : ℝ) : Real.Angle)).symm X)
      rw [h1, h2]
    unfold halfTube
    rw [e, fr]

/-- The tube of a mark in the frame of the mark recentred by `q`. -/
def stackTube (q : Pl) (v : V) : V := recentreBack q (halfTube (4 / 5) 0 v)

/-- One radius on which the recentred tubes are smooth, close to the identity, and do not contract distances by more than a factor `2`. -/
theorem stack_tube_radius : ∃ r : ℝ, 0 < r ∧ (∀ (θ : ℝ) (v : V), ‖v‖ < r → ContDiffAt ℝ ∞ (fun y : V => endpoint (halfPhase (4 / 5) 0 y.1, y.2)) v ∧
      endpoint (halfPhase (4 / 5) θ v.1, v.2) = Collar.turn θ (endpoint (halfPhase (4 / 5) 0 v.1, v.2)) ∧ halfTube (4 / 5) θ v = halfTube (4 / 5) 0 v) ∧
    ∀ q : Pl, ‖q‖ < r → (∀ v : V, ‖v‖ < r → ContDiffAt ℝ 6 (fun z : Pl × V => stackTube z.1 z.2) (q, v) ∧ (q, halfTube (4 / 5) 0 v) ∈ backOpen ∧
        ‖fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) ∧
      ∀ v w : V, ‖v‖ < r → ‖w‖ < r → ‖v - w‖ ≤ 2 * ‖stackTube q v - stackTube q w‖ := by
  obtain ⟨r₁, h₁, tn⟩ := stack_tube_turn
  obtain ⟨t1, t2⟩ := tn (4 / 5) rfl
  obtain ⟨r₂, _, h₂, -, b⟩ := tube_bounds_half stackBox_compact stackBox_range
  have b := b (4 / 5, 0) ⟨rfl, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have T0 : halfTube (4 / 5) 0 0 = 0 := b.zero
  have c0 := (t1 0 (by rw [norm_zero]; exact h₁)).1
  have D0 : fderiv ℝ (halfTube (4 / 5) 0) 0 = ContinuousLinearMap.id ℝ V := by
    have m : (0 : V) ∈ tube true r₂ := ⟨⟨le_refl (0 : ℝ), mem_univ _⟩, mem_ball_self h₂⟩
    rw [← (c0.differentiableAt (by simp)).fderivWithin (tube_unique true r₂ 0 m)]
    exact b.deriv
  obtain ⟨oB, sB, zB⟩ := back_joint
  let F : Pl × V → V := fun z => stackTube z.1 z.2
  let g : Pl × V → Pl × V := fun z => (z.1, halfTube (4 / 5) 0 z.2)
  have g0 : g 0 = 0 := Prod.ext rfl T0
  have cg : ContDiffAt ℝ ∞ g 0 := contDiffAt_fst.prodMk (ContDiffAt.comp (0 : Pl × V) (g := halfTube (4 / 5) 0) (f := fun z : Pl × V => z.2) c0 contDiffAt_snd)
  have cF : ContDiffAt ℝ 7 F 0 := (ContDiffAt.comp (0 : Pl × V) (g := fun z : Pl × V => recentreBack z.1 z.2) (f := g) (by rw [g0]; exact sB.contDiffAt (oB.mem_nhds zB)) cg).of_le (WithTop.coe_le_coe.mpr (le_top : (7 : ℕ∞) ≤ ⊤))
  let I : V →L[ℝ] Pl × V := ContinuousLinearMap.inr ℝ Pl V
  have slice {z : Pl × V} (h : DifferentiableAt ℝ F z) : fderiv ℝ (stackTube z.1) z.2 = (fderiv ℝ F z).comp I :=
    (HasFDerivAt.comp z.2 (g := F) (f := fun v : V => (z.1, v)) h.hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  have start : (fderiv ℝ F 0).comp I = ContinuousLinearMap.id ℝ V := by
    rw [← slice (cF.differentiableAt (by norm_num)), ← D0]
    refine Filter.EventuallyEq.fderiv_eq ?_
    have d0 : ∀ᶠ y : V in 𝓝 0, 0 < sphereChartDenom (chartVec y) :=
      (sphereChartDenom_contDiff.continuous.comp chartVec.continuous).continuousAt.eventually_const_lt (by simp [sphereChartDenom])
    have c1 : Tendsto (halfTube (4 / 5) 0) (𝓝 (0 : V)) (𝓝 0) := by
      have := c0.continuousAt.tendsto
      rwa [T0] at this
    exact (c1.eventually d0).mono fun y hy => back_id hy
  have cD : ContinuousAt (fun z => (fderiv ℝ F z).comp I) 0 :=
    ((ContinuousLinearMap.compL ℝ V (Pl × V) V).flip I).continuous.continuousAt.comp (cF.fderiv_right (m := 6) (by norm_num)).continuousAt
  have e1 : ∀ᶠ z in 𝓝 (0 : Pl × V), ‖(fderiv ℝ F z).comp I - ContinuousLinearMap.id ℝ V‖ < 1 / 2 := by
    refine (cD.sub continuousAt_const).norm.eventually (gt_mem_nhds ?_)
    have h : ‖(fderiv ℝ F 0).comp I - ContinuousLinearMap.id ℝ V‖ = 0 := by rw [start, sub_self, norm_zero]
    exact h.trans_lt (by norm_num)
  have e2 : ∀ᶠ z in 𝓝 (0 : Pl × V), g z ∈ backOpen := cg.continuousAt.eventually (by rw [g0]; exact oB.mem_nhds zB)
  obtain ⟨r₃, h₃, near⟩ := Metric.eventually_nhds_iff.mp ((cF.eventually (by simp)).and (e1.and e2))
  refine ⟨min r₁ r₃, lt_min h₁ h₃, fun θ v hv => ⟨(t1 v (hv.trans_le (min_le_left _ _))).2, t2 θ v (hv.trans_le (min_le_left _ _))⟩, fun q hq => ?_⟩
  have near (v : V) (hv : ‖v‖ < min r₁ r₃) := near (y := (q, v)) (by rw [dist_zero_right]; exact max_lt (hq.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _)))
  have dv (v : V) (hv : ‖v‖ < min r₁ r₃) : ‖fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 := by
    obtain ⟨n1, n2, -⟩ := near v hv
    rw [slice (z := (q, v)) (n1.differentiableAt (by norm_num))]
    exact n2.le
  refine ⟨fun v hv => ⟨(near v hv).1.of_le (by norm_num), (near v hv).2.2, dv v hv⟩, fun v w hv hw => ?_⟩
  have h := (convex_ball (0 : V) (min r₁ r₃)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun v => stackTube q v - v)
    (f' := fun v => fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V)
    (fun x hx => ((DifferentiableAt.comp x (g := F) (f := fun v : V => (q, v)) ((near x (mem_ball_zero_iff.mp hx)).1.differentiableAt (by norm_num)) (by fun_prop)).hasFDerivAt.sub (hasFDerivAt_id x)).hasFDerivWithinAt)
    (fun x hx => dv x (mem_ball_zero_iff.mp hx)) (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hv)
  have e : v - w = (stackTube q v - stackTube q w) - ((stackTube q v - v) - (stackTube q w - w)) := by abel
  have h2 := norm_sub_le (stackTube q v - stackTube q w) ((stackTube q v - v) - (stackTube q w - w))
  rw [← e] at h2
  linarith

/-- `exists_base_function` with a condition near `p₀` only. -/
theorem exists_base_near {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {𝒯 : P × V → V} {T : P × ℂ → ℝ} {p₀ : P} {v₀ : V} {x₀ : ℂ} {D : Set V}
    (cT : ContDiffAt ℝ 6 𝒯 (p₀, v₀)) (small : ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀ - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) (ct : ContDiffAt ℝ 6 T (p₀, x₀)) (e₀ : 𝒯 (p₀, v₀) = (x₀, T (p₀, x₀)))
    (lower : ∀ᶠ p in 𝓝 p₀, ∀ v ∈ D, ‖v - v₀‖ ≤ 2 * ‖𝒯 (p, v) - 𝒯 (p, v₀)‖) :
    ∃ Y : P × ℂ → ℂ, ContDiffAt ℝ 6 Y (p₀, x₀) ∧ ∀ᶠ q : P × ℂ in 𝓝 (p₀, x₀), ∀ v ∈ D, 𝒯 (q.1, v) = (q.2, T q) → v.1 = Y q := by
  have dT : HasFDerivAt (fun v => 𝒯 (p₀, v)) (fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀) v₀ :=
    (DifferentiableAt.comp v₀ (g := 𝒯) (f := fun v => (p₀, v)) (cT.differentiableAt (by norm_num)) (by fun_prop)).hasFDerivAt
  obtain ⟨e, he⟩ := equiv_of_injective (D := fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀) ((injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := ContinuousLinearMap.le_of_opNorm_le _ small v
    rw [ContinuousLinearMap.sub_apply] at h
    change ‖fderiv ℝ (fun v => 𝒯 (p₀, v)) v₀ v - v‖ ≤ _ at h
    rw [hv, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v]))
  rw [← he] at dT
  obtain ⟨g, cg, -, near⟩ := exists_local_solution (n := 6) (by norm_num) cT dT
  rw [e₀] at cg
  refine ⟨fun y => (g (y.1, (y.2, T y))).1,
    (ContDiffAt.comp (p₀, x₀) (g := g) (f := fun z : P × ℂ => (z.1, (z.2, T z))) cg (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ct))).fst, ?_⟩
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp near
  have c1 : ContinuousAt (fun q : P × ℂ => (q.2, T q)) (p₀, x₀) := continuousAt_snd.prodMk ct.continuousAt
  have c2 : ContinuousAt (fun q : P × ℂ => 𝒯 (q.1, v₀)) (p₀, x₀) :=
    ContinuousAt.comp (g := 𝒯) (f := fun q : P × ℂ => (q.1, v₀)) cT.continuousAt (continuousAt_fst.prodMk continuousAt_const)
  have t1 : ContinuousAt (fun q : P × ℂ => 2 * ‖(q.2, T q) - 𝒯 (q.1, v₀)‖) (p₀, x₀) := continuousAt_const.mul (c1.sub c2).norm
  have t2 := t1.eventually (gt_mem_nhds (show 2 * ‖(x₀, T (p₀, x₀)) - 𝒯 (p₀, v₀)‖ < ε by rw [e₀, sub_self, norm_zero, mul_zero]; exact hε))
  filter_upwards [t2, (continuousAt_fst (p := (p₀, x₀))).eventually (Metric.ball_mem_nhds _ hε), (continuousAt_fst (p := (p₀, x₀))).eventually lower] with q h1 h2 lower v hv e
  have h3 := lower v hv
  rw [e] at h3
  have h4 := near (y := (q.1, v)) (max_lt h2 (by change dist v v₀ < ε; rw [dist_eq_norm]; exact h3.trans_lt h1))
  change g (q.1, 𝒯 (q.1, v)) = v at h4
  rw [e] at h4
  exact (congrArg Prod.fst h4).symm

/-- The collar of one end of a bridge in the coordinates of the recentred tube; `ρ = √τ`. -/
structure IsTubeCollar (ρ : ℝ) (q : Pl) (f : ℂ → ℝ) (Φ ξ : ℂ → ℂ) (H : ℂ → ℝ) : Prop where
  form : ∀ y : ℂ, y ≠ 0 → Φ y = y + cutBump (‖y‖ / (5 / 2 * ρ)) • (Φ ((5 / 2 * ρ) • dir y) - (5 / 2 * ρ) • dir y)
  move : ∀ y ∈ side true, Φ y ∈ side true ∧ ‖Φ y - y‖ ≤ 5 / 2 * ρ / 200
  near : ∀ y ∈ side true, 13 / 20 * (5 / 2 * ρ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * ρ) → y + ξ y ∈ side true ∧ ‖ξ y‖ ≤ 5 / 2 * ρ / 200 ∧ |H y| ≤ ρ
  point : ∀ y ∈ side true, 13 / 20 * (5 / 2 * ρ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * ρ) → stackTube q (y, H y) = (y + ξ y, f (y + ξ y))
  smooth : ∀ y ∈ side true, 13 / 20 * (5 / 2 * ρ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * ρ) → DifferentiableWithinAt ℝ H (side true) y
  unique : ∀ y ∈ side true, 13 / 20 * (5 / 2 * ρ) < ‖y‖ → ‖y‖ < 37 / 20 * (5 / 2 * ρ) → ∀ w ∈ side true, ‖w - y‖ ≤ 5 / 2 * ρ / 10 → ∀ h : ℝ, |h| ≤ 7 * ρ → stackTube q (y, h) = (w, f w) → w = y + ξ y ∧ h = H y
  cut : ∀ x ∈ side true, ‖x‖ = 5 / 2 * ρ → stackTube q (Φ x, H (Φ x)) = (x, f x)

/-- `f x` is near `(x₀, w₀)` one function of `L x` and the point of the closed half plane. -/
def LocalProfile {X P : Type} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set X) (L : X → P) (f : X → ℂ → E) (x₀ : X) (w₀ : ℂ) : Prop :=
  ∃ T : P × ℂ → E, ContDiffAt ℝ 6 T (L x₀, w₀) ∧ ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), f y.1 y.2 = T (L y.1, y.2)

section family
variable {X P : Type} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set X} {L : X → P} {x₀ : X} {pr : P → Pl} {ρ r : ℝ} {f : X → ℂ → ℝ} {Φ ξ : X → ℂ → ℂ} {H : X → ℂ → ℝ}

/-- The height of the collars is locally one function of `L x` and the point. -/
theorem stack_height_local [CompleteSpace P]
    (tube : ∀ q : Pl, ‖q‖ < r → (∀ v : V, ‖v‖ < r → ContDiffAt ℝ 6 (fun z : Pl × V => stackTube z.1 z.2) (q, v) ∧ (q, halfTube (4 / 5) 0 v) ∈ backOpen ∧
        ‖fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) ∧ ∀ v w : V, ‖v‖ < r → ‖w‖ < r → ‖v - w‖ ≤ 2 * ‖stackTube q v - stackTube q w‖)
    (hρ : 0 < ρ) (hρr : 7 * ρ < r) (hx₀ : x₀ ∈ s) (cL : ContinuousWithinAt L s x₀) (cp : ContDiff ℝ ∞ pr) (sp : ‖pr (L x₀)‖ < r) (data : ∀ x ∈ s, IsTubeCollar ρ (pr (L x)) (f x) (Φ x) (ξ x) (H x))
    (prof : ∀ w ∈ side true, 3 / 5 * (5 / 2 * ρ) < ‖w‖ → ‖w‖ < 19 / 10 * (5 / 2 * ρ) → LocalProfile s L f x₀ w)
    {y₀ : ℂ} (re0 : y₀ ∈ side true) (l0 : 7 / 10 * (5 / 2 * ρ) < ‖y₀‖) (l1 : ‖y₀‖ < 7 / 4 * (5 / 2 * ρ)) : LocalProfile s L H x₀ y₀ := by
  let 𝒯 : P × V → V := fun y => stackTube (pr y.1) y.2
  obtain ⟨tb, -⟩ := tube _ sp
  have cT (v : V) (hv : ‖v‖ < r) : ContDiffAt ℝ 6 𝒯 (L x₀, v) :=
    ContDiffAt.comp (L x₀, v) (g := fun z : Pl × V => stackTube z.1 z.2) (f := fun y : P × V => (pr y.1, y.2)) (tb v hv).1
      ((ContDiffAt.comp (L x₀, v) (g := pr) (f := fun y : P × V => y.1) (cp.contDiffAt.of_le (by simp)) contDiffAt_fst).prodMk contDiffAt_snd)
  have D₀ := data x₀ hx₀
  have small2 (y : ℂ) (t : ℝ) (hy : ‖y‖ < 7 / 4 * (5 / 2 * ρ)) (ht : |t| ≤ 7 * ρ) : ‖((y, t) : V)‖ < r := (max_le (by change ‖y‖ ≤ 7 * ρ; linarith) ht).trans_lt hρr
  have local₀ (x : ℂ) (x0 : x ∈ side true) (hx : ‖x - y₀‖ ≤ 5 / 2 * ρ / 150) := prof x x0 (by
      have := norm_sub_norm_le y₀ x
      rw [norm_sub_rev] at this; linarith) (by have := norm_sub_norm_le x y₀; linarith)
  have at₀ {x : ℂ} {T : P × ℂ → ℝ} (ev : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, x), f y.1 y.2 = T (L y.1, y.2)) : ∀ᶠ w in 𝓝[side true] x, f x₀ w = T (L x₀, w) := by
    have c : Tendsto (fun w : ℂ => (x₀, w)) (𝓝[side true] x) (𝓝[s ×ˢ side true] (x₀, x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((Continuous.prodMk_right x₀).tendsto x).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun w hw => ⟨hx₀, hw⟩⟩
    exact c.eventually ev
  have a1 : 13 / 20 * (5 / 2 * ρ) < ‖y₀‖ := by linarith
  have a2 : ‖y₀‖ < 37 / 20 * (5 / 2 * ρ) := by linarith
  let X₀ : ℂ → ℂ := fun y => y + ξ x₀ y
  obtain ⟨n0, n1, n2⟩ := D₀.near y₀ re0 a1 a2
  have nX (y : ℂ) : ‖X₀ y - y‖ = ‖ξ x₀ y‖ := by simp only [X₀, add_sub_cancel_left]
  obtain ⟨T, cTf, ev⟩ := local₀ (X₀ y₀) n0 (by rw [nX]; linarith)
  have dH := D₀.smooth y₀ re0 a1 a2
  have ring₀ : ∀ᶠ y : ℂ in 𝓝[side true] y₀, y ∈ side true ∧ 7 / 10 * (5 / 2 * ρ) < ‖y‖ ∧ ‖y‖ < 7 / 4 * (5 / 2 * ρ) :=
    eventually_mem_nhdsWithin.and (((continuous_norm.continuousAt.eventually (lt_mem_nhds l0)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds l1))).filter_mono nhdsWithin_le_nhds)
  have pt₀ : ∀ᶠ y : ℂ in 𝓝[side true] y₀, 𝒯 (L x₀, (y, H x₀ y)) = (X₀ y, f x₀ (X₀ y)) ∧ X₀ y ∈ side true := by
    filter_upwards [ring₀] with y hy
    have k1 : 13 / 20 * (5 / 2 * ρ) < ‖y‖ := by linarith [hy.2.1]
    have k2 : ‖y‖ < 37 / 20 * (5 / 2 * ρ) := by linarith [hy.2.2]
    exact ⟨D₀.point y hy.1 k1 k2, (D₀.near y hy.1 k1 k2).1⟩
  have nv := small2 y₀ _ l1 (n2.trans (by linarith))
  have cX : ContinuousWithinAt X₀ (side true) y₀ := by
    have h : ContinuousWithinAt (fun y => (𝒯 (L x₀, (y, H x₀ y))).1) (side true) y₀ :=
      ((cT (y₀, H x₀ y₀) nv).continuousAt.comp_continuousWithinAt (f := fun y => (L x₀, (y, H x₀ y))) (continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk dH.continuousWithinAt))).fst
    exact h.congr_of_eventuallyEq (pt₀.mono fun y h => (congrArg Prod.fst h.1).symm) (congrArg Prod.fst (pt₀.self_of_nhdsWithin re0).1).symm
  have cX' : Tendsto X₀ (𝓝[side true] y₀) (𝓝[side true] (X₀ y₀)) := tendsto_nhdsWithin_iff.mpr ⟨cX.tendsto, pt₀.mono fun y h => h.2⟩
  obtain ⟨Xf, Sf, -, cSf, sol⟩ := exists_height_function_within (𝒯 := 𝒯) (t := T) (p₀ := L x₀) (y₀ := y₀) (x₀ := X₀ y₀) (s₀ := H x₀ y₀) (n := 6) (by norm_num) (side_unique true y₀ re0) re0
    (cT _ nv) (tb _ nv).2.2 cTf dH rfl rfl (by
      filter_upwards [pt₀, cX'.eventually (at₀ ev)] with y h1 h2
      rw [h1.1, h2])
  refine ⟨Sf, cSf, ?_⟩
  let Q : Set V := (closedBall y₀ (5 / 2 * ρ / 150) ∩ side true) ×ˢ Icc (-(7 * ρ)) (7 * ρ)
  have cQ : IsCompact Q := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)).prod isCompact_Icc
  have key : ∀ᶠ y : X × ℂ in 𝓝 (x₀, y₀), ∀ w ∈ Q, y.1 ∈ s → w.1 ∈ side true → 𝒯 (L y.1, (y.2, w.2)) = (w.1, f y.1 w.1) → w.2 = Sf (L y.1, y.2) := by
    refine cQ.eventually_forall_of_forall_eventually fun w hw => ?_
    let D : Set ((X × ℂ) × V) := {v | v.1.1 ∈ s ∧ v.2.1 ∈ side true}
    have cL' : ContinuousWithinAt (fun v : (X × ℂ) × V => L v.1.1) D ((x₀, y₀), w) :=
      ContinuousWithinAt.comp (g := L) (f := fun v : (X × ℂ) × V => v.1.1) (t := s) cL (by fun_prop) fun v hv => hv.1
    obtain ⟨T', cT', ev'⟩ := local₀ w.1 hw.1.2 (mem_closedBall_iff_norm.mp hw.1.1)
    have tq : Tendsto (fun v : (X × ℂ) × V => (v.1.1, v.2.1)) (𝓝[D] ((x₀, y₀), w)) (𝓝[s ×ˢ side true] (x₀, w.1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun v : (X × ℂ) × V => (v.1.1, v.2.1)).tendsto ((x₀, y₀), w)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun v hv => ⟨hv.1, hv.2⟩⟩
    have prof' := tq.eventually ev'
    have nw := small2 y₀ w.2 l1 (abs_le.mpr hw.2)
    have c1 : ContinuousWithinAt (fun v : (X × ℂ) × V => 𝒯 (L v.1.1, (v.1.2, v.2.2))) D ((x₀, y₀), w) :=
      ContinuousAt.comp_continuousWithinAt (g := 𝒯) (f := fun v : (X × ℂ) × V => (L v.1.1, (v.1.2, v.2.2))) (cT (y₀, w.2) nw).continuousAt (cL'.prodMk (by fun_prop))
    have c2 : ContinuousWithinAt (fun v : (X × ℂ) × V => (v.2.1, T' (L v.1.1, v.2.1))) D ((x₀, y₀), w) :=
      ContinuousWithinAt.prodMk (by fun_prop) (ContinuousAt.comp_continuousWithinAt (g := T') (f := fun v : (X × ℂ) × V => (L v.1.1, v.2.1)) cT'.continuousAt (cL'.prodMk (by fun_prop)))
    suffices h : ∀ᶠ v in 𝓝[D] ((x₀, y₀), w), 𝒯 (L v.1.1, (v.1.2, v.2.2)) = (v.2.1, T' (L v.1.1, v.2.1)) → v.2.2 = Sf (L v.1.1, v.1.2) by
      filter_upwards [eventually_nhdsWithin_iff.mp h, eventually_nhdsWithin_iff.mp prof'] with v h1 h2 hv hv0 e
      exact h1 ⟨hv, hv0⟩ (by rw [e, h2 ⟨hv, hv0⟩])
    by_cases e : 𝒯 (L x₀, (y₀, w.2)) = (w.1, T' (L x₀, w.1))
    · have e' : stackTube (pr (L x₀)) (y₀, w.2) = (w.1, f x₀ w.1) := by
        rw [(at₀ ev').self_of_nhdsWithin hw.1.2, ← e]
      obtain ⟨e1, e2⟩ := D₀.unique y₀ re0 a1 a2 w.1 hw.1.2 ((mem_closedBall_iff_norm.mp hw.1.1).trans (by linarith)) w.2 (abs_le.mpr hw.2) e'
      obtain rfl : w = (X₀ y₀, H x₀ y₀) := Prod.ext e1 e2
      have c3 : ContinuousWithinAt (fun v : (X × ℂ) × V => ((L v.1.1, v.1.2), v.2)) D ((x₀, y₀), (X₀ y₀, H x₀ y₀)) := (cL'.prodMk (by fun_prop)).prodMk (by fun_prop)
      filter_upwards [c3.tendsto.eventually sol, prof', tq.eventually ev] with v h1 h2 h3 h
      exact (h1 (h.trans (Prod.ext rfl (h2.symm.trans h3)))).2
    · filter_upwards [(c1.prodMk c2).tendsto.eventually ((isClosed_diagonal (X := V)).isOpen_compl.mem_nhds e)] with v h1 h2
      exact absurd h2 h1
  have ring : ∀ᶠ y : X × ℂ in 𝓝 (x₀, y₀), ‖y.2 - y₀‖ ≤ 5 / 2 * ρ / 1000 := by
    have h1 : ContinuousAt (fun y : X × ℂ => ‖y.2 - y₀‖) (x₀, y₀) := by fun_prop
    exact h1.eventually (ge_mem_nhds (by simp only [sub_self, norm_zero]; positivity))
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, ring.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y h1 h2 hy
  have k1 : 13 / 20 * (5 / 2 * ρ) < ‖y.2‖ := by
    have := norm_sub_norm_le y₀ y.2
    rw [norm_sub_rev] at this; linarith
  have k2 : ‖y.2‖ < 37 / 20 * (5 / 2 * ρ) := by have := norm_sub_norm_le y.2 y₀; linarith
  obtain ⟨m1, m2, m3⟩ := (data y.1 hy.1).near y.2 hy.2 k1 k2
  refine h1 (y.2 + ξ y.1 y.2, H y.1 y.2) ⟨⟨mem_closedBall_iff_norm.mpr ?_, m1⟩, abs_le.mp (m3.trans (by linarith))⟩ hy.1 m1 ((data y.1 hy.1).point y.2 hy.2 k1 k2)
  have := norm_add_le (y.2 - y₀) (ξ y.1 y.2)
  rw [show y.2 - y₀ + ξ y.1 y.2 = y.2 + ξ y.1 y.2 - y₀ by ring] at this
  linarith

/-- **The collar charts are locally one function of `L x` and the point.** -/
theorem stack_collar_local [CompleteSpace P]
    (tube : ∀ q : Pl, ‖q‖ < r → (∀ v : V, ‖v‖ < r → ContDiffAt ℝ 6 (fun z : Pl × V => stackTube z.1 z.2) (q, v) ∧ (q, halfTube (4 / 5) 0 v) ∈ backOpen ∧
        ‖fderiv ℝ (stackTube q) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) ∧ ∀ v w : V, ‖v‖ < r → ‖w‖ < r → ‖v - w‖ ≤ 2 * ‖stackTube q v - stackTube q w‖)
    (ends : ∀ v : V, ‖v‖ < r → ContDiffAt ℝ ∞ (fun y : V => endpoint (halfPhase (4 / 5) 0 y.1, y.2)) v)
    (hρ : 0 < ρ) (hρr : 7 * ρ < r) (hx₀ : x₀ ∈ s) (cL : ContinuousWithinAt L s x₀) (cp : ContDiff ℝ ∞ pr) (sp : ‖pr (L x₀)‖ < r) (data : ∀ x ∈ s, IsTubeCollar ρ (pr (L x)) (f x) (Φ x) (ξ x) (H x))
    (prof : ∀ w ∈ side true, 3 / 5 * (5 / 2 * ρ) < ‖w‖ → ‖w‖ < 19 / 10 * (5 / 2 * ρ) → LocalProfile s L f x₀ w)
    {y₀ : ℂ} (re0 : y₀ ∈ side true) (l0 : 3 / 4 * (5 / 2 * ρ) < ‖y₀‖) (l1 : ‖y₀‖ < 7 / 4 * (5 / 2 * ρ)) :
    LocalProfile s L (fun x y => endpoint (halfPhase (4 / 5) 0 (Φ x y), H x (Φ x y))) x₀ y₀ := by
  let 𝒯 : P × V → V := fun y => stackTube (pr y.1) y.2
  obtain ⟨tb, -⟩ := tube _ sp
  have cT (v : V) (hv : ‖v‖ < r) : ContDiffAt ℝ 6 𝒯 (L x₀, v) :=
    ContDiffAt.comp (L x₀, v) (g := fun z : Pl × V => stackTube z.1 z.2) (f := fun y : P × V => (pr y.1, y.2)) (tb v hv).1
      ((ContDiffAt.comp (L x₀, v) (g := pr) (f := fun y : P × V => y.1) (cp.contDiffAt.of_le (by simp)) contDiffAt_fst).prodMk contDiffAt_snd)
  have D₀ := data x₀ hx₀
  set R := 5 / 2 * ρ with hR
  have R0 : 0 < R := by positivity
  have y00 : y₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  let u₀ := R • dir y₀
  have ncut {y : ℂ} (hy : y ≠ 0) : ‖R • dir y‖ = R := by rw [norm_smul, norm_dir hy, mul_one, Real.norm_of_nonneg R0.le]
  have cre {y : ℂ} (hy : y ∈ side true) : R • dir y ∈ side true := by
    change 0 ≤ (R • (‖y‖⁻¹ • y)).re
    have : 0 ≤ y.re := hy
    rw [Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    positivity
  have cutring {x w : ℂ} (hx : ‖x‖ = R) (h : ‖w - x‖ ≤ R / 200) : 13 / 20 * R < ‖w‖ ∧ ‖w‖ < 37 / 20 * R := by
    have a1 := norm_sub_norm_le w x
    have a2 := norm_sub_norm_le x w
    rw [norm_sub_rev] at a2
    constructor <;> linarith
  -- the point of the cut of the collar `x`
  have cutpt (x : X) (hx : x ∈ s) (u : ℂ) (u0 : u ∈ side true) (hu : ‖u‖ = R) : ‖((Φ x u, H x (Φ x u)) : V)‖ < r := by
    obtain ⟨m1, m2⟩ := (data x hx).move u u0
    obtain ⟨k1, k2⟩ := cutring hu m2
    have m3 := ((data x hx).near _ m1 k1 k2).2.2
    exact (max_le (by change ‖Φ x u‖ ≤ 7 * ρ; linarith) (by change |H x (Φ x u)| ≤ 7 * ρ; linarith) : ‖((Φ x u, H x (Φ x u)) : V)‖ ≤ 7 * ρ).trans_lt hρr
  obtain ⟨T, cTf, ev⟩ := prof u₀ (cre re0) (by rw [ncut y00]; linarith) (by rw [ncut y00]; linarith)
  have lv₀ := cutpt x₀ hx₀ u₀ (cre re0) (ncut y00)
  have ev₀ : f x₀ u₀ = T (L x₀, u₀) := ev.self_of_nhdsWithin ⟨hx₀, cre re0⟩
  have pre : ∀ᶠ p in 𝓝 (L x₀), ‖pr p‖ < r := cp.continuous.norm.continuousAt.eventually (gt_mem_nhds sp)
  obtain ⟨Yf, cY, solY⟩ := exists_base_near (D := {v : V | ‖v‖ < r}) (cT _ lv₀) (tb _ lv₀).2.2 cTf ((D₀.cut u₀ (cre re0) (ncut y00)).trans (by rw [ev₀]))
    (pre.mono fun p hp v hv => (tube _ hp).2 v _ hv lv₀)
  have cL' (y : ℂ) : ContinuousWithinAt (fun v : X × ℂ => L v.1) (s ×ˢ side true) (x₀, y) :=
    ContinuousWithinAt.comp (g := L) (f := fun v : X × ℂ => v.1) (t := s) cL continuousWithinAt_fst fun v hv => hv.1
  let Φf : P × ℂ → ℂ := fun y => y.2 + cutBump (‖y.2‖ / R) • (Yf (y.1, R • dir y.2) - R • dir y.2)
  have cn : ContDiffAt ℝ 6 (fun y : P × ℂ => ‖y.2‖) (L x₀, y₀) := contDiffAt_snd.norm ℝ y00
  have cd : ContDiffAt ℝ 6 (fun y : P × ℂ => R • dir y.2) (L x₀, y₀) := by
    have h : ContDiffAt ℝ 6 (fun y : P × ℂ => ‖y.2‖⁻¹ • y.2) (L x₀, y₀) := (cn.inv (norm_ne_zero_iff.mpr y00)).smul contDiffAt_snd
    exact h.const_smul R
  have cΦ : ContDiffAt ℝ 6 Φf (L x₀, y₀) := contDiffAt_snd.add ((cutBump.contDiff.contDiffAt.comp _ (cn.div_const R)).smul
    ((ContDiffAt.comp (L x₀, y₀) (g := Yf) (f := fun y : P × ℂ => (y.1, R • dir y.2)) cY (contDiffAt_fst.prodMk cd)).sub cd))
  have c0 : ContinuousAt (fun y : ℂ => R • dir y) y₀ := (dir_smooth y00).continuousAt.const_smul R
  have toCut : Tendsto (fun y : X × ℂ => (y.1, R • dir y.2)) (𝓝[s ×ˢ side true] (x₀, y₀)) (𝓝[s ×ˢ side true] (x₀, u₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_fst (p := (x₀, y₀))).prodMk (ContinuousAt.comp (g := fun y : ℂ => R • dir y) (f := fun y : X × ℂ => y.2) c0 continuousAt_snd)).continuousWithinAt.tendsto,
      eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, cre hy.2⟩⟩
  have ne0 : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, y₀), y.2 ≠ 0 := ((continuousAt_snd (p := (x₀, y₀))).eventually_ne y00).filter_mono nhdsWithin_le_nhds
  have base : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, u₀), ∀ v ∈ {v : V | ‖v‖ < r}, 𝒯 (L y.1, v) = (y.2, T (L y.1, y.2)) → v.1 = Yf (L y.1, y.2) :=
    ((cL' u₀).prodMk continuousWithinAt_snd).tendsto.eventually solY
  have collar : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, y₀), Φ y.1 y.2 = Φf (L y.1, y.2) := by
    filter_upwards [toCut.eventually base, toCut.eventually ev, ne0, eventually_mem_nhdsWithin] with y h1 h2 h3 hy
    have pt := (data y.1 hy.1).cut _ (cre hy.2) (ncut h3)
    rw [h2] at pt
    have := h1 _ (cutpt y.1 hy.1 _ (cre hy.2) (ncut h3)) pt
    rw [(data y.1 hy.1).form _ h3]
    change _ = y.2 + cutBump (‖y.2‖ / R) • (Yf (L y.1, R • dir y.2) - R • dir y.2)
    rw [← this]
  let w₀ := Φf (L x₀, y₀)
  have ew : Φ x₀ y₀ = w₀ := collar.self_of_nhdsWithin ⟨hx₀, re0⟩
  obtain ⟨w0, wm⟩ := D₀.move y₀ re0
  rw [ew] at w0 wm
  have w1 : 7 / 10 * R < ‖w₀‖ := by
    have a := norm_sub_norm_le y₀ w₀
    rw [norm_sub_rev] at a
    linarith
  have w2 : ‖w₀‖ < 7 / 4 * R := by
    rcases le_or_gt (5 / 4 * R) ‖y₀‖ with h | h
    · have z0 : cutBump (‖y₀‖ / R) = 0 := by
        refine cutBump.zero_of_le_dist ?_
        have h' : 5 / 4 ≤ ‖y₀‖ / R := by rw [le_div_iff₀ R0]; exact h
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        change (1 / 4 : ℝ) ≤ _
        linarith
      have : w₀ = y₀ := by
        change y₀ + cutBump (‖y₀‖ / R) • _ = y₀
        rw [z0, zero_smul, add_zero]
      rw [this]; exact l1
    · have a := norm_sub_norm_le w₀ y₀
      linarith
  obtain ⟨Sf, cS, sol⟩ := stack_height_local tube hρ hρr hx₀ cL cp sp data prof w0 w1 w2
  have cSΦ : ContDiffAt ℝ 6 (fun y : P × ℂ => Sf (y.1, Φf y)) (L x₀, y₀) :=
    ContDiffAt.comp (L x₀, y₀) (g := Sf) (f := fun y : P × ℂ => (y.1, Φf y)) cS (contDiffAt_fst.prodMk cΦ)
  have nw₀ : ‖((w₀, Sf (L x₀, w₀)) : V)‖ < r := by
    have eH : H x₀ w₀ = Sf (L x₀, w₀) := sol.self_of_nhdsWithin ⟨hx₀, w0⟩
    have b1 := (D₀.near w₀ w0 (by linarith) (by linarith)).2.2
    rw [← eH]
    exact (max_le (by change ‖w₀‖ ≤ 7 * ρ; linarith) (by change |H x₀ w₀| ≤ 7 * ρ; linarith) : ‖((w₀, H x₀ w₀) : V)‖ ≤ 7 * ρ).trans_lt hρr
  refine ⟨fun y => endpoint (halfPhase (4 / 5) 0 (Φf y), Sf (y.1, Φf y)), ContDiffAt.comp (L x₀, y₀) (g := fun v : V => endpoint (halfPhase (4 / 5) 0 v.1, v.2)) (f := fun y : P × ℂ => (Φf y, Sf (y.1, Φf y)))
    ((ends _ nw₀).of_le (by simp)) (cΦ.prodMk cSΦ), ?_⟩
  have cw : ContinuousWithinAt (fun y : X × ℂ => Φf (L y.1, y.2)) (s ×ˢ side true) (x₀, y₀) :=
    ContinuousAt.comp_continuousWithinAt (g := Φf) (f := fun y : X × ℂ => (L y.1, y.2)) cΦ.continuousAt ((cL' y₀).prodMk continuousWithinAt_snd)
  have toW : Tendsto (fun y : X × ℂ => (y.1, Φf (L y.1, y.2))) (𝓝[s ×ˢ side true] (x₀, y₀)) (𝓝 (x₀, w₀)) := (continuousWithinAt_fst.prodMk cw).tendsto
  filter_upwards [collar, toW.eventually (eventually_nhdsWithin_iff.mp sol), eventually_mem_nhdsWithin] with y h1 h2 hy
  have q0 := ((data y.1 hy.1).move y.2 hy.2).1
  rw [h1] at q0
  rw [h1, h2 ⟨hy.1, q0⟩]
end family


end SteklovLean.Realization.Assembly
