module

public import SteklovLean.Realization.Analytic.OuterForce
public import SteklovLean.Realization.Analytic.UniformTube

@[expose] public section

/-! **lem:continuity: the normal tubes of the boundary marks do not depend on the angle.** The auxiliary metric is invariant under rotations about the axis of the catenoid. Hence the tube of a boundary mark in the
frame of the mark is the same for all angles, and the points on the normals at the angle `θ` are the rotated points at the angle `0`. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "V" => ℂ × ℝ
local notation "spray" => articleSectionTwoAuxiliaryAmbientGeodesicSpray

theorem spray_isometry (O : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (q : ExteriorAmbient × ExteriorAmbient) : spray (O q.1, O q.2) = (O (spray q).1, O (spray q).2) := by
  unfold articleSectionTwoAuxiliaryAmbientGeodesicSpray
  simp only [O.norm_map, O.inner_map_map, map_smul, map_sub]

/-- The endpoint of a normal geodesic turns with an isometry that fixes the origin. -/
theorem endpoint_isometry (O : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {z : (ExteriorAmbient × ExteriorAmbient) × ℝ} {g : ℝ → ExteriorAmbient × ExteriorAmbient} (h0 : g 0 = z.1)
    (hg : ∀ t ∈ Ioo (-2 : ℝ) 2, (g (z.2 * t)).1 ≠ 0 ∧ HasDerivAt g (spray (g (z.2 * t))) (z.2 * t)) : endpoint ((O z.1.1, O z.1.2), z.2) = O (endpoint z) := by
  rw [(flow_endpoint h0 hg).1]
  refine (flow_endpoint (z := ((O z.1.1, O z.1.2), z.2)) (g := fun t => (O (g t).1, O (g t).2)) (by simp only [h0]) fun t ht => ?_).1
  obtain ⟨n, d⟩ := hg t ht
  refine ⟨fun h => n (O.injective (h.trans (map_zero O).symm)), ?_⟩
  change HasDerivAt _ (spray (O (g (z.2 * t)).1, O (g (z.2 * t)).2)) (z.2 * t)
  rw [spray_isometry]
  exact (O.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ d.hasFDerivAt.fst.hasDerivAt).prodMk (O.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ d.hasFDerivAt.snd.hasDerivAt) |>.congr_deriv (by simp)

/-- The rotation about the axis by the angle `θ`. -/
def turn (θ : ℝ) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient := articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)

theorem turn_position (c t θ x : ℝ) : turn θ (annulusPosition c t x) = annulusPosition c t (θ + x) ∧ turn θ (annulusNormal t x) = annulusNormal t (θ + x) := by
  constructor
  · change articleAnnulusAzimuthRotation (θ : Real.Angle) _ = _
    ext i
    fin_cases i <;> simp [articleAnnulusAzimuthRotation, annulusPosition, annulusCoordinates, Real.cos_add, Real.sin_add] <;> ring_nf
  · change articleAnnulusAzimuthRotation (θ : Real.Angle) _ = _
    ext i
    fin_cases i <;> simp [articleAnnulusAzimuthRotation, annulusNormal, Real.cos_add, Real.sin_add] <;> ring

theorem turn_halfPhase (c θ : ℝ) (w : ℂ) : halfPhase c θ w = (turn θ (halfPhase c 0 w).1, turn θ (halfPhase c 0 w).2) := by
  have e : markPoint c θ w = ((markPoint c 0 w).1, θ + (markPoint c 0 w).2) := by simp [markPoint]
  obtain ⟨p1, p2⟩ := turn_position c (markPoint c 0 w).1 θ (markPoint c 0 w).2
  have h1 : (normalPhase c (markPoint c θ w)).1 = turn θ (normalPhase c (markPoint c 0 w)).1 := by rw [e]; exact p1.symm
  have h2 : (normalPhase c (markPoint c θ w)).2 = turn θ (normalPhase c (markPoint c 0 w)).2 := by rw [e]; exact p2.symm
  unfold halfPhase
  rw [h1, h2, (turn θ).norm_map, map_smul]

/-- **The normals and the tubes at all angles**, with one radius for all `1/2 ≤ c ≤ 3/4`: the points on the normals are turned, the tube in the frame of the mark is the same and is smooth. -/
theorem half_tube_turn : ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 3 / 4 →
    (∀ y : V, ‖y‖ < r → ContDiffAt ℝ ∞ (halfTube c 0) y ∧ ContDiffAt ℝ ∞ (fun y : V => endpoint (halfPhase c 0 y.1, y.2)) y) ∧
    ∀ (θ : ℝ) (y : V), ‖y‖ < r → endpoint (halfPhase c θ y.1, y.2) = turn θ (endpoint (halfPhase c 0 y.1, y.2)) ∧ halfTube c θ y = halfTube c 0 y := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  let K : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) (3 / 4) ×ˢ {0}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  obtain ⟨r, hr, mO, bd⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
  refine ⟨r, hr, fun c c1 c2 => ?_⟩
  have mK : ((c, 0) : ℝ × ℝ) ∈ K := ⟨⟨c1, c2⟩, rfl⟩
  have good (y : V) (hy : ‖y‖ < r) : tubeGood η U β c 0 y := gO _ (mO _ mK y (mem_ball_zero_iff.mpr hy))
  have hc : 0 < c := by linarith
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
  · have e : endpoint (halfPhase c θ y.1, y.2) = turn θ (endpoint (halfPhase c 0 y.1, y.2)) := by
      rw [turn_halfPhase c θ y.1]
      exact endpoint_isometry (turn θ) (z := (halfPhase c 0 y.1, y.2)) (g := fun s => β (halfPhase c 0 y.1, s)) (β0 _ (good y hy).2.1) (fl y hy)
    refine ⟨e, ?_⟩
    have fr (X : ExteriorAmbient) : articleAnnulusInverseFrameLinear c θ 0 (turn θ X) = articleAnnulusInverseFrameLinear c 0 0 X := by
      have h1 : (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm (turn θ X) = X := (turn θ).symm_apply_apply X
      have h2 : (articleAnnulusAzimuthRotationLinearIsometryEquiv ((0 : ℝ) : Real.Angle)).symm X = X := by
        refine (LinearIsometryEquiv.symm_apply_eq _).mpr ?_
        change X = articleAnnulusAzimuthRotation _ X
        ext i
        fin_cases i <;> simp [articleAnnulusAzimuthRotation]
      change articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0 ((articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm (turn θ X)) =
        articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0 ((articleAnnulusAzimuthRotationLinearIsometryEquiv ((0 : ℝ) : Real.Angle)).symm X)
      rw [h1, h2]
    unfold halfTube
    rw [e, fr]


end Steklov.Realization.Analytic.Collar
