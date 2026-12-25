module

public import SteklovLean.Realization.Analytic.CollarChart
public import SteklovLean.Realization.Analytic.FullSheetBound
public import SteklovLean.Realization.Analytic.OuterTracking
public import SteklovLean.Realization.Analytic.PatchC2Norm
public import SteklovLean.Realization.Finite.StackGraphChart

@[expose] public section

/-! **The collar of a full centre and the shell of its outer sheets.** The points of the catenoid with marked coordinate `ρ ≤ |y| ≤ 6ρ` lie in the shell `fullShell`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem endpoint_at_zero {z : ExteriorAmbient × ExteriorAmbient} (hz : z.1 ≠ 0) : endpoint (z, 0) = z.1 := by
  let v := articleSectionTwoAuxiliaryAmbientGeodesicSpray z
  have g0 : (z + (0 : ℝ) • v) = z := by rw [zero_smul, add_zero]
  have h := (flow_endpoint (z := (z, 0)) (g := fun s => z + s • v) g0 fun t _ => by
    simp only [zero_mul]
    rw [g0]
    refine ⟨hz, ?_⟩
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z).1
  rw [h]
  simp

theorem chartSplit_norm (W : ExteriorAmbient) : ‖(chartSplit W).1‖ ≤ ‖W‖ ∧ ‖W‖ ≤ ‖(chartSplit W).1‖ + |(chartSplit W).2| := by
  have e : ‖W‖ ^ 2 = ‖(chartSplit W).1‖ ^ 2 + |(chartSplit W).2| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Real.norm_eq_abs, sq_abs]
    change W.ofLp 0 ^ 2 + W.ofLp 1 ^ 2 + W.ofLp 2 ^ 2 = W.ofLp 0 * W.ofLp 0 + W.ofLp 1 * W.ofLp 1 + W.ofLp 2 ^ 2
    ring
  have a := norm_nonneg W
  have b := norm_nonneg (chartSplit W).1
  have c := abs_nonneg (chartSplit W).2
  constructor
  · exact le_of_sq_le_sq (by nlinarith) a
  · exact le_of_sq_le_sq (by nlinarith) (by positivity)

/-- The points with marked coordinate `ρ ≤ |y| ≤ 6ρ` lie in the interior of the shell, for small `ρ`, uniformly in the centre. -/
theorem strip_mem_shell : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)), Real.artanh c + 1 ≤ (p.1 : ℝ) → 12 ≤ annulusRadius c p.1 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ∀ y : ℂ, ρ ≤ ‖y‖ → ‖y‖ ≤ 6 * ρ →
      ρ / 2 < centreDistance p (cylinderPoint (Real.artanh c) (markStrip p y)) ∧ centreDistance p (cylinderPoint (Real.artanh c) (markStrip p y)) < 15 * ρ := by
  obtain ⟨r, M, hr, hM, bd⟩ := tube_bounds_full
  have M2 := hM 2
  refine ⟨min (1 / 6) (min (r / 7) (1 / (144 * (M 2 + 1)))), by positivity, ?_⟩
  intro c hc hc1 p hp h12 ρ hρ hs y y1 y2
  simp only [le_min_iff] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  rw [le_div_iff₀ (by positivity)] at s3
  obtain ⟨t, -, -⟩ := markStrip_coordinates hc hc1 p hp h12 (y := y) (by linarith)
  let T := fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, 0)
  let q := cylinderPoint (Real.artanh c) (markStrip p y)
  have e0 : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    have h := annulusCylinderPosition_coe c p.1 (Real.Angle.toReal p.2)
    rwa [show ((Real.Angle.toReal p.2 : ℝ) : AddCircle (2 * Real.pi)) = p.2 from Real.Angle.coe_toReal p.2] at h
  have eq : annulusCylinderPosition c q = annulusPosition c (markStrip p y).1 (markStrip p y).2 := position_of_lift c t
  have eT : T = chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (annulusCylinderPosition c q - annulusCylinderPosition c p)) := by
    rw [eq, e0]
    change chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (endpoint (normalPhase c (markStrip p y), 0) - _)) = _
    have nz : annulusPosition c (markStrip p y).1 (markStrip p y).2 ≠ 0 := fun hz => by
      have hs := annulusPosition_norm_sq c hc hc1 (markStrip p y).1 (markStrip p y).2
      have hr := annulusRadius_pos hc hc1 (markStrip p y).1
      rw [hz, norm_zero] at hs
      nlinarith [sq_nonneg (annulusHeight c (markStrip p y).1)]
    rw [endpoint_at_zero nz]
    rfl
  have dist : centreDistance p q = ‖(fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (annulusCylinderPosition c q - annulusCylinderPosition c p)‖ := by
    rw [LinearIsometryEquiv.norm_map, centreDistance, dist_eq_norm, norm_sub_rev]
  have ny : ‖((y, 0) : ℂ × ℝ)‖ = ‖y‖ := by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg y)]
  have m : ((y, 0) : ℂ × ℝ) ∈ tube false r := ⟨⟨mem_univ _, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [ny]; linarith)⟩
  have two := tube_second (bd c hc hc1 p.1 (Real.Angle.toReal p.2) h12) hr M2 m
  rw [ny] at two
  have small : M 2 * ‖y‖ ^ 2 ≤ ρ / 4 := by
    calc M 2 * ‖y‖ ^ 2 ≤ M 2 * (6 * ρ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) y2 2) M2
      _ = ρ * (144 * M 2) * (ρ / 4) := by ring
      _ ≤ 1 * (ρ / 4) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ρ / 4 := one_mul _
  have a1 : ‖T.1 - y‖ ≤ ρ / 4 := (norm_fst_le (T - (y, 0))).trans (two.trans small)
  have a2 : |T.2| ≤ ρ / 4 := by
    have h := (norm_snd_le (T - (y, 0))).trans (two.trans small)
    change |T.2 - 0| ≤ _ at h
    rwa [sub_zero] at h
  have n1 := norm_sub_norm_le y T.1
  have n2 := norm_sub_norm_le T.1 y
  rw [norm_sub_rev] at n1
  obtain ⟨b1, b2⟩ := chartSplit_norm ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (annulusCylinderPosition c q - annulusCylinderPosition c p))
  rw [← eT, ← dist] at b1 b2
  exact ⟨by linarith, by linarith⟩

/-- A point of the tangent plane over which the sheet passes at marked coordinate `y` is the projection of that point of the sheet. -/
theorem strip_sheet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (hp : Real.artanh c + 1 ≤ (p.1 : ℝ)) (h12 : 12 ≤ annulusRadius c p.1) {y : ℂ} (hy : ‖y‖ ≤ 1)
    (f : HalfCylinder (Real.artanh c) → ℝ) :
    endpoint (normalPhase c (Jets.centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y), f (cylinderPoint (Real.artanh c) (markStrip p y))) = outerSheet c f (cylinderPoint (Real.artanh c) (markStrip p y)) := by
  obtain ⟨t, e, -⟩ := markStrip_coordinates hc hc1 p hp h12 hy
  set q := cylinderPoint (Real.artanh c) (markStrip p y)
  have e1 : (p.1 : ℝ) + y.re / annulusRadius c p.1 = q.1 := by
    rw [show y.re / annulusRadius c p.1 = (cylinderPoleCoordinates p q).1 from (congrArg Prod.fst e).symm]
    exact add_sub_cancel _ _
  have e2 : y.im / annulusRadius c p.1 = (cylinderPoleCoordinates p q).2 := (congrArg Prod.snd e).symm
  have e3 : normalPhase c (Jets.centreMark p.1 (Real.Angle.toReal p.2) (annulusRadius c p.1) y) = (annulusCylinderPosition c q, articleAnnulusCylinderNormal c q) := by
    unfold Jets.centreMark
    rw [e1, e2, normalPhase, annulusCylinderPosition_eq_canonical_lift p q, fullNormal_lift p q]
  rw [e3]
  rfl


end Steklov.Realization.Analytic.Collar
