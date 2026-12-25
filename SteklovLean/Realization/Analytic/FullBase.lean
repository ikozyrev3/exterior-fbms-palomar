module

public import SteklovLean.Realization.Analytic.OuterGraph
public import SteklovLean.Realization.Finite.ArticleMatchedFullGraphs
public import SteklovLean.Realization.Finite.InitialFullEndpoint

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! **prop:operator, the base and the outer sheets of the doubling in the tube of a full centre.** `full_base`: at height zero the tube of a full centre traces the tangent projection and the
height of the catenoid, so its image is the graph of the middle function `B` of the pregluing. `full_sheet`: a point of an outer sheet over the matching annulus is the point of the tube
with the marked coordinate of its base point and with the height of the sheet; `full_coordinate` bounds this coordinate by `36 √τ`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeCurvature
namespace Steklov.Realization.Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))

/-- The displacement on the strip with marked conformal coordinate `y` at the centre `p`. -/
def markShift (y : ℂ) : Plane := (y.re / annulusRadius c p.1, y.im / annulusRadius c p.1)

/-- The tube at height zero is the catenoid over the tangent plane. -/
theorem full_base {y : ℂ} (h4 : 4 ≤ annulusRadius c (p.1 + y.re / annulusRadius c p.1)) :
    fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, 0) =
      ((⟨(tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment (markShift p y))).1, (tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment (markShift p y))).2⟩ : ℂ),
        BridgeScale.height c p (extChartAt (𝓡∂ 2) p p + increment (markShift p y))) := by
  have hN : ‖annulusNormal (p.1 + y.re / annulusRadius c p.1) (Real.Angle.toReal p.2 + y.im / annulusRadius c p.1)‖ = 1 := by
    have h := annulusNormal_unit (p.1 + y.re / annulusRadius c p.1) (Real.Angle.toReal p.2 + y.im / annulusRadius c p.1)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal (p.1 + y.re / annulusRadius c p.1) (Real.Angle.toReal p.2 + y.im / annulusRadius c p.1))]
  have e : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    have h := annulusCylinderPosition_coe c p.1 (Real.Angle.toReal p.2)
    rwa [show ((Real.Angle.toReal p.2 : ℝ) : AddCircle (2 * Real.pi)) = p.2 from Real.Angle.coe_toReal p.2] at h
  have h := frame_point hc hc1 p (markShift p y)
  rw [e] at h
  change chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (endpoint ((annulusPosition c (p.1 + y.re / annulusRadius c p.1) (Real.Angle.toReal p.2 + y.im / annulusRadius c p.1),
    annulusNormal (p.1 + y.re / annulusRadius c p.1) (Real.Angle.toReal p.2 + y.im / annulusRadius c p.1)), (0 : ℝ)) - annulusPosition c p.1 (Real.Angle.toReal p.2))) = _
  rw [Jets.endpoint_flat (h4.trans (Jets.radius_le_norm c _ _)) hN (by norm_num), zero_smul, add_zero]
  exact congrArg chartSplit h

/-- Every function that describes the catenoid over the tangent plane describes the tube at height zero. -/
theorem full_base_graph {ε₀ r₀ : ℝ} {B : Plane → ℝ} (native : ∀ w ∈ ball (0 : Plane) ε₀, tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment w) ∈ ball (0 : Plane) r₀ →
      B (tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment w)) = BridgeScale.height c p (extChartAt (𝓡∂ 2) p p + increment w))
    (h12 : 12 ≤ annulusRadius c p.1) {y : ℂ} (hy : ‖y‖ < 1 / 2) (hε : ‖y‖ < ε₀) (hr : ‖(fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, 0)).1‖ < r₀) :
    (fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, 0)).2 =
      pull B (fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (y, 0)).1 := by
  have e := full_base hc hc1 p (y := y) (far_radius _ h12 ((Complex.abs_re_le_norm y).trans hy.le))
  have l1 : 1 ≤ annulusRadius c p.1 := by linarith
  have ns : ‖markShift p y‖ ≤ ‖y‖ := by
    refine max_le ?_ ?_
    · change |y.re / _| ≤ _
      rw [abs_div, abs_of_pos (by linarith : 0 < annulusRadius c p.1)]
      exact (div_le_self (abs_nonneg _) l1).trans (Complex.abs_re_le_norm y)
    · change |y.im / _| ≤ _
      rw [abs_div, abs_of_pos (by linarith : 0 < annulusRadius c p.1)]
      exact (div_le_self (abs_nonneg _) l1).trans (Complex.abs_im_le_norm y)
  rw [e] at hr ⊢
  refine (native _ (mem_ball_zero_iff.mpr (ns.trans_lt hε)) (mem_ball_zero_iff.mpr ?_)).symm
  have le (v : Plane) : ‖v‖ ≤ ‖(⟨v.1, v.2⟩ : ℂ)‖ := max_le (Complex.abs_re_le_norm ⟨v.1, v.2⟩) (Complex.abs_im_le_norm ⟨v.1, v.2⟩)
  exact (le _).trans_lt hr

/-- The marked conformal coordinate of a point of the catenoid. -/
def fullMark (q : HalfCylinder (Real.artanh c)) : ℂ := ⟨annulusRadius c p.1 * (cylinderPoleCoordinates p q).1, annulusRadius c p.1 * (cylinderPoleCoordinates p q).2⟩

/-- The point of an outer sheet over `x`, read in the tube of the centre. -/
theorem full_sheet {f : HalfCylinder (Real.artanh c) → ℝ} {v : Plane → ℝ} {q : HalfCylinder (Real.artanh c)} {x : ℂ}
    (he : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v (x.re, x.im)) = outerSheet c f q) :
    fullTube hc hc1 p.1 (Real.Angle.toReal p.2) (fullMark p q, f q) = (x, pull v x) := by
  have l0 := (annulusRadius_pos hc hc1 p.1).ne'
  have e : annulusCylinderPosition c p = annulusPosition c p.1 (Real.Angle.toReal p.2) := by
    have h := annulusCylinderPosition_coe c p.1 (Real.Angle.toReal p.2)
    rwa [show ((Real.Angle.toReal p.2 : ℝ) : AddCircle (2 * Real.pi)) = p.2 from Real.Angle.coe_toReal p.2] at h
  have e1 : (p.1 : ℝ) + (fullMark p q).re / annulusRadius c p.1 = q.1 := by
    change (p.1 : ℝ) + annulusRadius c p.1 * (cylinderPoleCoordinates p q).1 / _ = _
    rw [mul_div_cancel_left₀ _ l0]; exact add_sub_cancel _ _
  have e2 : (fullMark p q).im / annulusRadius c p.1 = (cylinderPoleCoordinates p q).2 := mul_div_cancel_left₀ _ l0
  have e3 : normalPhase c (p.1 + (fullMark p q).re / annulusRadius c p.1, Real.Angle.toReal p.2 + (fullMark p q).im / annulusRadius c p.1) =
      (annulusCylinderPosition c q, articleAnnulusCylinderNormal c q) := by
    rw [e1, e2, normalPhase, annulusCylinderPosition_eq_canonical_lift p q, fullNormal_lift p q]
  rw [fullTube, e3]
  have e4 : outerSheet c f q = endpoint ((annulusCylinderPosition c q, articleAnnulusCylinderNormal c q), f q) := rfl
  rw [← e4, ← he, fullPlace_apply, e, add_sub_cancel_left]
  change chartSplit ((fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) _)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [chartSplit, articlePregluingVerticalGraphPoint, pull]

omit hc hc1 in
/-- The marked coordinates of the points of the shell are bounded by the scale of the shell, although the radius of the catenoid at the centre is not bounded. -/
theorem full_coordinate : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (_ : 0 < c) (_ : c < 1) (p q : HalfCylinder (Real.artanh c)) (ρ : ℝ), 1 / 4 ≤ neckScale c → 0 < ρ → ρ ≤ δ → q ∈ fullShell p ρ → ‖fullMark p q‖ ≤ 36 * ρ := by
  obtain ⟨δ₁, h₁, near⟩ := normalizedCoordinates_near
  refine ⟨δ₁ / 360, by positivity, fun {c} hc hc1 p q ρ hn hρ hd hq => ?_⟩
  let z := cylinderPoleCoordinates p q
  let L := annulusRadius c p.1
  let N := physicalRadiusNormalizedCoordinates p.1
  have hL : 0 < L := annulusRadius_pos hc hc1 _
  have hz : ‖z‖ ≤ δ₁ := (physicalRadiusFlatDisplacement_norm_bounds z).1.trans ((fullShell_coordinates hn hρ p q hq).2.2.trans (by linarith))
  have N0 : N 0 = 0 := by simp [N, physicalRadiusNormalizedCoordinates]
  have h2 := near p.1 z 0 hz (by rw [norm_zero]; exact h₁.le)
  rw [show physicalRadiusNormalizedCoordinates p.1 0 = 0 from N0, sub_zero, sub_zero] at h2
  have h3 : ‖z‖ ≤ 8 / 7 * ‖N z‖ := by
    have := norm_sub_norm_le z (z - N z)
    rw [sub_sub_cancel, ← norm_neg (z - N z), neg_sub] at this
    linarith
  have fp := frame_point hc hc1 p z
  have e : annulusPosition c (p.1 + z.1) (Real.Angle.toReal p.2 + z.2) = annulusCylinderPosition c q := by
    rw [annulusCylinderPosition_eq_canonical_lift p q]
    congr 1
    exact add_sub_cancel _ _
  rw [e, projection_formula c hc hc1 p, normalized_eq_physical] at fp
  have h4 : ‖L • N z‖ ≤ 15 * ρ := by
    have n1 : ‖(fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (annulusCylinderPosition c q - annulusCylinderPosition c p)‖ ≤ 15 * ρ := by
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]; exact hq.2
    rw [fp] at n1
    exact max_le ((PiLp.norm_apply_le _ (0 : Fin 3)).trans n1) ((PiLp.norm_apply_le _ (1 : Fin 3)).trans n1)
  rw [norm_smul, Real.norm_of_nonneg hL.le] at h4
  have h5 : L * ‖z‖ ≤ 18 * ρ := by
    have := mul_le_mul_of_nonneg_left h3 hL.le
    nlinarith
  have a1 : |L * z.1| ≤ L * ‖z‖ := by rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left (norm_fst_le z) hL.le
  have a2 : |L * z.2| ≤ L * ‖z‖ := by rw [abs_mul, abs_of_pos hL]; exact mul_le_mul_of_nonneg_left (norm_snd_le z) hL.le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |L * z.1| + |L * z.2| ≤ _
  linarith

/-- The tube differs from the identity to second order. -/
theorem tube_second {half : Bool} {T : ℂ × ℝ → ℂ × ℝ} {r : ℝ} {M : ℕ → ℝ} (h : TubeBounds half T r M) (hr : 0 < r) (hM : 0 ≤ M 2) {y : ℂ × ℝ} (hy : y ∈ tube half r) : ‖T y - y‖ ≤ M 2 * ‖y‖ ^ 2 := by
  have u := tube_unique half r
  have z0 : (0 : ℂ × ℝ) ∈ tube half r := ⟨⟨by cases half <;> simp [side], mem_univ _⟩, mem_ball_self hr⟩
  have s1 : ContDiffOn ℝ 1 (fderivWithin ℝ T (tube half r)) (tube half r) := (contDiffOn_infty.mp h.smooth 2).fderivWithin u (by norm_num)
  have d1 (x) (hx : x ∈ tube half r) : ‖fderivWithin ℝ T (tube half r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ M 2 * ‖x‖ := by
    have := (tube_convex half r).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ T (tube half r)) (C := M 2) (s1.differentiableOn (by norm_num)) (fun w hw => by
      rw [← norm_iteratedFDerivWithin_one _ (u w hw), norm_iteratedFDerivWithin_fderivWithin u hw]
      exact h.bound 2 2 le_rfl w hw) z0 hx
    rwa [h.deriv, sub_zero] at this
  let ball' := tube half r ∩ closedBall 0 ‖y‖
  have cv : Convex ℝ ball' := (tube_convex half r).inter (convex_closedBall _ _)
  have := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => T x - x) (f' := fun x => fderivWithin ℝ T (tube half r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)) (C := M 2 * ‖y‖)
    (fun x hx => (((h.smooth.differentiableOn (by simp)) x hx.1).hasFDerivWithinAt.mono inter_subset_left).sub (hasFDerivWithinAt_id x _))
    (fun x hx => (d1 x hx.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.2) hM))
    (⟨z0, mem_closedBall_self (norm_nonneg _)⟩ : (0 : ℂ × ℝ) ∈ ball') ⟨hy, mem_closedBall_zero_iff.mpr le_rfl⟩
  rw [h.zero, sub_zero, sub_zero, sub_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

omit hc hc1 in
/-- **The outer sheets of the doubling at a full centre.** Over every point `x` of the matching annulus the graph of the outer sheet is the point of the tube whose marked coordinate `y`
is within `η √τ` of `x` and whose height is the value of the sheet at the point of the catenoid with this coordinate. -/
theorem full_sheet_near {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1), 1 / 4 ≤ neckScale c → ∀ {U V : Type} [Fintype U] [Fintype V] {τ d : ℝ} {A : FiniteDoublingData c U V},
    0 < τ → Real.sqrt τ ≤ δ → fullShellControl A τ d 1 → ∀ (h : fullGraphs A τ d) (i : Fin 2) (j : U), 12 ≤ annulusRadius c (A.fullPole j).val.1 →
      ∀ x : ℂ, (x.re, x.im) ∈ fullAnnulus (Real.sqrt τ) → ∃ q ∈ fullShell (A.fullPole j).val (Real.sqrt τ),
        ‖fullMark (A.fullPole j).val q - x‖ ≤ η * Real.sqrt τ ∧ |doublingSheets τ d A i q| ≤ Real.sqrt τ ∧
        fullTube hc hc1 (A.fullPole j).val.1 (Real.Angle.toReal (A.fullPole j).val.2) (fullMark (A.fullPole j).val q, doublingSheets τ d A i q) = (x, pull (h.graph hc hc1 i j) x) := by
  obtain ⟨δ₁, h₁, mark⟩ := full_coordinate
  obtain ⟨r, M, hr, hM, bd⟩ := tube_bounds_full
  have M2 := hM 2
  refine ⟨min δ₁ (min (r / 37) (η / (M 2 * 36 ^ 2 + 1))), by positivity, ?_⟩
  intro c hc hc1 hn U V _ _ τ d A ht hτ ctrl h i j h12 x hx
  simp only [le_min_iff] at hτ
  obtain ⟨t₁, t₂, t₃⟩ := hτ
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨-, -, hm, he, -⟩ := (h hc hc1 i j).choose_spec.choose_spec
  let q := (h hc hc1 i j).choose (x.re, x.im)
  have hq : q ∈ fullShell (A.fullPole j).val (Real.sqrt τ) := hm hx
  have hs := full_sheet hc hc1 (A.fullPole j).val (v := h.graph hc hc1 i j) (he _ hx)
  have hf : |doublingSheets τ d A i q| ≤ Real.sqrt τ := by simpa only [one_mul] using (ctrl i j).2.2.2.2 q hq
  have hy := mark hc hc1 _ q _ hn hρ t₁ hq
  have ny : ‖(fullMark (A.fullPole j).val q, doublingSheets τ d A i q)‖ ≤ 36 * Real.sqrt τ := max_le hy (hf.trans (by linarith))
  have m : (fullMark (A.fullPole j).val q, doublingSheets τ d A i q) ∈ tube false r := ⟨⟨mem_univ _, mem_univ _⟩, mem_ball_zero_iff.mpr (ny.trans_lt (by linarith))⟩
  have two := tube_second (bd c hc hc1 (A.fullPole j).val.1 (Real.Angle.toReal (A.fullPole j).val.2) h12) hr M2 m
  rw [hs] at two
  refine ⟨q, hq, ?_, hf, hs⟩
  rw [norm_sub_rev]
  refine ((norm_fst_le _).trans two).trans ?_
  have t4 : (M 2 * 36 ^ 2 + 1) * Real.sqrt τ ≤ η := by rwa [le_div_iff₀ (by positivity), mul_comm] at t₃
  calc M 2 * _ ^ 2 ≤ M 2 * (36 * Real.sqrt τ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ny 2) M2
    _ = M 2 * 36 ^ 2 * Real.sqrt τ * Real.sqrt τ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hρ.le


end Steklov.Realization.Analytic.Collar
