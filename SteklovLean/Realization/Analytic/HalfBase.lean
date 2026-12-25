module

public import SteklovLean.Realization.Analytic.FullBase
public import SteklovLean.Realization.Finite.AnnulusGraphRadial
public import SteklovLean.Realization.Finite.StackGraphChart

@[expose] public section

/-! **prop:operator, the base and the outer sheets of the doubling in the tube of a half centre.** `half_base_graph`: at height zero the tube of a half centre traces the graph of the middle
function of the pregluing. `half_sheet`: the auxiliary normal of the tube has the length `|X|` of the position, so the point of an outer sheet of height `f` is the point of the tube at the
height `f / |X|`. `half_sheet_near`: over every point of the matching half annulus the marked coordinate of the sheet is within `η √τ`. `tube_side`: the tube preserves the half space. -/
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
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

/-- The tube of a half centre preserves the half space near the centre. -/
theorem tube_side {T : ℂ × ℝ → ℂ × ℝ} {r : ℝ} {M : ℕ → ℝ} (h : TubeBounds true T r M) {q : ℝ} (hqr : q ≤ r) (hq : M 2 * q ≤ 1) (hM : 0 ≤ M 2) :
    MapsTo (fun y => (T y).1) (tube true q) (side true) := by
  intro y hy
  have q0 : 0 < q := (norm_nonneg y).trans_lt (mem_ball_zero_iff.mp hy.2)
  have u := tube_unique true r
  have z0 : (0 : ℂ × ℝ) ∈ tube true r := ⟨⟨by simp [side], mem_univ _⟩, mem_ball_self (q0.trans_le hqr)⟩
  have s1 : ContDiffOn ℝ 1 (fderivWithin ℝ T (tube true r)) (tube true r) := (contDiffOn_infty.mp h.smooth 2).fderivWithin u (by norm_num)
  have d1 (x) (hx : x ∈ tube true r) : ‖fderivWithin ℝ T (tube true r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ M 2 * ‖x‖ := by
    have := (tube_convex true r).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ T (tube true r)) (C := M 2) (s1.differentiableOn (by norm_num)) (fun w hw => by
      rw [← norm_iteratedFDerivWithin_one _ (u w hw), norm_iteratedFDerivWithin_fderivWithin u hw]
      exact h.bound 2 2 le_rfl w hw) z0 hx
    rwa [h.deriv, sub_zero] at this
  have yre : 0 ≤ y.1.re := hy.1.1
  let e : ℂ × ℝ := (⟨0, y.1.im⟩, y.2)
  have ne : ‖e‖ ≤ ‖y‖ := by
    refine max_le ?_ (norm_snd_le y)
    have : ‖(⟨0, y.1.im⟩ : ℂ)‖ = |y.1.im| := by
      have e1 : (⟨0, y.1.im⟩ : ℂ) = (y.1.im : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
      rw [e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact (Complex.abs_im_le_norm _).trans (norm_fst_le y)
  have me : e ∈ tube true q := ⟨⟨le_refl (0 : ℝ), mem_univ _⟩, mem_ball_zero_iff.mpr (ne.trans_lt (mem_ball_zero_iff.mp hy.2))⟩
  have dist : ‖y - e‖ = y.1.re := by
    have e1 : y - e = ((y.1.re : ℂ), (0 : ℝ)) := Prod.ext (Complex.ext (by simp [e]) (by simp [e])) (by simp [e])
    rw [e1, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg yre, max_eq_left yre]
  have k := (tube_convex true q).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => T x - x) (f' := fun x => fderivWithin ℝ T (tube true r) x - ContinuousLinearMap.id ℝ (ℂ × ℝ)) (C := M 2 * q)
    (fun x hx => (((h.smooth.differentiableOn (by simp)) x (tube_mono true hqr hx)).hasFDerivWithinAt.mono (tube_mono true hqr)).sub (hasFDerivWithinAt_id x _))
    (fun x hx => (d1 x (tube_mono true hqr hx)).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx.2).le hM)) me hy
  rw [dist] at k
  have k2 : ‖(T y - y - (T e - e)).1.re‖ ≤ y.1.re := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans (k.trans (mul_le_of_le_one_left yre hq)))
  have e0 : (T e).1.re = 0 := h.edge rfl e (tube_mono true hqr me) rfl
  have e3 : (T y - y - (T e - e)).1.re = (T y).1.re - y.1.re := by
    simp only [Prod.fst_sub, Complex.sub_re, e0]; simp [e]
  rw [e3, Real.norm_eq_abs] at k2
  change 0 ≤ (T y).1.re
  linarith [(abs_le.mp k2).1]

/-- The endpoint does not depend on the length of the normal, if the height is scaled. -/
theorem endpoint_length (X N : ExteriorAmbient) {m : ℝ} (hm : 0 < m) (h : ℝ) : endpoint ((X, m • N), h / m) = endpoint ((X, N), h) := by
  have := endpoint_scale X N h (Real.log m)
  rwa [Real.exp_neg, Real.exp_log hm, inv_mul_eq_div] at this

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)

/-- The length of the position at the point with marked conformal coordinate `x`. -/
def halfLength (c θ : ℝ) (x : ℂ) : ℝ := ‖(normalPhase c (markPoint c θ x)).1‖

include hc hc1 in
theorem halfLength_one (θ : ℝ) {x : ℂ} (hx : 0 ≤ x.re) : 1 ≤ halfLength c θ x :=
  annulusPosition_norm_ge_one_of_boundary hc hc1 (show Real.artanh c ≤ Real.artanh c + x.re / c from le_add_of_nonneg_right (by positivity))

include hc hc1 in
/-- The tube at height zero is the catenoid in the marked chart. -/
theorem half_base (θ : ℝ) {y : ℂ} (hy : 0 ≤ y.re) :
    halfTube c θ (y, 0) = ((⟨(nativeBoundaryHorizontal c θ (y.re / c, y.im / c)).1, (nativeBoundaryHorizontal c θ (y.re / c, y.im / c)).2⟩ : ℂ), nativeBoundaryChartHeight c θ (y.re / c, y.im / c)) := by
  let x := markPoint c θ y
  have l1 := halfLength_one hc hc1 θ hy
  have hN : ‖annulusNormal x.1 x.2‖ = 1 := by
    have h := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  have e1 : endpoint (halfPhase c θ y, (0 : ℝ)) = annulusPosition c x.1 x.2 := by
    have h1 := endpoint_length (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (zero_lt_one.trans_le l1) 0
    rw [zero_div] at h1
    exact h1.trans (tube_endpoint_germ l1 hN).2.1.self_of_nhds
  change chartSplit (sphereChartInverse (articleAnnulusInverseFrameLinear c θ 0 (endpoint (halfPhase c θ y, (0 : ℝ))))) = _
  rw [e1]
  rfl

/-- Every function that describes the catenoid in the marked chart describes the tube at height zero. -/
theorem half_base_graph {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → ∀ (φ : Real.Angle) (B : Plane → ℝ),
    let c := realizationCriticalParameter d
    (∀ x ∈ ball (0 : Plane) r₀, ∃ w : Plane, ‖w‖ ≤ 4 * ‖x‖ ∧ nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
    ∀ y : ℂ, 0 ≤ y.re → ‖y‖ < δ → ‖(halfTube c φ.toReal (y, 0)).1‖ < δ → (halfTube c φ.toReal (y, 0)).2 = pull B (halfTube c φ.toReal (y, 0)).1 := by
  obtain ⟨r, _, hr, _, chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  refine ⟨min r₀ (r / 4), by positivity, fun d hd hd1 φ B native y y0 y1 y2 => ?_⟩
  let c := realizationCriticalParameter d
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1
  obtain ⟨y1, y1'⟩ := lt_min_iff.mp y1
  obtain ⟨y2, y2'⟩ := lt_min_iff.mp y2
  rw [half_base c0 c1 φ.toReal y0] at y2 y2' ⊢
  let w : Plane := (y.re / c, y.im / c)
  let x := nativeBoundaryHorizontal c φ.toReal w
  have le (v : Plane) : ‖v‖ ≤ ‖(⟨v.1, v.2⟩ : ℂ)‖ := max_le (Complex.abs_re_le_norm ⟨v.1, v.2⟩) (Complex.abs_im_le_norm ⟨v.1, v.2⟩)
  have nx := le x
  obtain ⟨w', a1, a2, a3⟩ := native x (mem_ball_zero_iff.mpr (nx.trans_lt y2))
  have nw : ‖w‖ < r := by
    have k (t : ℝ) (ht : |t| ≤ ‖y‖) : |t / c| ≤ 2 * ‖y‖ := by
      rw [abs_div, abs_of_pos c0, div_le_iff₀ c0]; nlinarith [norm_nonneg y]
    exact (max_le (k _ (Complex.abs_re_le_norm y)) (k _ (Complex.abs_im_le_norm y))).trans_lt (by linarith)
  have nw' : ‖w'‖ < r := a1.trans_lt (by have := nx.trans_lt y2'; linarith)
  have ew : w' = w := (chart d hd hd1 φ).1 (mem_ball_zero_iff.mpr nw') (mem_ball_zero_iff.mpr nw) a2
  rw [ew] at a3
  exact a3

/-- The marked conformal coordinate of a point of the catenoid at a half centre. -/
def halfMark (c : ℝ) (φ : Real.Angle) (q : HalfCylinder (Real.artanh c)) : ℂ := ⟨c * (collarLift φ q).1, c * (collarLift φ q).2⟩

include hc in
theorem halfMark_point (φ : Real.Angle) (q : HalfCylinder (Real.artanh c)) :
    markPoint c φ.toReal (halfMark c φ q) = ((q.1 : ℝ), φ.toReal + (collarLift φ q).2) ∧ cylinderPoint (Real.artanh c) (markPoint c φ.toReal (halfMark c φ q)) = q ∧ 0 ≤ (halfMark c φ q).re := by
  have e : markPoint c φ.toReal (halfMark c φ q) = ((q.1 : ℝ), φ.toReal + (collarLift φ q).2) := by
    refine Prod.ext ?_ ?_
    · change Real.artanh c + c * (collarLift φ q).1 / c = _
      rw [mul_div_cancel_left₀ _ hc.ne']; exact add_sub_cancel _ _
    · change φ.toReal + c * (collarLift φ q).2 / c = _
      rw [mul_div_cancel_left₀ _ hc.ne']
  refine ⟨e, ?_, mul_nonneg hc.le (sub_nonneg.mpr q.1.2)⟩
  have h : ((φ.toReal + (collarLift φ q).2 : ℝ) : AddCircle (2 * Real.pi)) = q.2 := by
    rw [AddCircle.coe_add, show (φ.toReal : AddCircle (2 * Real.pi)) = φ from Real.Angle.coe_toReal _,
      show ((collarLift φ q).2 : AddCircle (2 * Real.pi)) = q.2 - (show AddCircle (2 * Real.pi) from φ) from Real.Angle.coe_toReal _, add_sub_cancel]
  rw [e, cylinderPoint_eq (y := ((q.1 : ℝ), _)) q.1.2]
  exact Prod.ext rfl h

include hc hc1 in
/-- The point of an outer sheet, read in the tube of a half centre. -/
theorem half_sheet (φ : Real.Angle) (f : HalfCylinder (Real.artanh c) → ℝ) (q : HalfCylinder (Real.artanh c)) :
    halfTube c φ.toReal (halfMark c φ q, f q / halfLength c φ.toReal (halfMark c φ q)) =
      ((⟨(collarCoord c φ (outerSheet c f q)).1, (collarCoord c φ (outerSheet c f q)).2⟩ : ℂ), rimHeight c φ (outerSheet c f q)) := by
  obtain ⟨e, -, e0⟩ := halfMark_point hc φ q
  have e3 : normalPhase c (markPoint c φ.toReal (halfMark c φ q)) = (annulusCylinderPosition c q, articleAnnulusCylinderNormal c q) := by
    let p := boundaryCylinderPoint c φ
    rw [e]
    exact (Prod.ext (annulusCylinderPosition_eq_canonical_lift p q) (fullNormal_lift p q)).symm
  have e4 : endpoint (halfPhase c φ.toReal (halfMark c φ q), f q / halfLength c φ.toReal (halfMark c φ q)) = outerSheet c f q := by
    refine (endpoint_length _ _ (zero_lt_one.trans_le (halfLength_one hc hc1 φ.toReal e0)) (f q)).trans ?_
    change endpoint (normalPhase c (markPoint c φ.toReal (halfMark c φ q)), f q) = _
    rw [e3]; rfl
  change chartSplit (sphereChartInverse (articleAnnulusInverseFrameLinear c φ.toReal 0 (endpoint (halfPhase c φ.toReal (halfMark c φ q), f q / halfLength c φ.toReal (halfMark c φ q))))) = _
  rw [e4]
  rfl

/-- **The outer sheets of the doubling at a half centre.** Over every point `x` of the matching half annulus the graph of the outer sheet is the point of the tube whose marked coordinate is
within `η √τ` of `x` and whose height is the value of the sheet divided by the length of the position. -/
theorem half_sheet_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 1 / 4 ≤ neckScale c → ∀ {U V : Type} [Fintype U] [Fintype V] {τ d r : ℝ}
    {A : FiniteDoublingData c U V}, 0 < τ → Real.sqrt τ ≤ δ → ∀ (h : collarAtlas A τ d r) (i : Fin 2) (j : V), (c, Real.Angle.toReal (A.boundaryAngle j)) ∈ K →
      (∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      ∀ x : ℂ, (x.re, x.im) ∈ halfAnnulus (Real.sqrt τ) → ∃ q : HalfCylinder (Real.artanh c),
        ‖halfMark c (A.boundaryAngle j) q - x‖ ≤ η * Real.sqrt τ ∧
        halfTube c (Real.Angle.toReal (A.boundaryAngle j)) (halfMark c (A.boundaryAngle j) q, doublingSheets τ d A i q / halfLength c (Real.Angle.toReal (A.boundaryAngle j)) (halfMark c (A.boundaryAngle j) q)) =
          (x, h.height i j (x.re, x.im)) := by
  obtain ⟨r', M, hr, hM, bd⟩ := tube_bounds_half hK hK1
  have M2 := hM 2
  refine ⟨min (r' / 721) (η / (M 2 * 720 ^ 2 + 1)), by positivity, ?_⟩
  intro c hn U V _ _ τ d r A ht hτ h i j hp ctrl x hx
  obtain ⟨t₂, t₃⟩ := le_min_iff.mp hτ
  obtain ⟨hc, hc1⟩ : 0 < c ∧ c < 1 := hK1 _ hp
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let φ : Real.Angle := A.boundaryAngle j
  let q := h.source i j (x.re, x.im)
  obtain ⟨a1, a2, a3⟩ := h.source_spec i j hx
  change centreDistance (boundaryCylinderPoint c φ) q ≤ _ at a2
  have hs := half_sheet hc hc1 φ (doublingSheets τ d A i) q
  have a3' : collarCoord c φ (outerSheet c (doublingSheets τ d A i) q) = (x.re, x.im) := a3
  rw [a3'] at hs
  have hs' : halfTube c φ.toReal (halfMark c φ q, doublingSheets τ d A i q / halfLength c φ.toReal (halfMark c φ q)) = (x, h.height i j (x.re, x.im)) := hs
  have hq0 := (halfMark_point hc φ q).2.2
  have l1 := halfLength_one hc hc1 φ.toReal hq0
  have hf : |doublingSheets τ d A i q / halfLength c φ.toReal (halfMark c φ q)| ≤ Real.sqrt τ := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le l1)]
    exact (div_le_self (abs_nonneg _) l1).trans (ctrl q a1.1)
  have lift := (collarLift_le_distance hn φ q).trans (mul_le_mul_of_nonneg_left a2 (by norm_num))
  have hy : ‖halfMark c φ q‖ ≤ 720 * Real.sqrt τ := by
    have k (t : ℝ) (h : |t| ≤ ‖collarLift φ q‖) : |c * t| ≤ 360 * Real.sqrt τ := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1.le).trans (h.trans (lift.trans (le_of_eq (by ring))))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := k _ (norm_fst_le (collarLift φ q))
    have h2 := k _ (norm_snd_le (collarLift φ q))
    change |c * (collarLift φ q).1| + |c * (collarLift φ q).2| ≤ _
    linarith
  have ny : ‖(halfMark c φ q, doublingSheets τ d A i q / halfLength c φ.toReal (halfMark c φ q))‖ ≤ 720 * Real.sqrt τ := max_le hy (hf.trans (by linarith))
  have m : (halfMark c φ q, doublingSheets τ d A i q / halfLength c φ.toReal (halfMark c φ q)) ∈ tube true r' := ⟨⟨hq0, mem_univ _⟩, mem_ball_zero_iff.mpr (ny.trans_lt (by linarith))⟩
  have two := tube_second (bd _ hp) hr M2 m
  change ‖halfTube c φ.toReal _ - _‖ ≤ _ at two
  rw [hs'] at two
  refine ⟨q, ?_, hs'⟩
  rw [norm_sub_rev]
  refine ((norm_fst_le _).trans two).trans ?_
  have t4 : (M 2 * 720 ^ 2 + 1) * Real.sqrt τ ≤ η := by rwa [le_div_iff₀ (by positivity), mul_comm] at t₃
  calc M 2 * _ ^ 2 ≤ M 2 * (720 * Real.sqrt τ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ny 2) M2
    _ = M 2 * 720 ^ 2 * Real.sqrt τ * Real.sqrt τ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hρ.le


end Steklov.Realization.Analytic.Collar
