module

public import SteklovLean.Realization.Analytic.ParametricInverse
public import SteklovLean.Realization.Finite.SheetNhds

@[expose] public section

/-! **lem:continuity: the gap functions of the full bridges and the size condition.** The gap function of a full bridge is determined by the doubling field and the centre, and the condition
`16 R ≤ δ L` of `exists_fullMatched_eq` holds for the doubling for small `d`, for all forces of the ball. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The point of the middle surface over `x`, as an increment of the coordinates at the centre. -/
def fullPoint (c δ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ := invFunOn (physicalRadiusNormalizedCoordinates y.1) (ball 0 δ) ((annulusRadius c y.1)⁻¹ • y.2)

/-- The gap function of a full bridge: the doubling field at the point over `x`, times the area density of the middle graph. -/
def fullGap {u : ℝ} {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData u U V) (τ d δ : ℝ) (i : U) (x : ℝ × ℝ) : ℝ :=
  let p := (A.fullPole i).val
  fullBaseDensity (fun x => fullMiddle u δ (p.1, x)) x * finiteDoublingField τ d A (StackOuter.cylinderPoint (Real.artanh u) (p.1 + (fullPoint u δ (p.1, x)).1, Real.Angle.toReal p.2 + (fullPoint u δ (p.1, x)).2))

theorem cylinderPoint_of_coordinates {T : ℝ} (p q : HalfCylinder T) :
    StackOuter.cylinderPoint T (p.1 + (cylinderPoleCoordinates p q).1, Real.Angle.toReal p.2 + (cylinderPoleCoordinates p q).2) = q := by
  have e : (p.1 : ℝ) + (cylinderPoleCoordinates p q).1 = q.1 := by simp [cylinderPoleCoordinates]
  rw [e, StackOuter.cylinderPoint_eq (y := ((q.1 : ℝ), _)) q.1.2]
  refine Prod.ext rfl ?_
  change ((Real.Angle.toReal p.2 + Real.Angle.toReal ((q.2 : Real.Angle) - (p.2 : Real.Angle)) : ℝ) : Real.Angle) = q.2
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal, add_sub_cancel]

theorem norm_le_flat (x : ℝ × ℝ) : ‖x‖ ≤ physicalRadiusFlatDisplacement x := by
  unfold physicalRadiusFlatDisplacement
  refine max_le ?_ ?_ <;> refine Real.abs_le_sqrt ?_ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- **The gap function of a full bridge is `fullGap` on the rings `√τ ≤ |x| ≤ 4 √τ`**, whatever function the pregluing chose. -/
theorem exists_fullMatched_gap : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {u : ℝ} {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData u U V) {τ d α K δ : ℝ} (i : U) {B gap : ℝ × ℝ → ℝ}, 0 < u → u < 1 → 0 < τ → δ ≤ δ₀ →
    16 * articleInitialErrorMatchingRadius τ ≤ δ * annulusRadius u (A.fullPole i).val.1 → fullMatchedData A τ d α K i B gap →
      (∀ x : ℝ × ℝ, ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ → B x = fullMiddle u δ ((A.fullPole i).val.1, x)) ∧
      ∀ x : ℝ × ℝ, Real.sqrt τ ≤ physicalRadiusFlatDisplacement x → physicalRadiusFlatDisplacement x ≤ 4 * Real.sqrt τ → gap x = fullGap A τ d δ i x := by
  obtain ⟨_, δ₁, _, h₁, surj⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ₂, h₂, smooth⟩ := exists_fullMiddle_contDiffAt
  obtain ⟨δ₃, h₃, middle⟩ := exists_fullMatched_eq
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun {u U V} _ _ A {τ d α K δ} i {B gap} hu hu1 hτ hδ hR hB => ?_⟩
  have m1 : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have m2 : δ ≤ δ₂ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : δ ≤ δ₃ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have eB := middle A i hu hu1 hτ m3 hR hB
  refine ⟨eB, fun x hx hx4 => ?_⟩
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let R := articleInitialErrorMatchingRadius τ
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have hL : 0 < L := annulusRadius_pos hu hu1 _
  have hR0 : 0 < R := by rw [eR]; positivity
  have hr0 : 0 < 16 * (R / L) := by positivity
  have hrδ : 16 * (R / L) ≤ δ := by rw [← mul_div_assoc, div_le_iff₀ hL]; exact hR
  have hδ0 : 0 < δ := hr0.trans_le hrδ
  have hx2 : ‖x‖ < 2 * R := (norm_le_flat x).trans_lt (by rw [eR]; linarith)
  have hy : ‖L⁻¹ • x‖ < 16 * (R / L) / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL]
    have : L * (16 * (R / L) / 4) = 4 * R := by field_simp; norm_num
    rw [this]
    linarith
  have s1 := (surj p.1 _ hr0 (hrδ.trans m1)).1 (L⁻¹ • x) (mem_ball_zero_iff.mpr hy)
  have s2 := (surj p.1 δ hδ0 m1).1 (L⁻¹ • x) (mem_ball_zero_iff.mpr (hy.trans_le (by linarith)))
  have e : invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16 * (R / L))) (L⁻¹ • x) = fullPoint u δ (p.1, x) :=
    (smooth hu hu1 hδ0 m2).1 p.1 (ball_subset_ball hrδ s1.1) s2.1 (s1.2.1.trans s2.2.1.symm)
  have near : B =ᶠ[𝓝 x] fun x => fullMiddle u δ (p.1, x) := ((continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hx2)).mono fun y hy => eB y (le_of_lt hy)
  have dens : fullBaseDensity B x = fullBaseDensity (fun x => fullMiddle u δ (p.1, x)) x := by unfold fullBaseDensity; rw [near.fderiv_eq]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, g⟩ := hB
  have pick : ∃ r ∈ Icc (Real.sqrt τ) (2 * Real.sqrt τ), x ∈ tangentRing r := by
    rcases le_total (physicalRadiusFlatDisplacement x) (2 * Real.sqrt τ) with h | h
    · exact ⟨Real.sqrt τ, ⟨le_rfl, by linarith⟩, hx, h⟩
    · exact ⟨2 * Real.sqrt τ, ⟨by linarith, le_rfl⟩, h, by linarith⟩
  obtain ⟨r, hr, hxr⟩ := pick
  obtain ⟨q, -, e1, -, e2⟩ := g r hr x hxr
  have e3 : cylinderPoleCoordinates p q = fullPoint u δ (p.1, x) := e1.trans e
  have e4 := cylinderPoint_of_coordinates p q
  rw [e3] at e4
  rw [e2, dens]
  change _ = fullBaseDensity (fun x => fullMiddle u δ (p.1, x)) x * finiteDoublingField τ d A (StackOuter.cylinderPoint (Real.artanh u) (p.1 + (fullPoint u δ (p.1, x)).1, Real.Angle.toReal p.2 + (fullPoint u δ (p.1, x)).2))
  rw [e4]

/-- **The size condition holds for the doubling for small `d`**, for every centre and every force. -/
theorem doubling_size_condition (γ b : ℕ) [NeZero γ] [NeZero b] {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : ℝ,
    16 * articleInitialErrorMatchingRadius (referenceWaist γ b d) ≤ δ * annulusRadius (realizationCriticalParameter d) t := by
  obtain ⟨L, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [hdata, he.eventually_lt_const gp, waist_eventually_small gp (show 0 < δ / 160 by positivity), half, self_mem_nhdsWithin] with d hest hη hs h1 h0 t
  have dev : ‖input γ b (branchRadius γ b) d 0 - regularPolygonDoublingCoordinates γ b‖ ≤ e d := (hest 0 (by rw [norm_zero]; positivity)).2.1
  have D := (doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d 0) (regularPolygonDoublingCoordinates γ b)).1.trans (dev.trans hη.le)
  have h : Real.sqrt (referenceWaist γ b d) ≤ δ / 160 := hs _ (by
    have e2 : doublingVarsigma (regularPolygonDoublingCoordinates γ b) = -doublingSourceGamma γ b := rfl
    rw [e2] at D
    linarith [(abs_le.mp D).2])
  have n : 1 / 4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower h0 h1
  have l : 1 / 4 ≤ annulusRadius (realizationCriticalParameter d) t := n.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh t))
  change 16 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left l hδ.le]


end Steklov.Realization.Analytic
