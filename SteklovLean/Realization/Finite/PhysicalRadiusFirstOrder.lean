module

public import SteklovLean.Realization.Finite.PhysicalRadiusProjection

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The derivative of the ACTUAL normalized projected coordinates is the
identity, as dictated by the original conformal immersion at its pole. -/
theorem physicalRadiusNormalizedCoordinates_hasFDerivAt_zero (t : ℝ) :
    HasFDerivAt (physicalRadiusNormalizedCoordinates t)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, 0) := by
  have hT := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have hA := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))
  have hC := hT.cosh.add (hT.sinh.const_mul (Real.tanh t))
  have h1 := (((hC.mul hA.cos).sub_const 1).const_mul (Real.tanh t)).add
    (hT.const_mul ((Real.cosh t ^ 2)⁻¹))
  have h2 := hC.mul hA.sin
  have hh := h1.prodMk h2
  have hw : Real.tanh t ^ 2 + 1 / Real.cosh t ^ 2 = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [one_div] at hw
  convert hh using 1 <;> first | rfl |
    (funext x; apply Prod.ext <;> simp [physicalRadiusNormalizedCoordinates, div_eq_mul_inv, mul_comm]) |
    (apply ContinuousLinearMap.ext
     intro y
     apply Prod.ext <;> simp [ContinuousLinearMap.prod_apply]
     nlinarith [congrArg (fun a : ℝ => a * y.1) hw])

/-- Actual first-order error of the ORIGINAL normalized tangent projection,
in both coordinates on a FULL neighborhood of zero. -/
theorem physicalRadiusNormalizedCoordinates_sub_id_isLittleO (t : ℝ) :
    (fun h : ℝ × ℝ => physicalRadiusNormalizedCoordinates t h - h) =o[𝓝 (0, 0)]
      (fun h : ℝ × ℝ => h) := by
  have hz : physicalRadiusNormalizedCoordinates t (0 : ℝ × ℝ) = 0 := physicalRadiusNormalizedCoordinates_zero t
  simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hz, sub_zero,
    ContinuousLinearMap.id_apply] using (physicalRadiusNormalizedCoordinates_hasFDerivAt_zero t).isLittleO

/-- A uniform, two-variable local error bound; the estimate is not
restricted to fixed rays or to radial displacement. -/
theorem physicalRadiusNormalizedCoordinates_local_error_bound (t : ℝ) :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0, 0),
      ‖physicalRadiusNormalizedCoordinates t h - h‖ ≤ (1 / 2 : ℝ) * ‖h‖ :=
  (Asymptotics.isLittleO_iff.mp (physicalRadiusNormalizedCoordinates_sub_id_isLittleO t)) (by norm_num)


/-- Genuine normalized projected displacement cannot vanish off the pole
on a full neighborhood. No nonvanishing condition is assumed. -/
theorem physicalRadiusNormalizedCoordinates_eventually_ne_zero (t : ℝ) :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0, 0), h ≠ (0, 0) → physicalRadiusNormalizedCoordinates t h ≠ (0, 0) := by
  filter_upwards [physicalRadiusNormalizedCoordinates_local_error_bound t] with h hh hne he
  rw [he] at hh
  change ‖(0 : ℝ × ℝ) - h‖ ≤ (1 / 2 : ℝ) * ‖h‖ at hh
  rw [zero_sub, norm_neg] at hh
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hne
  linarith

/-- Positivity of the ACTUAL geometrically projected physical radius in
a full punctured neighborhood, for the original immersion and every pole angle. -/
theorem annulusPhysicalPoleRadius_eventually_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0, 0), h ≠ (0, 0) → 0 < annulusPhysicalPoleRadius c t theta h := by
  filter_upwards [physicalRadiusNormalizedCoordinates_eventually_ne_zero t] with h hh hne
  have hF := hh hne
  have hsq : 0 < (physicalRadiusNormalizedCoordinates t h).1 ^ 2 +
      (physicalRadiusNormalizedCoordinates t h).2 ^ 2 := by
    by_contra hbad
    have hz1 : (physicalRadiusNormalizedCoordinates t h).1 = 0 := by nlinarith [sq_nonneg (physicalRadiusNormalizedCoordinates t h).2]
    have hz2 : (physicalRadiusNormalizedCoordinates t h).2 = 0 := by nlinarith [sq_nonneg (physicalRadiusNormalizedCoordinates t h).1]
    exact hF (Prod.ext hz1 hz2)
  have hp : 0 < annulusPhysicalPoleRadius c t theta h ^ 2 := by
    rw [annulusPhysicalPoleRadius_sq_normalized hc hc1]
    exact mul_pos (sq_pos_of_pos (annulusRadius_pos hc hc1 t)) hsq
  have hn : 0 ≤ annulusPhysicalPoleRadius c t theta h := norm_nonneg _
  nlinarith

/-- Euclidean flat displacement length used by the SOURCE statement;
it is explicitly distinguished from the max norm on the product type. -/
def physicalRadiusFlatDisplacement (h : ℝ × ℝ) : ℝ := Real.sqrt (h.1 ^ 2 + h.2 ^ 2)

theorem physicalRadiusFlatDisplacement_nonneg (h : ℝ × ℝ) :
    0 ≤ physicalRadiusFlatDisplacement h := Real.sqrt_nonneg _

theorem physicalRadiusFlatDisplacement_sq (h : ℝ × ℝ) :
    physicalRadiusFlatDisplacement h ^ 2 = h.1 ^ 2 + h.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Proven comparison between the SOURCE Euclidean flat length and the
ambient product norm used for Frechet differentiation. -/
theorem physicalRadiusFlatDisplacement_norm_bounds (h : ℝ × ℝ) :
    ‖h‖ ≤ physicalRadiusFlatDisplacement h ∧ physicalRadiusFlatDisplacement h ≤ 2 * ‖h‖ := by
  have hs := physicalRadiusFlatDisplacement_sq h
  have hp := physicalRadiusFlatDisplacement_nonneg h
  have hn := norm_nonneg h
  have h1 : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le h
  have hs1 : h.1 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg h.1) hn).mpr h1
  have hs2 : h.2 ^ 2 ≤ ‖h‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg h.2) hn).mpr h2
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · nlinarith [sq_abs h.1, abs_nonneg h.1, sq_nonneg h.2]
    · nlinarith [sq_abs h.2, abs_nonneg h.2, sq_nonneg h.1]
  · nlinarith

/-- Exact UNSQUARED identity for the actual physical radius with the
original positive conformal factor and Euclidean tangent-frame norm. -/
theorem annulusPhysicalPoleRadius_eq_normalized {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t theta : ℝ) (h : ℝ × ℝ) :
    annulusPhysicalPoleRadius c t theta h = annulusRadius c t *
      physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates t h) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (annulusRadius_pos hc hc1 t).le
    (physicalRadiusFlatDisplacement_nonneg _))).mp
  change annulusPhysicalPoleRadius c t theta h ^ 2 =
    (annulusRadius c t * physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates t h)) ^ 2
  rw [annulusPhysicalPoleRadius_sq_normalized hc hc1, mul_pow, physicalRadiusFlatDisplacement_sq]


end SteklovLean.Realization.Finite


