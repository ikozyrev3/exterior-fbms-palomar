module

public import SteklovLean.Realization.Analytic.ExteriorSeedJet
public import SteklovLean.Realization.Analytic.ExteriorSeedPatchBound
public import SteklovLean.Realization.Analytic.FilledHomogeneousEndNormalization
public import SteklovLean.Realization.Analytic.HalfBoundaryLiftLinearMap
public import SteklovLean.Realization.Analytic.HalfCorrectionHeightNorm

@[expose] public section

/-! For lem:lift: the height norm on the sheet with one half hole, as a property of a function, and its polynomial
bound for the canonical half-centre lift. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_0c889251_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The annulus `R ≤ r ≤ κ` around a half centre in log-polar coordinates `z = (x, φ)`, `r = k e^{-x}`, on the side
`cos φ ≥ 0` of the sheet. -/
def liftAnnulus (k R κ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ Real.cos z.2 ∧ R ≤ k * Real.exp (-z.1) ∧ k * Real.exp (-z.1) ≤ κ}

/-- The point of the sheet with log-polar coordinates `z` around `(a, θ₀)`. -/
def centrePolar (a θ0 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a + Real.exp (-z.1) * Real.cos z.2, θ0 + Real.exp (-z.1) * Real.sin z.2)

/-- The part `a ≤ t ≤ S` of the sheet at distance at least `κ` (in the conformal coordinate of scale `k`) from the
centre `(a, θ₀)` and its images `(a, θ₀ + 2πm)`. -/
def liftCompact (a θ0 k κ S : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ S ∧ axisAffine (-(k * a), -(k * θ0)) (k, k) p ∈ exteriorImages (2 * Real.pi * k) κ}

/-- **The height norm on the sheet with one half hole is at most `M`.** The three parts are: the `C^{2,α}` norm in
log-polar coordinates on the annulus `R ≤ r ≤ κ` (this is the norm at scale `r`, up to the hole); the `C^{2,α}`
norm in the coordinates `(t, θ)` on the rest of `t ≤ S`; and on the end `t ≥ a + 11` the limit together with the
`C^{2,α}` norm of `e^{δt}(u - u_∞)`. -/
def LiftHeightBound (α : ℝ≥0) (δ a θ0 k R κ S : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  PatchC2Bound α (liftAnnulus k R κ) (fun z => u (centrePolar a θ0 z)) M ∧
  PatchC2Bound α (liftCompact a θ0 k κ S) u M ∧
  ∃ (c : ℝ) (w : ℝ × ℝ → ℝ), |c| ≤ M ∧ (∀ p : ℝ × ℝ, a + 11 ≤ p.1 → u p = c + Real.exp (-δ * p.1) * w p) ∧
    PatchC2Bound α {p | a + 11 ≤ p.1} w M

variable {α : ℝ≥0} {d R κ : ℝ}

theorem boundary_scale_bounds (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
    (hcentre : t.val = filledDoublingA d) :
    1 / 2 ≤ filledDoublingScale d t.val ∧ filledDoublingScale d t.val ≤ 4 / 5 := by
  rw [hcentre, filledDoublingScale_boundary hd0.le hd]
  exact ⟨filledDoublingC_lower hd, filledDoublingC_upper hd0.le⟩

/-- The main part in terms of the periodized function in conformal coordinates. -/
theorem seed_eq_periodized (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α) (p : ℝ × ℝ) :
    filledPhysicalPeriodizedSeed t θ0 R f p =
      holeCartesianPeriodizedValue (2 * Real.pi * filledDoublingScale d t.val) R f
        (axisAffine (-(filledDoublingScale d t.val * t.val), -(filledDoublingScale d t.val * θ0))
          (filledDoublingScale d t.val, filledDoublingScale d t.val) p) := by
  unfold filledPhysicalPeriodizedSeed physicalCentrePeriodization holeCartesianPeriodizedValue
  congr 1
  apply Complex.ext
  · change filledDoublingScale d t.val * (p.1 - t.val) =
      -(filledDoublingScale d t.val * t.val) + filledDoublingScale d t.val * p.1
    ring
  · change filledDoublingScale d t.val * (p.2 - θ0) =
      -(filledDoublingScale d t.val * θ0) + filledDoublingScale d t.val * p.2
    ring

/-- The main part near the centre, in log-polar coordinates. -/
theorem seed_centrePolar (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (z : ℝ × ℝ) (hz : filledDoublingScale d t.val * Real.exp (-z.1) ≤ 1) :
    filledPhysicalPeriodizedSeed t θ0 R f (centrePolar t.val θ0 z) =
      holeCartesianFixedCutoffComplexValue R f
        (holePolarPoint (filledDoublingScale d t.val * Real.exp (-z.1)) 1 (z.2 : AddCircle (2 * Real.pi))) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hk2 := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0.le hd t.property)
  have hL : 3 < 2 * Real.pi * filledDoublingScale d t.val := by nlinarith [Real.pi_gt_three]
  have hr : 0 ≤ filledDoublingScale d t.val * Real.exp (-z.1) := by positivity
  unfold filledPhysicalPeriodizedSeed physicalCentrePeriodization
  have e : (⟨filledDoublingScale d t.val * ((centrePolar t.val θ0 z).1 - (t.val, θ0).1),
      filledDoublingScale d t.val * ((centrePolar t.val θ0 z).2 - (t.val, θ0).2)⟩ : ℂ) =
      holePolarPoint (filledDoublingScale d t.val * Real.exp (-z.1)) 1 (z.2 : AddCircle (2 * Real.pi)) := by
    unfold holePolarPoint centrePolar
    rw [circleFirstCosine_real, circleFirstSine_real]
    apply Complex.ext <;> dsimp only <;> ring
  rw [e]
  refine verticalPeriodization_eq_of_norm_lt_period_sub_two hL _
    (fun w hw => holeCartesianFixedCutoffComplexValue_zero_closed f w hw) _ ?_
  rw [holePolarPoint_norm hr (by norm_num : (0 : ℝ) ≤ 1), mul_one]
  linarith

/-- **The main part on the annulus.** -/
theorem seed_annulus_bound (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hκ : κ ≤ 1) (f : CircleC2Jet α) :
    PatchC2Bound α (liftAnnulus (filledDoublingScale d t.val) R κ)
      (fun z => filledPhysicalPeriodizedSeed t θ0 R f (centrePolar t.val θ0 z)) (exteriorSeedConstant α * ‖f‖) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  obtain ⟨W, hW, hv⟩ := exists_exteriorSeedJet hα hα1 hR f
  have h1 := patchC2Bound_of_norm (D := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) W (fun z hz => hz.1) hW
  have hσ (z : ℝ × ℝ) (hz : z ∈ liftAnnulus (filledDoublingScale d t.val) R κ) :
      0 ≤ Real.log (filledDoublingScale d t.val / R) + -1 * z.1 := by
    have h2 := Real.log_le_log hR hz.2.1
    rw [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [Real.log_div hk.ne' hR.ne']
    linarith
  have h2 := h1.comp_axisAffine hα1.le ((norm_nonneg W).trans hW) (b := (Real.log (filledDoublingScale d t.val / R), 0))
    (h := (-1, 1)) (H := 1) le_rfl (by norm_num) (by norm_num)
    (D' := liftAnnulus (filledDoublingScale d t.val) R κ) (fun z hz => ⟨hσ z hz, mem_univ _⟩)
  rw [one_pow, one_mul] at h2
  refine h2.congr fun z hz => ?_
  rw [seed_centrePolar hd0 hd t θ0 f z (hz.2.2.trans hκ)]
  have hs := hσ z hz
  have hp : cylinderPoint 0 (axisAffine (Real.log (filledDoublingScale d t.val / R), 0) (-1, 1) z) =
      ((⟨_, hs⟩ : Ici (0 : ℝ)), (z.2 : AddCircle (2 * Real.pi))) := by
    refine Prod.ext (Subtype.ext (halfLineRetraction_eq hs)) ?_
    change ((0 + 1 * z.2 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [zero_add, one_mul]
  rw [hp, hv]
  congr 2
  change R * Real.exp (Real.log (filledDoublingScale d t.val / R) + -1 * z.1) = _
  rw [Real.exp_add, Real.exp_log (div_pos hk hR), neg_one_mul]
  field_simp

/-- **The main part on the compact part away from the centre.** -/
theorem seed_compact_bound {S : ℝ} (hα1 : (α : ℝ) < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (f : CircleC2Jet α) {M : ℝ}
    (hM : 0 ≤ M) (h : PatchC2Bound α (exteriorImages (2 * Real.pi * filledDoublingScale d t.val) κ)
      (holeCartesianPeriodizedValue (2 * Real.pi * filledDoublingScale d t.val) R f) M) :
    PatchC2Bound α (liftCompact t.val θ0 (filledDoublingScale d t.val) κ S)
      (filledPhysicalPeriodizedSeed t θ0 R f) M := by
  obtain ⟨hk0, hk1⟩ := boundary_scale_bounds hd0 hd t hcentre
  have hk : |filledDoublingScale d t.val| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 := h.comp_axisAffine hα1.le hM (b := (-(filledDoublingScale d t.val * t.val),
    -(filledDoublingScale d t.val * θ0))) (h := (filledDoublingScale d t.val, filledDoublingScale d t.val)) (H := 1)
    le_rfl hk hk (D' := liftCompact t.val θ0 (filledDoublingScale d t.val) κ S) (fun p hp => hp.2.2)
  rw [one_pow, one_mul] at h2
  exact h2.congr fun p _ => (seed_eq_periodized t θ0 f p).symm

/-- Distance to the centre in the cylinder against the distance to all images. -/
theorem compact_dist_lower {a θ0 k S x1 : ℝ} (hk : 0 < k) (t : Ici a) (ht : t.val = a) {p : ℝ × ℝ}
    (hp : p ∈ liftCompact t.val θ0 k (k * Real.exp (-x1)) S) :
    4 * (Real.exp (-x1) / 6) ≤ dist (cylinderPoint a p) (t, (θ0 : AddCircle (2 * Real.pi))) := by
  by_contra! hlt
  have he := Real.exp_pos (-x1)
  obtain ⟨h, hh, hd⟩ := exists_circle_difference_lift (p.2 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))
  rw [Prod.dist_eq, max_lt_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have hpa : a ≤ p.1 := by have := hp.1; rwa [ht] at this
  rw [Subtype.dist_eq] at h1
  change dist (halfLineRetraction a p.1).val t.val < _ at h1
  rw [halfLineRetraction_eq hpa, Real.dist_eq] at h1
  change dist (p.2 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)) < _ at h2
  rw [← hd] at h2
  have hh' : ((h - (p.2 - θ0) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ← hh, sub_sub_cancel, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hh'
  rw [zsmul_eq_mul] at hm
  have hb := hp.2.2 m
  set X := p.1 - t.val with hX
  have hsq : ‖Complex.equivRealProdCLM.symm (axisAffine (-(k * t.val), -(k * θ0)) (k, k) p +
      (0, (m : ℝ) * (2 * Real.pi * k)))‖ ^ 2 = k ^ 2 * (X ^ 2 + h ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (-(k * t.val) + k * p.1 + 0) * (-(k * t.val) + k * p.1 + 0) +
      (-(k * θ0) + k * p.2 + (m : ℝ) * (2 * Real.pi * k)) * (-(k * θ0) + k * p.2 + (m : ℝ) * (2 * Real.pi * k)) = _
    have e : h = p.2 - θ0 + (m : ℝ) * (2 * Real.pi) := by linarith
    rw [e, hX]; ring
  have hb2 := pow_le_pow_left₀ (by positivity) hb 2
  rw [hsq, mul_pow] at hb2
  have hb3 : Real.exp (-x1) ^ 2 ≤ X ^ 2 + h ^ 2 := le_of_mul_le_mul_left hb2 (by positivity)
  have h1' : X ^ 2 ≤ (4 * (Real.exp (-x1) / 6)) ^ 2 := by
    rw [← sq_abs X]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  have h2' : h ^ 2 ≤ (4 * (Real.exp (-x1) / 6)) ^ 2 := by
    rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
  nlinarith [sq_pos_of_pos he]

/-- `Ω = 1` on the end `t ≥ a + 11`. -/
theorem articleOmega_end_eq_one (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (p : ℝ × ℝ) (hp : filledDoublingA d + 11 ≤ p.1) :
    filledDoublingArticleOmega d p = 1 := by
  refine filledDoublingArticleOmega_end hd0.le hd p ?_
  have ha := filledDoublingA_nonneg hd
  have hc := filledDoublingC_lower hd
  have hw := filledDoublingWaist_pos hd0.le hd
  have hb : filledDoublingWaist d * Real.cosh (filledDoublingA d) = filledDoublingC d :=
    filledDoublingScale_boundary hd0.le hd
  have hcosh : 6 ≤ Real.cosh (p.1 - filledDoublingA d) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (p.1 - filledDoublingA d), Real.exp_pos (-(p.1 - filledDoublingA d))]
  have hadd : Real.cosh (filledDoublingA d) * 6 ≤ Real.cosh p.1 := by
    have e : Real.cosh p.1 = Real.cosh (filledDoublingA d) * Real.cosh (p.1 - filledDoublingA d) +
        Real.sinh (filledDoublingA d) * Real.sinh (p.1 - filledDoublingA d) := by
      rw [← Real.cosh_add]; congr 1; ring
    have h1 : 0 ≤ Real.sinh (filledDoublingA d) * Real.sinh (p.1 - filledDoublingA d) :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr (by linarith))
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hcosh (Real.cosh_pos (filledDoublingA d)).le]
  have hs : 3 ≤ filledDoublingScale d p.1 := by
    change 3 ≤ filledDoublingWaist d * Real.cosh p.1
    have h1 := mul_le_mul_of_nonneg_left hadd hw.le
    linarith
  have hn := filledDoublingNativeImmersion_norm_sq hd0.le hd p.1 p.2
  unfold filledDoublingRadiusSq at hn
  refine le_of_sq_le_sq (?_ : (3 : ℝ) ^ 2 ≤ ‖(filledDoublingNativeImmersion hd0.le hd).toFun (p.1, p.2)‖ ^ 2)
    (norm_nonneg _)
  rw [hn]
  nlinarith [sq_nonneg (filledDoublingHeight d p.1)]

/-- The correction on the end, where `Ω = 1`. -/
theorem omegaCorrection_end_value {δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ × ℝ)
    (hp : filledDoublingA d + 11 ≤ p.1) : filledNativeOmegaCorrection hd hα1 hδ hδ1 C U p =
      C + Real.exp (-δ * p.1) * values (U.val 0) (cylinderPoint (filledDoublingA d) p) := by
  have ha : filledDoublingA d ≤ p.1 := by linarith
  have e : cylinderPoint (filledDoublingA d) p = ((⟨p.1, ha⟩ : Ici (filledDoublingA d)),
      (p.2 : AddCircle (2 * Real.pi))) := Prod.ext (Subtype.ext (halfLineRetraction_eq ha)) rfl
  have e' : (halfLineRetraction (filledDoublingA d) p.1, ((0 + p.2 : ℝ) : AddCircle (2 * Real.pi))) =
      cylinderPoint (filledDoublingA d) p := by rw [zero_add]; rfl
  unfold filledNativeOmegaCorrection filledUnitCoordinateLift
  rw [articleOmega_end_eq_one hd0 hd p hp, one_mul, e', filledCylinderEndC2Jet_value, e]

theorem end_restriction_bound {a M : ℝ} (U : FilledC2HolderJet a α) (hM : 0 ≤ M)
    (h : ∀ i, ‖sourceRestriction {p : FilledCylinder a | a + 8 + 2 < p.1.val} (U.val i)‖ ≤ M) :
    PatchC2Bound α {p | a + 11 ≤ p.1} (fun p => values (U.val 0) (cylinderPoint a p)) M := by
  refine patchC2Bound_of_jet U (T := {p | a + 8 + 2 < p.1.val}) (fun p hp => ?_) hM
    (fun p hp i => (abs_values_le_norm (sourceRestriction _ (U.val i)) ⟨p, hp⟩).trans (h i))
    (fun i _ p hp q hq => (values_holder_bound (sourceRestriction _ (U.val i)) ⟨p, hp⟩ ⟨q, hq⟩).trans
      (mul_le_mul_of_nonneg_right (h i) (Real.rpow_nonneg dist_nonneg _)))
  have hp' : a + 11 ≤ p.1 := hp
  refine ⟨by linarith, ?_⟩
  change a + 8 + 2 < (halfLineRetraction a p.1).val
  rw [halfLineRetraction_eq (by linarith)]; linarith

section
variable {δ L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d)
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The correction as a function on the half-plane. -/
def halfCorrectionValue (f : CircleMeanZeroC2Jet α) : ℝ × ℝ → ℝ :=
  let z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2

theorem halfCorrectionValue_eq (f : CircleMeanZeroC2Jet α) (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) :
    values ((halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).val 0)
      (cylinderPoint (filledDoublingA d) p) =
      halfCorrectionValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p :=
  filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le _ _ p hp

/-- **The correction on the annulus.** -/
theorem correction_annulus_bound (f : CircleMeanZeroC2Jet α) {k x1 M : ℝ} (hk : 0 < k) (hx1 : 0 ≤ x1) (hM : 0 ≤ M)
    (h : halfCorrectionAnnulusBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f x1 M) :
    PatchC2Bound α (liftAnnulus k R (k * Real.exp (-x1)))
      (fun z => halfCorrectionValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
        (centrePolar (filledDoublingA d) θ0 z)) (2 * M) := by
  have hz1 (z : ℝ × ℝ) (hz : z ∈ liftAnnulus k R (k * Real.exp (-x1))) : x1 ≤ z.1 := by
    have h1 := Real.exp_le_exp.mp (le_of_mul_le_mul_left hz.2.2 hk)
    linarith
  refine (patchC2Bound_of_unitSize _ h (fun z hz => ⟨hx1.trans (hz1 z hz), hz1 z hz⟩) hM).congr fun z hz => ?_
  have hz0 : 0 ≤ z.1 := hx1.trans (hz1 z hz)
  have hp : cylinderPoint 0 z = ((⟨z.1, hz0⟩ : Ici (0 : ℝ)), (z.2 : AddCircle (2 * Real.pi))) :=
    Prod.ext (Subtype.ext (halfLineRetraction_eq hz0)) rfl
  have hc : filledDoublingA d ≤ (centrePolar (filledDoublingA d) θ0 z).1 :=
    le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hz.1)
  rw [hp, ← halfCorrectionValue_eq hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f _ hc]
  refine (((reflectedDiskJet hα (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
    (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (filledDoublingA d) θ0 0).coordinates_real
      le_rfl hα1.le ⟨z.1, hz0⟩ z.2).1).trans ?_
  refine (filledNeumannReflectedCoordinates_restrict hα _
    (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) 0
    ⟨(centrePolar (filledDoublingA d) θ0 z).1, hc⟩ _).trans ?_
  refine congrArg _ (Prod.ext (Subtype.ext (halfLineRetraction_eq hc).symm) rfl)

/-- The scaled norm at scale one bounds the components. -/
theorem patchC2Bound_of_scaledNorm {a M : ℝ} (J : FilledC2HolderJet a α) {T : Set (FilledCylinder a)}
    {D : Set (ℝ × ℝ)} (hD : ∀ z ∈ D, a ≤ z.1 ∧ cylinderPoint a z ∈ T) (hJ : filledScaledPatchC2Norm 1 T J ≤ M) :
    PatchC2Bound α D (fun z => values (J.val 0) (cylinderPoint a z)) M := by
  unfold filledScaledPatchC2Norm at hJ
  simp only [one_pow, one_smul, Real.one_rpow, one_mul] at hJ
  have n (i : Fin 6) := norm_nonneg (values (sourceRestriction T (J.val i)))
  have q (i : Fin 6) := norm_nonneg (quotient (sourceRestriction T (J.val i)))
  have hv (i : Fin 6) : ‖values (sourceRestriction T (J.val i))‖ ≤ M := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [n 0, n 1, n 2, n 3, n 4, n 5, q 3, q 4, q 5]
  refine patchC2Bound_of_jet J hD ((n 0).trans (hv 0))
    (fun p hp i => ((values (sourceRestriction T (J.val i))).norm_coe_le_norm ⟨p, hp⟩).trans (hv i))
    (fun i hi p hp r hr => ?_)
  refine (abs_values_sub_le_quotient_norm (sourceRestriction T (J.val i)) ⟨p, hp⟩ ⟨r, hr⟩).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  have hcase : i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcase with rfl | rfl | rfl <;> linarith [n 0, n 1, n 2, n 3, n 4, n 5, q 3, q 4, q 5]

/-- **The correction on the compact part.** -/
theorem correction_compact_bound (f : CircleMeanZeroC2Jet α) {k x1 M : ℝ} (hk : 0 < k)
    (h : halfCorrectionCompactBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f x1 M) :
    PatchC2Bound α (liftCompact t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L))
      (halfCorrectionValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) M := by
  have h1 := h 1 zero_le_one
  rw [max_self, one_pow, one_mul] at h1
  have ha (p : ℝ × ℝ) (hp : p ∈ liftCompact t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L)) :
      filledDoublingA d ≤ p.1 := by have := hp.1; rwa [hcentre] at this
  have hD (p : ℝ × ℝ) (hp : p ∈ liftCompact t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L)) :
      filledDoublingA d ≤ p.1 ∧ cylinderPoint (filledDoublingA d) p ∈ {p : FilledCylinder (filledDoublingA d) |
        p.1.val ≤ filledDoublingT d + L ∧
          4 * (Real.exp (-x1) / 6) ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))} := by
    refine ⟨ha p hp, ?_, compact_dist_lower hk t hcentre hp⟩
    change (halfLineRetraction (filledDoublingA d) p.1).val ≤ _
    rw [halfLineRetraction_eq (ha p hp)]; exact hp.2.1
  exact (patchC2Bound_of_scaledNorm _ hD h1).congr
    fun p hp => halfCorrectionValue_eq hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p (ha p hp)

/-- **The correction on the end.** -/
theorem correction_end_bound (f : CircleMeanZeroC2Jet α) {M : ℝ}
    (h : halfCorrectionEndBound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f M) :
    ∃ (c : ℝ) (w : ℝ × ℝ → ℝ), |c| ≤ M ∧ (∀ p : ℝ × ℝ, filledDoublingA d + 11 ≤ p.1 →
      halfCorrectionValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p = c + Real.exp (-δ * p.1) * w p) ∧
      PatchC2Bound α {p | filledDoublingA d + 11 ≤ p.1} w M := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨_, _, h1, fun p hp => omegaCorrection_end_value hd0 hd hα1.le hδ.le hδ1.le _ _ p hp,
    end_restriction_bound _ ((abs_nonneg _).trans h1) h2⟩

end

/-- `R (1 + |log R|)^n` is small for small `R`. -/
theorem exists_small_radius (A : ℝ) (n : ℕ) :
    ∃ R0 : ℝ, 0 < R0 ∧ R0 ≤ 1 / 3 ∧ ∀ R : ℝ, 0 < R → R ≤ R0 → R * (A * (1 + |Real.log R|) ^ n) < 1 := by
  set m : ℝ := 2 * (n + 1) with hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : 0 < m := by positivity
  have hm1 : 1 ≤ m := by rw [hm]; linarith
  set Q : ℝ := |A| * m ^ n + 1 with hQ
  have hQ0 : 1 ≤ Q := by have : 0 ≤ |A| * m ^ n := by positivity
                         linarith
  refine ⟨min (1 / 3) (1 / (Q ^ 2 * 4)), by positivity, min_le_left _ _, fun R hR hRR => ?_⟩
  have hR3 : R ≤ 1 / 3 := hRR.trans (min_le_left _ _)
  have hRQ : R ≤ 1 / (Q ^ 2 * 4) := hRR.trans (min_le_right _ _)
  have hl : Real.log R ≤ 0 := Real.log_nonpos hR.le (by linarith)
  set y := -Real.log R with hy
  have hy0 : 0 ≤ y := by linarith
  have hRy : R = Real.exp (-y) := by rw [hy, neg_neg, Real.exp_log hR]
  rw [abs_of_nonpos hl, ← hy]
  have h1 : 1 + y ≤ m * Real.exp (y / m) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y / m)) hm0.le
    rw [mul_add, mul_div_cancel₀ _ hm0.ne'] at h2
    linarith
  have h3 : (1 + y) ^ n ≤ m ^ n * Real.exp (y / 2) := by
    refine (pow_le_pow_left₀ (by linarith) h1 n).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ hm0 (by norm_num), hm]
    nlinarith
  have hs : Real.exp (-(y / 2)) * (2 * Q) ≤ 1 := by
    have h4 : (Real.exp (-(y / 2)) * (2 * Q)) ^ 2 ≤ 1 := by
      have e : Real.exp (-(y / 2)) ^ 2 = R := by rw [hRy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, e]
      have h5 := (le_div_iff₀ (by positivity)).mp hRQ
      linarith
    exact (sq_le_one_iff₀ (by positivity)).mp h4
  have hE : Real.exp (-y) * Real.exp (y / 2) = Real.exp (-(y / 2)) := by rw [← Real.exp_add]; congr 1; ring
  calc R * (A * (1 + y) ^ n) ≤ R * (|A| * (m ^ n * Real.exp (y / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hR.le
        exact (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg A))
    _ = (Q - 1) * Real.exp (-(y / 2)) := by rw [← hE, ← hRy, hQ]; ring
    _ < 1 := by nlinarith [Real.exp_pos (-(y / 2))]

/-- The three parts of the lift from those of the main part and of the correction. -/
theorem halfLift_bound_of_parts {δ L W K x1 M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (f : CircleMeanZeroC2Jet α) (hx1 : 0 ≤ x1)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hseed : PatchC2Bound α (exteriorImages (2 * Real.pi * filledDoublingScale d t.val)
      (filledDoublingScale d t.val * Real.exp (-x1)))
      (holeCartesianPeriodizedValue (2 * Real.pi * filledDoublingScale d t.val) R f.val) K)
    (hW : exteriorSeedConstant α * ‖f.val‖ ≤ W) (hW0 : 0 ≤ W)
    (h : halfCorrectionHeightBounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 L f x1 M M M) :
    LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val) R
      (filledDoublingScale d t.val * Real.exp (-x1)) (filledDoublingT d + L)
      (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) (W + K + 2 * M) := by
  obtain ⟨hk0, hk1⟩ := boundary_scale_bounds hd0 hd t hcentre
  have hk : 0 < filledDoublingScale d t.val := by linarith
  have hκ : filledDoublingScale d t.val * Real.exp (-x1) ≤ 1 :=
    (mul_le_mul (by linarith : filledDoublingScale d t.val ≤ 1) (Real.exp_le_one_iff.mpr (by linarith))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have s1 := (seed_annulus_bound hα hα1 hd0 hd t θ0 hR hκ f.val).mono hW
    rw [hcentre] at s1 ⊢
    have c1 := correction_annulus_bound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      (k := filledDoublingScale d (filledDoublingA d)) (by rwa [hcentre] at hk) hx1 hM a1
    exact (s1.sub c1).mono (by linarith)
  · have s2 := seed_compact_bound (S := filledDoublingT d + L) hα1 hd0 hd t θ0 hcentre f.val hK hseed
    have c2 := correction_compact_bound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f hk a2
    rw [hcentre] at s2 c2 ⊢
    exact (s2.sub c2).mono (by linarith)
  · obtain ⟨c, w, hc, hu, hw⟩ := correction_end_bound hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f a3
    refine ⟨-c, fun p => 0 - w p, by rw [abs_neg]; linarith, fun p hp => ?_,
      (patchC2Bound_zero.sub hw).mono (by linarith)⟩
    have ha : filledDoublingA d ≤ p.1 := by linarith
    have hz : filledPhysicalPeriodizedSeed t θ0 R f.val p = 0 :=
      filledPhysicalQuotientSeed_zero_far (R := R) hd0.le hd t θ0 f.val (⟨p.1, ha⟩, (p.2 : AddCircle (2 * Real.pi)))
        (by change t.val + 6 ≤ p.1; rw [hcentre]; linarith)
    change filledPhysicalPeriodizedSeed t θ0 R f.val p -
      halfCorrectionValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p = _
    rw [hz, hu p hp]; ring

/-- Final constants. -/
theorem lift_constants_arithmetic {E K B Y N R q : ℝ} {n : ℕ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hB : 1 ≤ B) (hY : 1 ≤ Y)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hR1 : R ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 2 * (B * Y ^ n)) :
    q ≤ (E + 16 * K * B ^ 4 + 2 * B) * Y ^ (4 * n) ∧
      E * N + K * q ^ 4 * R * N + 2 * (B * Y ^ n * N) ≤ (E + 16 * K * B ^ 4 + 2 * B) * Y ^ (4 * n) * N := by
  have h1 : 1 ≤ Y ^ (4 * n) := one_le_pow₀ hY
  have h2 : Y ^ n ≤ Y ^ (4 * n) := pow_le_pow_right₀ hY (by omega)
  have h3 : B * Y ^ n ≤ B * Y ^ (4 * n) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 0 ≤ E * Y ^ (4 * n) := by positivity
  have h5 : 0 ≤ 16 * K * B ^ 4 * Y ^ (4 * n) := by positivity
  have h6 : E ≤ E * Y ^ (4 * n) := le_mul_of_one_le_right hE h1
  have h7 : K * q ^ 4 * R ≤ 16 * K * B ^ 4 * Y ^ (4 * n) := by
    have h8 : q ^ 4 ≤ (2 * (B * Y ^ n)) ^ 4 := pow_le_pow_left₀ hq0 hq 4
    calc K * q ^ 4 * R ≤ K * (2 * (B * Y ^ n)) ^ 4 * 1 := by gcongr
      _ = _ := by ring
  refine ⟨by linarith, ?_⟩
  calc _ = (E + K * q ^ 4 * R + 2 * (B * Y ^ n)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hN

set_option maxHeartbeats 1000000 in
/-- **The height norm of the lift for every admissible number `k` of excluded strips**, `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`:
the radius is explicit and is the same for all data. -/
theorem halfLift_height_norm_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 11 ≤ L) (hC : 1 ≤ C) {κ0 : ℝ} (hκ0 : 0 < κ0) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1), R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ),
      B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        R < filledDoublingScale d t.val * Real.exp (-(5 * k)) ∧ filledDoublingScale d t.val * Real.exp (-(5 * k)) ≤ κ0 ∧
        (filledDoublingScale d t.val * Real.exp (-(5 * k)))⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val) R
          (filledDoublingScale d t.val * Real.exp (-(5 * k))) (filledDoublingT d + L)
          (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hcorr := halfCorrection_height_norm_at hα hα1 hδ hδ1 hL hC
  obtain ⟨B1, n1, hB1, hcorr⟩ := hcorr
  have hκi : 0 < κ0⁻¹ := inv_pos.mpr hκ0
  refine ⟨B1 + κ0⁻¹, n1, by linarith, fun {E} hE e => ?_⟩
  have hcorr := hcorr hE e
  obtain ⟨B, n, hB, hcorr⟩ := hcorr
  have hs := exists_exteriorSeed_patch_bound hα hα1
  obtain ⟨K, hK, hs⟩ := hs
  have hsmall := exists_small_radius (2 * B) n
  obtain ⟨R0, hR0, hR03, hsmall⟩ := hsmall
  have hE : 0 ≤ exteriorSeedConstant α :=
    mul_nonneg (mul_nonneg (by norm_num) logCutoffConstant_nonneg)
      ((norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1))
  refine ⟨exteriorSeedConstant α + 16 * K * B ^ 4 + 2 * B, 4 * n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hcentre hR hR1 hRR hdY f k hk1 hk2
  have hYn : 1 ≤ (1 + |Real.log R|) ^ n1 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hkκ : κ0⁻¹ ≤ Real.exp (5 * k) := by
    refine le_trans ?_ hk1
    calc κ0⁻¹ ≤ B1 + κ0⁻¹ := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hYn
  have hf := hcorr hd0 hd t θ0 hcentre hR hR1 hdY f k
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hk1) hk2
  have hk5 : (0 : ℝ) ≤ 5 * k := by positivity
  have hkκ' : Real.exp (-(5 * (k : ℝ))) ≤ κ0 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hκ0 hkκ
  obtain ⟨x1, hx1d⟩ : ∃ x1 : ℝ, x1 = 5 * (k : ℝ) := ⟨_, rfl⟩
  rw [← hx1d] at hf ⊢
  obtain ⟨hex, hbounds⟩ := hf
  have hx1 : 0 ≤ x1 := by linarith
  have hk := boundary_scale_bounds hd0 hd t hcentre
  obtain ⟨hk0, hk1⟩ := hk
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hκ : 0 < filledDoublingScale d t.val * Real.exp (-x1) := mul_pos (by linarith) (Real.exp_pos _)
  have hκinv : (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ ≤ 2 * (B * (1 + |Real.log R|) ^ n) := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    have h1 : (filledDoublingScale d t.val)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact mul_le_mul h1 hex (Real.exp_pos _).le (by norm_num)
  have hκ1 : filledDoublingScale d t.val * Real.exp (-x1) ≤ 1 :=
    (mul_le_mul (by linarith : filledDoublingScale d t.val ≤ 1) (Real.exp_le_one_iff.mpr (by linarith))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hRκ : R < filledDoublingScale d t.val * Real.exp (-x1) := by
    have h1 : R * (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ < 1 :=
      (mul_le_mul_of_nonneg_left hκinv hR.le).trans_lt (by rw [← mul_assoc 2]; exact hsmall R hR hRR)
    rwa [← div_eq_mul_inv, div_lt_one hκ] at h1
  have hseed := hs (filledDoubling_physical_angular_period_ge_three hd0.le hd t) hR (by linarith) hRκ hκ1 f.val
    (circleMeanZeroC2Jet_integral_zero f)
  have harith := lift_constants_arithmetic (E := exteriorSeedConstant α) (K := K) (n := n) hE hK hB hY
    (norm_nonneg f) hR.le hR1 (inv_pos.mpr hκ).le hκinv
  have hM : 0 ≤ B * (1 + |Real.log R|) ^ n * ‖f‖ := by positivity
  have hKc : 0 ≤ K * (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ ^ 4 * R * ‖f.val‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (inv_pos.mpr hκ).le 4)) hR.le) (norm_nonneg _)
  have hκκ : filledDoublingScale d t.val * Real.exp (-x1) ≤ κ0 := by
    have h1 : Real.exp (-x1) ≤ κ0 := by rw [hx1d]; exact hkκ'
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)).trans h1
  refine ⟨hRκ, hκκ, harith.1, ?_⟩
  have hparts := halfLift_bound_of_parts hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f hx1 hM hKc hseed le_rfl
    (mul_nonneg hE (norm_nonneg _)) hbounds
  obtain ⟨p1, p2, c, w, hc, hu, hw⟩ := hparts
  exact ⟨p1.mono harith.2, p2.mono harith.2, c, w, hc.trans harith.2, hu, hw.mono harith.2⟩

/-- **Harmonic lifts from a half centre have a polynomially bounded height norm** (lem:lift, doubling, one half cut
as the source). Fix `α`, `δ`, `L ≥ 11`, `C` and `κ₀`. There are `B`, `n` and `R₀ > 0` such that, whenever `0 < d ≤ 1/2`,
`0 < R ≤ R₀` and `1/|d| ≤ C (1 + |log R|)`, the canonical homogeneous lift `E_R f` of every zero-mean `C^{2,α}`
datum `f` has height norm at most `B (1 + |log R|)^n ‖f‖`. The radius `κ` that separates the two scales satisfies
`R < κ ≤ κ₀` and `κ⁻¹ ≤ B (1 + |log R|)^n`; the bound `κ₀ > 0` may be prescribed. No interface is used. -/
theorem halfLift_height_norm {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 11 ≤ L) (hC : 1 ≤ C) {κ0 : ℝ} (hκ0 : 0 < κ0) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1), R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ f : CircleMeanZeroC2Jet α,
      ∃ κ : ℝ, R < κ ∧ κ ≤ κ0 ∧ κ⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val) R κ (filledDoublingT d + L)
          (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hpart := halfLift_height_norm_at hα hα1 hδ hδ1 hL hC hκ0
  obtain ⟨B1, n1, hB1, h⟩ := hpart
  have hpart := h (E := Real.exp 5 * B1) (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hB1) n1
  obtain ⟨B, n, R0, hR0, h⟩ := hpart
  refine ⟨B, n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hcentre hR hR1 hRR hdY f
  have hpart := exists_strip_index hB1 (le_add_of_nonneg_right (abs_nonneg (Real.log R))) n1
  obtain ⟨k, hk1, hk2⟩ := hpart
  exact ⟨_, h hd0 hd t θ0 hcentre hR hR1 hRR hdY f k hk1 hk2⟩


end Steklov.Realization.Analytic
