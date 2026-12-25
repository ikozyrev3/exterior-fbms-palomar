module

public import SteklovLean.Realization.Analytic.FullCorrectionHeightNorm

@[expose] public section

/-! For lem:lift, doubling, one full cut as the source: the canonical homogeneous lift from a full centre `(t₁, θ₀)`
with `4 ≤ k(t₁)(t₁ - a)`, and the polynomial bound of its height norm on the sheet with this hole. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_50b05fe2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The correction as a function on the half-plane. -/
def fullCorrectionValue (f : CircleMeanZeroC2Jet α) : ℝ × ℝ → ℝ :=
  let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2

/-- **The canonical homogeneous lift from a full centre**: the periodized main part minus the correction. -/
def fullBoundaryLiftValue (f : CircleMeanZeroC2Jet α) : ℝ × ℝ → ℝ :=
  let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f.val z.1 z.2

theorem fullBoundaryLiftValue_eq (f : CircleMeanZeroC2Jet α) (p : ℝ × ℝ) :
    fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f p =
      filledPhysicalPeriodizedSeed t θ0 R f.val p -
        fullCorrectionValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f p := rfl

/-- The lift solves the homogeneous conjugated Jacobi equation outside the hole and its periodic images. -/
theorem fullBoundaryLiftValue_homogeneous (f : CircleMeanZeroC2Jet α)
    (s : Ici (filledDoublingA d)) (θ : ℝ) (hs : filledDoublingA d<s.val)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t.val*(s.val-t.val),
      filledDoublingScale d t.val*(θ-θ0)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*filledDoublingScale d t.val) : ℝ) : ℂ)*Complex.I‖) :
    ContDiffAt ℝ 2 (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) (s.val,θ) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
      (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) (s.val,θ)=0 := by
  let q := fullBoundaryCompactResidualCLM hd0 hd t θ0 hfull hR hR1 hα hα1 f
  have hnative : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0),
      R<‖z‖ → values q.val z=holeGlobalResidualPointValue hd0.le hd t θ0 R f.val z :=
    (fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfull hR hR1 hα hα1 f).2.1
  obtain ⟨hseed,hJseed⟩ := filledPhysicalPeriodizedSeed_native_residual hd0.le hd t s θ0 θ hR
    f.val q.val q.property hnative hout
  have hC := contDiffAt_filledNativeOmegaCorrection hd0.le hd hα1.le hδ.le hδ1.le
    (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).1 (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).2 (s.val,θ) hs
  have hP := (fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).1
  have hJ := filledNativeOmegaCorrection_native hd0.le hd hα1.le hδ.le hδ1.le
    (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).1 (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).2 (filledPhysicalPeriodizedForcing t θ0 q.val) hP (s.val,θ) hs
  have hr : halfLineRetraction (filledDoublingA d) s.val=s := Subtype.ext (halfLineRetraction_eq s.property)
  rw [hr] at hJ
  exact ⟨hseed.sub hC,nativeGlobalJacobi_sub_homogeneous hd0.le hd (s.val,θ)
    hseed hC (hJseed.trans hJ.symm)⟩

theorem fullCorrectionValue_eq (f : CircleMeanZeroC2Jet α) (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) :
    values ((fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).val 0)
      (cylinderPoint (filledDoublingA d) p) =
      fullCorrectionValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f p :=
  filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le _ _ p hp

/-- The annulus `R ≤ r ≤ κ` around a full centre in log-polar coordinates `z = (x, φ)`, `r = k e^{-x}`. -/
def fullLiftAnnulus (k R κ : ℝ) : Set (ℝ × ℝ) := {z | R ≤ k * Real.exp (-z.1) ∧ k * Real.exp (-z.1) ≤ κ}

/-- The part `a ≤ t ≤ S` of the sheet at distance at least `κ` (in the conformal coordinate of scale `k`) from the
centre `(t₁, θ₀)` and its images. -/
def fullLiftCompact (a t1 θ0 k κ S : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ S ∧ axisAffine (-(k * t1), -(k * θ0)) (k, k) p ∈ exteriorImages (2 * Real.pi * k) κ}

/-- **The height norm on the sheet with one full hole is at most `M`**: the `C^{2,α}` norm in log-polar coordinates
on the annulus `R ≤ r ≤ κ`; the `C^{2,α}` norm in the coordinates `(t, θ)` on the rest of `a ≤ t ≤ S`; and on the end
`t ≥ S` the limit together with the `C^{2,α}` norm of `e^{δt}(u - u_∞)`. -/
def FullLiftHeightBound (α : ℝ≥0) (δ a t1 θ0 k R κ S : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  PatchC2Bound α (fullLiftAnnulus k R κ) (fun z => u (centrePolar t1 θ0 z)) M ∧
  PatchC2Bound α (fullLiftCompact a t1 θ0 k κ S) u M ∧
  ∃ (c : ℝ) (w : ℝ × ℝ → ℝ), |c| ≤ M ∧ (∀ p : ℝ × ℝ, S ≤ p.1 → u p = c + Real.exp (-δ * p.1) * w p) ∧
    PatchC2Bound α {p | S ≤ p.1} w M

/-- **The correction on the annulus.** -/
theorem full_correction_annulus_bound (f : CircleMeanZeroC2Jet α) {x1 M : ℝ}
    (hx1 : Real.log (centreScale d t.val) ≤ x1) (hM : 0 ≤ M)
    (h : fullCorrectionAnnulusBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f x1 M) :
    PatchC2Bound α (fullLiftAnnulus (filledDoublingScale d t.val) R (filledDoublingScale d t.val * Real.exp (-x1)))
      (fun z => fullCorrectionValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (centrePolar t.val θ0 z)) (2 * M) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have ha0 := log_centreScale_nonneg d t.val
  have hz1 (z : ℝ × ℝ) (hz : z ∈ fullLiftAnnulus (filledDoublingScale d t.val) R
      (filledDoublingScale d t.val * Real.exp (-x1))) : x1 ≤ z.1 := by
    have h1 := Real.exp_le_exp.mp (le_of_mul_le_mul_left hz.2 hk)
    linarith
  refine (patchC2Bound_of_unitSize _ h (fun z hz => ⟨hx1.trans (hz1 z hz), hz1 z hz⟩) hM).congr fun z hz => ?_
  have hz0 : Real.log (centreScale d t.val) ≤ z.1 := hx1.trans (hz1 z hz)
  have hp : cylinderPoint (Real.log (centreScale d t.val)) z =
      ((⟨z.1, hz0⟩ : Ici (Real.log (centreScale d t.val))), (z.2 : AddCircle (2 * Real.pi))) :=
    Prod.ext (Subtype.ext (halfLineRetraction_eq hz0)) rfl
  have hc : filledDoublingA d ≤ (centrePolar t.val θ0 z).1 := by
    change filledDoublingA d ≤ t.val + Real.exp (-z.1) * Real.cos z.2
    have h1 : filledDoublingScale d t.val * Real.exp (-z.1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le).trans (scale_mul_exp_centreScale d t.val)
    have h2 : Real.exp (-z.1) ≤ t.val - filledDoublingA d := le_of_mul_le_mul_left (h1.trans (by linarith)) hk
    nlinarith [Real.neg_one_le_cos z.2, Real.exp_pos (-z.1)]
  rw [hp, ← fullCorrectionValue_eq hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f _ hc]
  refine (((reflectedDiskJet hα (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
    (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) t.val θ0
      (Real.log (centreScale d t.val))).coordinates_real ha0 hα1.le ⟨z.1, hz0⟩ z.2).1).trans ?_
  refine (filledNeumannReflectedCoordinates_restrict hα _
    (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) 0
    ⟨(centrePolar t.val θ0 z).1, hc⟩ _).trans ?_
  refine congrArg _ (Prod.ext (Subtype.ext (halfLineRetraction_eq hc).symm) rfl)

/-- Distance to the centre in the cylinder against the distance to all images. -/
theorem full_compact_dist_lower {a θ0 k S x1 : ℝ} (hk : 0 < k) (t : Ici a) {p : ℝ × ℝ}
    (hp : p ∈ fullLiftCompact a t.val θ0 k (k * Real.exp (-x1)) S) :
    4 * (Real.exp (-x1) / 6) ≤ dist (cylinderPoint a p) (t, (θ0 : AddCircle (2 * Real.pi))) := by
  by_contra! hlt
  have he := Real.exp_pos (-x1)
  obtain ⟨h, hh, hd⟩ := exists_circle_difference_lift (p.2 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))
  rw [Prod.dist_eq, max_lt_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have hpa : a ≤ p.1 := hp.1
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

/-- **The correction on the compact part.** -/
theorem full_correction_compact_bound (f : CircleMeanZeroC2Jet α) {k x1 M : ℝ} (hk : 0 < k)
    (h : fullCorrectionCompactBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f x1 M) :
    PatchC2Bound α (fullLiftCompact (filledDoublingA d) t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L))
      (fullCorrectionValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) M := by
  have h1 := h 1 zero_le_one
  rw [max_self, one_pow, one_mul] at h1
  have ha (p : ℝ × ℝ) (hp : p ∈ fullLiftCompact (filledDoublingA d) t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L)) :
      filledDoublingA d ≤ p.1 := hp.1
  have hD (p : ℝ × ℝ) (hp : p ∈ fullLiftCompact (filledDoublingA d) t.val θ0 k (k * Real.exp (-x1)) (filledDoublingT d + L)) :
      filledDoublingA d ≤ p.1 ∧ cylinderPoint (filledDoublingA d) p ∈ {p : FilledCylinder (filledDoublingA d) |
        p.1.val ≤ filledDoublingT d + L ∧
          4 * (Real.exp (-x1) / 6) ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))} := by
    refine ⟨ha p hp, ?_, full_compact_dist_lower hk t hp⟩
    change (halfLineRetraction (filledDoublingA d) p.1).val ≤ _
    rw [halfLineRetraction_eq (ha p hp)]; exact hp.2.1
  exact (patchC2Bound_of_scaledNorm _ hD h1).congr
    fun p hp => fullCorrectionValue_eq hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f p (ha p hp)

/-- **The correction on the end** `t ≥ S`, `S ≥ t₁ + 11`. -/
theorem full_correction_end_bound (f : CircleMeanZeroC2Jet α) {M S : ℝ} (hS : t.val + 11 ≤ S)
    (h : fullCorrectionEndBound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f M) :
    ∃ (c : ℝ) (w : ℝ × ℝ → ℝ), |c| ≤ M ∧ (∀ p : ℝ × ℝ, S ≤ p.1 →
      fullCorrectionValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f p = c + Real.exp (-δ * p.1) * w p) ∧
      PatchC2Bound α {p | S ≤ p.1} w M := by
  obtain ⟨h1, h2⟩ := h
  have ha : filledDoublingA d ≤ t.val := t.property
  refine ⟨_, _, h1, fun p hp => omegaCorrection_end_value hd0 hd hα1.le hδ.le hδ1.le _ _ p (by linarith), ?_⟩
  refine patchC2Bound_of_jet _ (T := {p | t.val + 8 + 2 < p.1.val}) (fun p hp => ?_) ((abs_nonneg _).trans h1)
    (fun p hp i => (abs_values_le_norm (sourceRestriction _ (_ : FilledCylinderSource _ α)) ⟨p, hp⟩).trans (h2 i))
    (fun i _ p hp q hq => (values_holder_bound (sourceRestriction _ (_ : FilledCylinderSource _ α)) ⟨p, hp⟩
      ⟨q, hq⟩).trans (mul_le_mul_of_nonneg_right (h2 i) (Real.rpow_nonneg dist_nonneg _)))
  have hp' : S ≤ p.1 := hp
  refine ⟨by linarith, ?_⟩
  change t.val + 8 + 2 < (halfLineRetraction (filledDoublingA d) p.1).val
  rw [halfLineRetraction_eq (by linarith)]; linarith

end

variable {α : ℝ≥0} {d R κ : ℝ}

/-- **The main part on the annulus.** -/
theorem full_seed_annulus_bound (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hκ : κ ≤ 1) (f : CircleC2Jet α) :
    PatchC2Bound α (fullLiftAnnulus (filledDoublingScale d t.val) R κ)
      (fun z => filledPhysicalPeriodizedSeed t θ0 R f (centrePolar t.val θ0 z)) (exteriorSeedConstant α * ‖f‖) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  obtain ⟨W, hW, hv⟩ := exists_exteriorSeedJet hα hα1 hR f
  have h1 := patchC2Bound_of_norm (D := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) W (fun z hz => hz.1) hW
  have hσ (z : ℝ × ℝ) (hz : z ∈ fullLiftAnnulus (filledDoublingScale d t.val) R κ) :
      0 ≤ Real.log (filledDoublingScale d t.val / R) + -1 * z.1 := by
    have h2 := Real.log_le_log hR hz.1
    rw [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [Real.log_div hk.ne' hR.ne']
    linarith
  have h2 := h1.comp_axisAffine hα1.le ((norm_nonneg W).trans hW) (b := (Real.log (filledDoublingScale d t.val / R), 0))
    (h := (-1, 1)) (H := 1) le_rfl (by norm_num) (by norm_num)
    (D' := fullLiftAnnulus (filledDoublingScale d t.val) R κ) (fun z hz => ⟨hσ z hz, mem_univ _⟩)
  rw [one_pow, one_mul] at h2
  refine h2.congr fun z hz => ?_
  rw [seed_centrePolar hd0 hd t θ0 f z (hz.2.trans hκ)]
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
theorem full_seed_compact_bound {S : ℝ} (hα1 : (α : ℝ) < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α) {M : ℝ}
    (hM : 0 ≤ M) (h : PatchC2Bound α (exteriorImages (2 * Real.pi * filledDoublingScale d t.val) κ)
      (holeCartesianPeriodizedValue (2 * Real.pi * filledDoublingScale d t.val) R f) M) :
    PatchC2Bound α (fullLiftCompact (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) κ S)
      (filledPhysicalPeriodizedSeed t θ0 R f) (centreScale d t.val ^ 3 * M) := by
  have hk0 := filledDoublingScale_pos hd0.le hd t.property
  have hk : |filledDoublingScale d t.val| ≤ centreScale d t.val := by
    rw [abs_of_pos hk0]; exact scale_le_centreScale d t.val
  have h2 := h.comp_axisAffine hα1.le hM (b := (-(filledDoublingScale d t.val * t.val),
    -(filledDoublingScale d t.val * θ0))) (h := (filledDoublingScale d t.val, filledDoublingScale d t.val))
    (one_le_centreScale d t.val) hk hk
    (D' := fullLiftCompact (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) κ S) (fun p hp => hp.2.2)
  exact h2.congr fun p _ => (seed_eq_periodized t θ0 f p).symm

/-- The three parts of the lift from those of the main part and of the correction. -/
theorem fullLift_bound_of_parts {δ L W K x1 M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
    (ht : t.val + 11 ≤ filledDoublingT d + L) (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (f : CircleMeanZeroC2Jet α)
    (hx1 : Real.log (centreScale d t.val) ≤ x1) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hseed : PatchC2Bound α (exteriorImages (2 * Real.pi * filledDoublingScale d t.val)
      (filledDoublingScale d t.val * Real.exp (-x1)))
      (holeCartesianPeriodizedValue (2 * Real.pi * filledDoublingScale d t.val) R f.val) K)
    (hW : exteriorSeedConstant α * ‖f.val‖ ≤ W) (hW0 : 0 ≤ W)
    (h : fullCorrectionHeightBounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 L f x1 M M M) :
    FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) R
      (filledDoublingScale d t.val * Real.exp (-x1)) (filledDoublingT d + L)
      (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
      (W + centreScale d t.val ^ 3 * K + 2 * M) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have ha : filledDoublingA d ≤ t.val := t.property
  have hκ : filledDoublingScale d t.val * Real.exp (-x1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le).trans (scale_mul_exp_centreScale d t.val)
  have hκ3 : 0 ≤ centreScale d t.val ^ 3 * K :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_centreScale d t.val)) 3) hK
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have s1 := (full_seed_annulus_bound hα hα1 hd0 hd t θ0 hR hκ f.val).mono hW
    have c1 := full_correction_annulus_bound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f hx1 hM a1
    exact (s1.sub c1).mono (by linarith)
  · have s2 := full_seed_compact_bound (S := filledDoublingT d + L) hα1 hd0 hd t θ0 f.val hK hseed
    have c2 := full_correction_compact_bound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f hk a2
    exact (s2.sub c2).mono (by linarith)
  · obtain ⟨c, w, hc, hu, hw⟩ := full_correction_end_bound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f ht a3
    refine ⟨-c, fun p => 0 - w p, by rw [abs_neg]; linarith, fun p hp => ?_,
      (patchC2Bound_zero.sub hw).mono (by linarith)⟩
    have hz : filledPhysicalPeriodizedSeed t θ0 R f.val p = 0 :=
      filledPhysicalQuotientSeed_zero_far (R := R) hd0.le hd t θ0 f.val
        (⟨p.1, by simp only [mem_Ici]; linarith⟩, (p.2 : AddCircle (2 * Real.pi)))
        (by change t.val + 6 ≤ p.1; linarith)
    rw [fullBoundaryLiftValue_eq, hz, hu p hp]; ring

/-- Final constants. -/
theorem full_lift_constants_arithmetic {E K B Y N R q c : ℝ} {n : ℕ} (hE : 0 ≤ E) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hY : 1 ≤ Y) (hN : 0 ≤ N) (hR : 0 ≤ R) (hR1 : R ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 2 * (B * Y ^ n)) (hc0 : 0 ≤ c)
    (hc : c ≤ B * Y ^ n) :
    q ≤ (E + 16 * K * B ^ 7 + 2 * B) * Y ^ (7 * n) ∧
      E * N + c ^ 3 * (K * q ^ 4 * R * N) + 2 * (B * Y ^ n * N) ≤
        (E + 16 * K * B ^ 7 + 2 * B) * Y ^ (7 * n) * N := by
  have h1 : 1 ≤ Y ^ (7 * n) := one_le_pow₀ hY
  have h2 : Y ^ n ≤ Y ^ (7 * n) := pow_le_pow_right₀ hY (by omega)
  have h3 : B * Y ^ n ≤ B * Y ^ (7 * n) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 0 ≤ E * Y ^ (7 * n) := by positivity
  have h5 : 0 ≤ 16 * K * B ^ 7 * Y ^ (7 * n) := by positivity
  have h6 : E ≤ E * Y ^ (7 * n) := le_mul_of_one_le_right hE h1
  have h7 : c ^ 3 * (K * q ^ 4 * R) ≤ 16 * K * B ^ 7 * Y ^ (7 * n) := by
    calc c ^ 3 * (K * q ^ 4 * R) ≤ (B * Y ^ n) ^ 3 * (K * (2 * (B * Y ^ n)) ^ 4 * 1) := by gcongr
      _ = _ := by ring
  refine ⟨by linarith, ?_⟩
  calc _ = (E + c ^ 3 * (K * q ^ 4 * R) + 2 * (B * Y ^ n)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hN

set_option maxHeartbeats 1000000 in
/-- **The height norm of the lift for every admissible number `k` of excluded strips**, `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`:
the radius is explicit and is the same for all data. -/
theorem fullLift_height_norm_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) {κ0 : ℝ} (hκ0 : 0 < κ0) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1), t.val + 11 ≤ filledDoublingT d + L → R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ),
      B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        R < filledDoublingScale d t.val * stripRadius d t.val k ∧ filledDoublingScale d t.val * stripRadius d t.val k ≤ κ0 ∧
        (filledDoublingScale d t.val * stripRadius d t.val k)⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) R
          (filledDoublingScale d t.val * stripRadius d t.val k) (filledDoublingT d + L)
          (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hcorr := fullCorrection_height_norm_at hα hα1 hδ hδ1 hL hC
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
  refine ⟨exteriorSeedConstant α + 16 * K * B ^ 7 + 2 * B, 7 * n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hfull hR hR1 ht hRR hdY f k hk1 hk2
  have hYn : 1 ≤ (1 + |Real.log R|) ^ n1 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hkκ : κ0⁻¹ ≤ Real.exp (5 * k) := by
    refine le_trans ?_ hk1
    calc κ0⁻¹ ≤ B1 + κ0⁻¹ := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hYn
  have hf := hcorr hd0 hd t θ0 hfull hR hR1 ht hdY f k
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hk1) hk2
  unfold stripRadius
  have hk5 : (0 : ℝ) ≤ 5 * k := by positivity
  have hkκ' : Real.exp (-(5 * (k : ℝ))) ≤ κ0 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hκ0 hkκ
  obtain ⟨x1, hx1d⟩ : ∃ x1 : ℝ, x1 = Real.log (centreScale d t.val) + 5 * (k : ℝ) := ⟨_, rfl⟩
  rw [← hx1d] at hf ⊢
  obtain ⟨hex, hbounds⟩ := hf
  have hx1 : Real.log (centreScale d t.val) ≤ x1 := by linarith
  have hκ1' := one_le_centreScale d t.val
  have hk2 := filledDoublingScale_ge_half hd0.le hd t.property
  have hk : 0 < filledDoublingScale d t.val := by linarith
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hκ : 0 < filledDoublingScale d t.val * Real.exp (-x1) := mul_pos hk (Real.exp_pos _)
  have hκinv : (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ ≤ 2 * (B * (1 + |Real.log R|) ^ n) := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    have h1 : (filledDoublingScale d t.val)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hk (by norm_num)]; linarith
    exact mul_le_mul h1 hex (Real.exp_pos _).le (by norm_num)
  have hκ1 : filledDoublingScale d t.val * Real.exp (-x1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le).trans (scale_mul_exp_centreScale d t.val)
  have hc : centreScale d t.val ≤ B * (1 + |Real.log R|) ^ n := by
    refine le_trans ?_ hex
    rw [← Real.exp_log (by linarith : 0 < centreScale d t.val)]
    exact Real.exp_le_exp.mpr hx1
  have hRκ : R < filledDoublingScale d t.val * Real.exp (-x1) := by
    have h1 : R * (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ < 1 :=
      (mul_le_mul_of_nonneg_left hκinv hR.le).trans_lt (by rw [← mul_assoc 2]; exact hsmall R hR hRR)
    rwa [← div_eq_mul_inv, div_lt_one hκ] at h1
  have hseed := hs (filledDoubling_physical_angular_period_ge_three hd0.le hd t) hR (by linarith) hRκ hκ1 f.val
    (circleMeanZeroC2Jet_integral_zero f)
  have harith := full_lift_constants_arithmetic (E := exteriorSeedConstant α) (K := K) (n := n) hE hK hB hY
    (norm_nonneg f) hR.le hR1 (inv_pos.mpr hκ).le hκinv (by linarith : 0 ≤ centreScale d t.val) hc
  have hM : 0 ≤ B * (1 + |Real.log R|) ^ n * ‖f‖ := by positivity
  have hKc : 0 ≤ K * (filledDoublingScale d t.val * Real.exp (-x1))⁻¹ ^ 4 * R * ‖f.val‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (inv_pos.mpr hκ).le 4)) hR.le) (norm_nonneg _)
  have hκκ : filledDoublingScale d t.val * Real.exp (-x1) ≤ κ0 := by
    have h3 : Real.exp (-x1) ≤ Real.exp (-Real.log (centreScale d t.val)) * κ0 := by
      rw [hx1d, neg_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hkκ' (Real.exp_pos _).le
    calc _ ≤ filledDoublingScale d t.val * (Real.exp (-Real.log (centreScale d t.val)) * κ0) :=
          mul_le_mul_of_nonneg_left h3 hk.le
      _ = filledDoublingScale d t.val * Real.exp (-Real.log (centreScale d t.val)) * κ0 := by ring
      _ ≤ 1 * κ0 := mul_le_mul_of_nonneg_right (scale_mul_exp_centreScale d t.val) hκ0.le
      _ = κ0 := one_mul κ0
  refine ⟨hRκ, hκκ, harith.1, ?_⟩
  have hparts := fullLift_bound_of_parts hd0 hd t θ0 hfull ht hR hR1 hα hα1 hδ hδ1 f hx1 hM hKc hseed le_rfl
    (mul_nonneg hE (norm_nonneg _)) hbounds
  obtain ⟨p1, p2, c, w, hc, hu, hw⟩ := hparts
  exact ⟨p1.mono harith.2, p2.mono harith.2, c, w, hc.trans harith.2, hu, hw.mono harith.2⟩


/-- **Harmonic lifts from a full centre have a polynomially bounded height norm** (lem:lift, doubling, one full cut as
the source). Fix `α`, `δ`, `L ≥ 0`, `C` and `κ₀`. There are `B`, `n` and `R₀ > 0` such that, whenever `d ≠ 0`, `-7/25 ≤ d ≤ 1/2`,
`0 < R ≤ R₀`, `1/|d| ≤ C (1 + |log R|)`, and `(t₁, θ₀)` is a point with `4 ≤ k(t₁)(t₁ - a)` and `t₁ + 11 ≤ T_d + L`, the
canonical homogeneous lift of every zero-mean `C^{2,α}` datum `f` has height norm at most `B (1 + |log R|)^n ‖f‖`. The
radius `κ` separating the two scales satisfies `R < κ ≤ κ₀` and `κ⁻¹ ≤ B (1 + |log R|)^n`. No interface is used. -/
theorem fullLift_height_norm {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 ≤ L) (hC : 1 ≤ C) {κ0 : ℝ} (hκ0 : 0 < κ0) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1), t.val + 11 ≤ filledDoublingT d + L → R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ f : CircleMeanZeroC2Jet α,
      ∃ κ : ℝ, R < κ ∧ κ ≤ κ0 ∧ κ⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        FullLiftHeightBound α δ (filledDoublingA d) t.val θ0 (filledDoublingScale d t.val) R κ (filledDoublingT d + L)
          (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖) := by
  have hpart := fullLift_height_norm_at hα hα1 hδ hδ1 hL hC hκ0
  obtain ⟨B1, n1, hB1, h⟩ := hpart
  have hpart := h (E := Real.exp 5 * B1) (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hB1) n1
  obtain ⟨B, n, R0, hR0, h⟩ := hpart
  refine ⟨B, n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hfull hR hR1 ht hRR hdY f
  have hpart := exists_strip_index hB1 (le_add_of_nonneg_right (abs_nonneg (Real.log R))) n1
  obtain ⟨k, hk1, hk2⟩ := hpart
  exact ⟨_, h hd0 hd t θ0 hfull hR hR1 ht hRR hdY f k hk1 hk2⟩


end Steklov.Realization.Analytic
