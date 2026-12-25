module

public import SteklovLean.Realization.Analytic.FullExteriorLinearSourceExtension
public import SteklovLean.Realization.Analytic.HalfBoundaryResidualCLM
public import SteklovLean.Realization.Analytic.HoleResidualFiniteAnnularMass

@[expose] public section

/-! For lem:lift, full centres: the residual of the explicit main part, extended into the hole, as a bounded linear map
of the boundary data. The centre is interior: the disk `‖z‖ < 4` in its conformal coordinate lies in the sheet,
`4 ≤ k (t - a)`. The specification is the same as for half centres (`halfBoundaryResidualSourceSpec` is stated for
any centre). -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_f436bae2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Projection of the exterior of the disk to its part in the half-plane `re z ≥ -c`. -/
def halfPlaneClamp (c : ℝ) (z : ℂ) : ℂ := ⟨max (-c) z.re, z.im⟩

theorem halfPlaneClamp_eq {c : ℝ} {z : ℂ} (h : -c ≤ z.re) : halfPlaneClamp c z = z :=
  Complex.ext (max_eq_right h) rfl

theorem halfPlaneClamp_dist_le (c : ℝ) (z w : ℂ) : dist (halfPlaneClamp c z) (halfPlaneClamp c w) ≤ dist z w := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
  rw [← sq_abs, ← sq_abs (z.re - w.re)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem halfPlaneClamp_far {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (h : z.re < -c) : c ≤ ‖halfPlaneClamp c z‖ := by
  have h1 := Complex.abs_re_le_norm (halfPlaneClamp c z)
  change |max (-c) z.re| ≤ _ at h1
  rwa [max_eq_left h.le, abs_neg, abs_of_nonneg hc] at h1

/-- A function that vanishes for `‖z‖ ≥ 2` has the same scaled norm bound on the whole exterior as on its part in the
half-plane `re z ≥ -c`, `c ≥ 4`. -/
theorem scaledNorm_exterior_le_of_halfPlane {c R M : ℝ} {α : ℝ≥0} (hc : 4 ≤ c) (hR : 0 < R) (hR1 : R ≤ 1)
    {Ω : Set ℂ} (hΩ : ∀ z, z ∈ Ω ↔ -c ≤ z.re) (g : Source ℂ α) (hg : ∀ z : ℂ, 2 ≤ ‖z‖ → values g z = 0)
    (h : sourceScaledHolderNorm R (sourceRestriction {z : ℂ | z ∈ Ω ∧ R ≤ ‖z‖} g) ≤ M) :
    sourceScaledHolderNorm R (sourceRestriction (fullClosedExterior R) g) ≤ M := by
  let D := {z : ℂ | z ∈ Ω ∧ R ≤ ‖z‖}
  have hmem (z : fullClosedExterior R) : halfPlaneClamp c z.val ∈ D := by
    refine ⟨(hΩ _).mpr (le_max_left _ _), ?_⟩
    by_cases h : -c ≤ z.val.re
    · rw [halfPlaneClamp_eq h]; exact z.property
    · exact le_trans (by linarith) (halfPlaneClamp_far (by linarith) (not_le.mp h))
  have hL : LipschitzWith 1 (halfPlaneClamp c) := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul]; exact halfPlaneClamp_dist_le c z w
  let φ : C(fullClosedExterior R, D) := ⟨fun z => ⟨halfPlaneClamp c z.val, hmem z⟩,
    Continuous.subtype_mk (hL.continuous.comp continuous_subtype_val) _⟩
  have hφ : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul]; exact halfPlaneClamp_dist_le c z.val w.val
  have heφ : sourceRestriction (fullClosedExterior R) g = lipschitzSourcePullback φ hφ (sourceRestriction D g) := by
    refine source_ext fun z => ?_
    change values g z.val = values g (halfPlaneClamp c z.val)
    by_cases h : -c ≤ z.val.re
    · rw [halfPlaneClamp_eq h]
    · have h' := not_le.mp h
      have h1 := Complex.abs_re_le_norm z.val
      rw [abs_of_neg (by linarith)] at h1
      rw [hg z.val (by linarith), hg _ (by linarith [halfPlaneClamp_far (by linarith) h'])]
  rw [heφ]
  exact (lipschitzSourcePullback_scaled_norm_le φ hφ _ hR.le (by simp)).trans h

section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
  (hfar : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1)
  {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)

include hd0 hd in
theorem mem_interior_endDomain (z : ℂ) :
    z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0) ↔
      -(filledDoublingScale d t.val * (t.val - filledDoublingA d)) ≤ z.re := by
  rw [mem_filledDoublingComplexEndDomain_iff (filledDoublingScale_pos hd0 hd t.property)]
  change _ * (filledDoublingA d - t.val) ≤ _ ↔ _
  rw [show filledDoublingScale d t.val * (filledDoublingA d - t.val) =
    -(filledDoublingScale d t.val * (t.val - filledDoublingA d)) by ring]

include hd0 hd hfar in
theorem mem_interior_endDomain_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 4) :
    z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0) := by
  rw [mem_interior_endDomain hd0 hd]
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]

/-- `e` has the values of the residual on the annuli and vanishes for `‖z‖ ≥ 2`. -/
def fullExteriorResidualReadings (f : CircleMeanZeroC2Jet α) (e : Source (fullClosedExterior R) α) : Prop :=
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)
  let q := fullExteriorSourceExtensionCLM hR hα hα1.le e
  (∀ s : Icc R 1, ∀ x : {z : ℂ // z ∈ S ∧ s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val},
    values q x.val = values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2
      hα hα1 f.val (circleMeanZeroC2Jet_integral_zero f))
      (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
  ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0

local notation "P" => fullExteriorResidualReadings hd0 hd t θ0 hR hα hα1
local notation "E" => fullExteriorSourceExtensionCLM hR hα hα1.le

include hfar hR1

/-- The residual of an interior centre extends linearly into the hole with the same constants as before. -/
theorem exists_fullExteriorResidual_readings (f : CircleMeanZeroC2Jet α) :
    ∃ e : Source (fullClosedExterior R) α, P f e ∧
      sourceScaledHolderNorm R e ≤ 5 * (holeGlobalMetricResidualConstant α * R / R ^ 2 * ‖f‖) ∧
      halfBoundaryResidualSourceSpec hd0 hd t θ0 hR hα hα1 f (E e) := by
  have hf := circleMeanZeroC2Jet_integral_zero f
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)
  have hex := exists_holeResidualGlobalCompactSource hd0 hd t θ0 hR hR1 hα hα1 f.val hf
  obtain ⟨g, hg, hgnative, hgzero, hgout, -, -⟩ := hex
  have hg2 (z : ℂ) (hz : 2 ≤ ‖z‖) : values g z = 0 := by
    rcases le_total ‖z‖ 4 with h | h
    · exact hgzero z (mem_interior_endDomain_of_norm_le hd0 hd t θ0 hfar h) hz
    · exact hgout z h
  let e := sourceRestriction (fullClosedExterior R) g
  have hen : sourceScaledHolderNorm R e ≤ 5 * (holeGlobalMetricResidualConstant α * R / R ^ 2 * ‖f‖) :=
    scaledNorm_exterior_le_of_halfPlane hfar hR hR1 (mem_interior_endDomain hd0 hd t θ0) g hg2
      (holeResidual_exterior_scaled_norm_le hd0 hd t θ0 hR hR1 hα hα1 f.val hf g hg hgzero)
  have he (z : ℂ) (hzR : R ≤ ‖z‖) : values (E e) z = values g z :=
    fullExteriorSourceExtension_on_exterior hR hα hα1.le e ⟨z, hzR⟩
  have hzero2 (z : ℂ) (hz : 2 ≤ ‖z‖) : values (E e) z = 0 :=
    (he z (hR1.trans (by linarith))).trans (hg2 z hz)
  have htrace (s : Icc R 1) (x : {z : ℂ // z ∈ S ∧ s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val}) :
      values (E e) x.val = values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2
        hα hα1 f.val hf) (holeAnnularEndInclusion S (hR.trans_le s.property.1) x) :=
    (he x.val (s.property.1.trans x.property.2.1)).trans (hg s x)
  have hsharp : sourceScaledHolderNorm R (E e) ≤ (holeResidualSharpCompactConstant α / R) * ‖f‖ := by
    refine ((scaledNorm_fullExteriorSourceExtension_le hR hα hα1.le e).trans
      (mul_le_mul_of_nonneg_left hen (by norm_num : (0 : ℝ) ≤ 4))).trans ?_
    unfold holeResidualSharpCompactConstant
    exact half_linear_extension_sharp_scalar (holeGlobalMetricResidualConstant_nonneg hα) hR (norm_nonneg f)
      (le_max_left _ _)
  refine ⟨e, ⟨htrace, hzero2⟩, hen, htrace, fun z hz hzR => (he z hzR.le).trans (hgnative z hz hzR),
    fun z _ hz => hzero2 z hz, fun z hz => hzero2 z (by linarith), ?_, hsharp,
    fun z => (abs_values_le_sourceScaledHolderNorm hR.le _ z).trans hsharp,
    fun s => holeResidual_annular_scaled_norm_le hd0 hd t θ0 hR s.property.1 s.property.2 hα hα1 f.val hf _ (htrace s),
    hzero2⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => hzero2 z ?_
  exact le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz)

theorem fullExteriorResidual_readings_unique (f : CircleMeanZeroC2Jet α)
    (e1 e2 : Source (fullClosedExterior R) α) (h1 : P f e1) (h2 : P f e2) : e1 = e2 := by
  apply source_ext
  intro z
  rw [← fullExteriorSourceExtension_on_exterior hR hα hα1.le e1 z,
    ← fullExteriorSourceExtension_on_exterior hR hα hα1.le e2 z]
  by_cases hz2 : 2 ≤ ‖z.val‖
  · exact (h1.2 z.val hz2).trans (h2.2 z.val hz2).symm
  · have hzS := mem_interior_endDomain_of_norm_le hd0 hd t θ0 hfar (z := z.val) (by linarith [lt_of_not_ge hz2])
    let s : Icc R 1 := ⟨max R (‖z.val‖ / 2), le_max_left _ _, max_le hR1 (by linarith [lt_of_not_ge hz2])⟩
    have hslo : s.val ≤ ‖z.val‖ := max_le z.property (by linarith [norm_nonneg z.val])
    have hshi : ‖z.val‖ ≤ 2 * s.val := by
      have hm := le_max_right R (‖z.val‖ / 2)
      change ‖z.val‖ ≤ 2 * max R (‖z.val‖ / 2)
      linarith
    exact (h1.1 s ⟨z.val, hzS, hslo, hshi⟩).trans (h2.1 s ⟨z.val, hzS, hslo, hshi⟩).symm

omit hfar hR1 in
theorem fullExteriorResidualReadings_add (f g : CircleMeanZeroC2Jet α)
    (e1 e2 : Source (fullClosedExterior R) α) (h1 : P f e1) (h2 : P g e2) : P (f + g) (e1 + e2) := by
  constructor
  · intro s x
    have hlin := congrArg (fun q : Source (HolePhysicalAnnulus s.val) α =>
      values q (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
      (holeGlobalUnnormalizedResidualSource_add hd0 hd t hR s.property.1 s.property.2 hα hα1 f.val g.val
        (circleMeanZeroC2Jet_integral_zero f) (circleMeanZeroC2Jet_integral_zero g)
        (circleMeanZeroC2Jet_integral_zero (f + g)))
    calc
      _ = values (E e1) x.val + values (E e2) x.val := by rw [(E).map_add]; rfl
      _ = _ := congrArg₂ (fun a b : ℝ => a + b) (h1.1 s x) (h2.1 s x)
      _ = _ := hlin.symm
  · intro z hz
    calc
      _ = values (E e1) z + values (E e2) z := by rw [(E).map_add]; rfl
      _ = 0 + 0 := congrArg₂ (fun a b : ℝ => a + b) (h1.2 z hz) (h2.2 z hz)
      _ = 0 := by ring

omit hfar hR1 in
theorem fullExteriorResidualReadings_smul (a : ℝ) (f : CircleMeanZeroC2Jet α)
    (e : Source (fullClosedExterior R) α) (he : P f e) : P (a • f) (a • e) := by
  constructor
  · intro s x
    have hlin := congrArg (fun q : Source (HolePhysicalAnnulus s.val) α =>
      values q (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x))
      (holeGlobalUnnormalizedResidualSource_smul hd0 hd t hR s.property.1 s.property.2 hα hα1 a f.val
        (circleMeanZeroC2Jet_integral_zero f) (circleMeanZeroC2Jet_integral_zero (a • f)))
    calc
      _ = a * values (E e) x.val := by rw [(E).map_smul]; rfl
      _ = _ := congrArg (fun v : ℝ => a * v) (he.1 s x)
      _ = _ := hlin.symm
  · intro z hz
    calc
      _ = a * values (E e) z := by rw [(E).map_smul]; rfl
      _ = a * 0 := congrArg (fun v : ℝ => a * v) (he.2 z hz)
      _ = 0 := by ring

/-- The canonical exterior residual of a full centre. -/
def fullBoundaryExteriorResidual (f : CircleMeanZeroC2Jet α) : Source (fullClosedExterior R) α :=
  (exists_fullExteriorResidual_readings hd0 hd t θ0 hfar hR hR1 hα hα1 f).choose

local notation "e₀" => fullBoundaryExteriorResidual hd0 hd t θ0 hfar hR hR1 hα hα1

theorem fullBoundaryExteriorResidual_spec (f : CircleMeanZeroC2Jet α) :
    P f (e₀ f) ∧ sourceScaledHolderNorm R (e₀ f) ≤ 5 * (holeGlobalMetricResidualConstant α * R / R ^ 2 * ‖f‖) ∧
      halfBoundaryResidualSourceSpec hd0 hd t θ0 hR hα hα1 f (E (e₀ f)) :=
  (exists_fullExteriorResidual_readings hd0 hd t θ0 hfar hR hR1 hα hα1 f).choose_spec

theorem fullBoundaryExteriorResidual_norm_le (f : CircleMeanZeroC2Jet α) :
    ‖e₀ f‖ ≤ ((5 * (holeGlobalMetricResidualConstant α * R / R ^ 2)) / R ^ (α : ℝ)) * ‖f‖ := by
  have h := norm_source_le_of_scaled_bound hR le_rfl hR1 (e₀ f)
    (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 f).2.1
  exact h.trans_eq (by ring)

def fullBoundaryExteriorResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] Source (fullClosedExterior R) α :=
  LinearMap.mkContinuous
    { toFun := e₀
      map_add' := fun f g => fullExteriorResidual_readings_unique hd0 hd t θ0 hfar hR hR1 hα hα1 (f + g) _ _
        (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 (f + g)).1
        (fullExteriorResidualReadings_add hd0 hd t θ0 hR hα hα1 f g _ _
          (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 f).1
          (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 g).1)
      map_smul' := fun a f => fullExteriorResidual_readings_unique hd0 hd t θ0 hfar hR hR1 hα hα1 (a • f) _ _
        (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 (a • f)).1
        (fullExteriorResidualReadings_smul hd0 hd t θ0 hR hα hα1 a f _
          (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 f).1) }
    ((5 * (holeGlobalMetricResidualConstant α * R / R ^ 2)) / R ^ (α : ℝ))
    (fullBoundaryExteriorResidual_norm_le hd0 hd t θ0 hfar hR hR1 hα hα1)

/-- **The residual of a full centre, extended into the hole, as a bounded linear map of the data.** -/
def fullBoundaryResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] Source ℂ α :=
  (E).comp (fullBoundaryExteriorResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1)

theorem fullBoundaryResidualCLM_spec (f : CircleMeanZeroC2Jet α) :
    halfBoundaryResidualSourceSpec hd0 hd t θ0 hR hα hα1 f
      (fullBoundaryResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f) :=
  (fullBoundaryExteriorResidual_spec hd0 hd t θ0 hfar hR hR1 hα hα1 f).2.2

end


end Steklov.Realization.Analytic
