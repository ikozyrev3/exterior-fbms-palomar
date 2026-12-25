module

public import SteklovLean.Realization.Finite.QuadraticLogPoleJets

@[expose] public section

/-! The quadratic logarithmic estimate in independent native pole coordinates. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem relativePlane_coordinates (q : ArticlePoleCoordinates) :
    polePlaneCoordinates (articlePoleRelativePlaneCLM q) =
      (q.1.1 - q.1.2, q.2.1 - q.2.2) := by
  change ((Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (articlePoleRelativeDisplacement q))).re,
    (Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (articlePoleRelativeDisplacement q))).im) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp [articlePoleRelativeDisplacement]

theorem relativePlane_target_eq (q : ArticlePoleCoordinates)
    (hne : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)) :
    interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
      interiorFlatLogTarget (polePlaneCoordinates (articlePoleRelativePlaneCLM q)).1 0
        (polePlaneCoordinates (articlePoleRelativePlaneCLM q)).2 0 := by
  rw [relativePlane_coordinates, interiorFlatLogTarget_eq_relative]
  have hn := (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne
  have hn' : Complex.exp ((((q.1.1 - q.1.2) : ℝ) : ℂ) +
      ((q.2.1 - q.2.2 : ℝ) : ℂ) * Complex.I) ≠ Complex.exp (0 : ℂ) := by
    have h := relativeComplexPoints_translate_ne 0 (q.1.1 - q.1.2) 0
      (q.2.1 - q.2.2)
    -- Use simultaneous translation of both radii to zero at the source.
    apply (cylinderComplexPoint_ne_iff_native_separation _ _ _).mpr
    exact ((cylinderComplexPoint_ne_iff_native_separation _ _ _).mp hn).imp_left
      (fun hh he => hh (by linarith))
  have ht := interiorFlatLogTarget_translate q.1.2 (q.1.1 - q.1.2) 0
    (q.2.1 - q.2.2) 0 (by simpa using hn')
  simpa using ht

theorem relativePlane_factor_target_eq (q : ArticlePoleCoordinates)
    (hne : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)) :
    poleCoshCosFactor (articlePoleRelativePlaneCLM q) *
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
    poleCoshCosFactor (articlePoleRelativePlaneCLM q) *
      interiorFlatLogTarget
        (polePlaneCoordinates (articlePoleRelativePlaneCLM q)).1 0
        (polePlaneCoordinates (articlePoleRelativePlaneCLM q)).2 0 := by
  rw [relativePlane_target_eq q hne]

/-- The original cosh-minus-cos logarithmic term has the quadratic-log
jet rate in the four independent coordinates, with the linear map norm
recording the change of variables. -/
theorem exists_nativePole_quadratic_log_jet_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ArticlePoleCoordinates,
      0 < ‖articlePoleRelativePlaneCLM q‖ → ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      ‖iteratedFDeriv ℝ n (fun y : ArticlePoleCoordinates =>
        poleCoshCosFactor (articlePoleRelativePlaneCLM y) *
          interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) q‖ ≤
      (C * ‖articlePoleRelativePlaneCLM‖^n) *
        (1 + |Real.log ‖articlePoleRelativePlaneCLM q‖|) *
        ‖articlePoleRelativePlaneCLM q‖^2 / ‖articlePoleRelativePlaneCLM q‖^n := by
  obtain ⟨C, hC, hc⟩ := exists_poleCoshCosFactor_flatTarget_jet_bound n
  refine ⟨C, hC, ?_⟩
  intro q hq hq1 hne
  let L := articlePoleRelativePlaneCLM
  let g : PolePlane → ℝ := fun z => poleCoshCosFactor z *
    interiorFlatLogTarget (polePlaneCoordinates z).1 0 (polePlaneCoordinates z).2 0
  have hg : ContDiffAt ℝ ∞ g (L q) := by
    -- The logarithm is smooth away from the origin in this disk.
    have hEq : g =ᶠ[𝓝 (L q)] (fun y =>
        poleCoshCosFactor y * flatLogNormPole y + poleCoshCosSmoothTarget y) := by
      filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds
        (norm_pos_iff.mp hq), (isOpen_lt continuous_norm continuous_const).mem_nhds
        (hq1.trans_lt (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi))] with y hy hy'
      exact poleCoshCosFactor_flatTarget_decomposition y (norm_pos_iff.mpr hy) hy'
    have hs := poleCoshCosSmoothTarget_contDiffAt (L q)
      (hq1.trans_lt (by linarith [Real.pi_gt_three]))
    have hf : ContDiffAt ℝ ∞
        (fun y : PolePlane => poleCoshCosFactor y * flatLogNormPole y +
          poleCoshCosSmoothTarget y) (L q) :=
      (poleCoshCosFactor_contDiff.contDiffAt.mul
        (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hq) ∞)).add hs
    exact hf.congr_of_eventuallyEq hEq
  have he : (fun y : ArticlePoleCoordinates =>
      poleCoshCosFactor (L y) * interiorFlatLogTarget y.1.1 y.1.2 y.2.1 y.2.2) =ᶠ[𝓝 q]
      (fun y => g (L y)) := by
    have hf : Continuous (fun y : ArticlePoleCoordinates =>
        Complex.exp ((y.1.1 : ℂ) + (y.2.1 : ℂ) * Complex.I)) := by fun_prop
    have hh : Continuous (fun y : ArticlePoleCoordinates =>
        Complex.exp ((y.1.2 : ℂ) + (y.2.2 : ℂ) * Complex.I)) := by fun_prop
    filter_upwards [(isOpen_ne_fun hf hh).mem_nhds hne] with y hy
    exact relativePlane_factor_target_eq y hy
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  have hb := linearPullback_iteratedFDeriv_norm_bound_at L n q hg
  calc
    _ ≤ ‖iteratedFDeriv ℝ n g (L q)‖ * ‖L‖^n := hb
    _ ≤ (C * (1 + |Real.log ‖L q‖|) * ‖L q‖^2 / ‖L q‖^n) * ‖L‖^n :=
      mul_le_mul_of_nonneg_right (hc (L q) hq hq1) (by positivity)
    _ = _ := by dsimp [L]; ring

end SteklovLean.Realization.Finite


