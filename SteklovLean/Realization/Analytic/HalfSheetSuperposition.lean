module

public import SteklovLean.Realization.Analytic.HalfSheetAssembly
public import SteklovLean.Realization.Analytic.LiftCornerCondition
public import SteklovLean.Realization.Analytic.LogPoleClosedBoundaryNeumann

@[expose] public section

/-! For lem:sheet, half centres: the monopoles are radially differentiable up to all half cuts, and superpositions of
monopoles and lifts are homogeneous solutions with the Neumann condition outside all holes. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_b3a2288a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The boundary height as a point of the end. -/
def boundaryHeight (d : ℝ) : Ici (filledDoublingA d) := ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (θ0 : ℝ) (hR : 0 < R) (hR1 : R < 1)

/-- The logarithmic field with centre `(a, θ0)`. -/
abbrev boundaryMonopole : ℝ × ℝ → ℝ :=
  logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le

theorem logPoleCorrection_cut_differentiable (θ1 : ℝ) (x : NeckHalfAngle) :
    DifferentiableAt ℝ (fun r => logPoleNativeFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le
      (cutPoint d θ1 r x)) R := by
  have hcos : 0 ≤ circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) := by
    rw [circleFirstCosine_real]
    exact Real.cos_nonneg_of_mem_Icc x.property
  by_cases hz : circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) = 0
  · exact (filledNativeCorrectionRadialTrace_boundary_hasDerivAt hd0.le hd hα1.le hδ.le hδ1.le
      (boundaryHeight d) rfl θ1 (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le).1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le).2 _ hz).differentiableAt
  · have hc : 0 < circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) := lt_of_le_of_ne hcos (Ne.symm hz)
    refine differentiableAt_filledNativeCorrectionRadialTrace hd0.le hd hα1.le hδ.le hδ1.le (boundaryHeight d) θ1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le).1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le).2 _ ?_
    change filledDoublingA d < filledDoublingA d +
      (R * 1 * circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi))) / filledDoublingScale d (filledDoublingA d)
    exact lt_add_of_pos_right _ (div_pos (by positivity) (filledDoublingScale_pos_all hd0.le hd _))

theorem boundaryMonopole_own_cutDifferentiable :
    CutDifferentiable d θ0 R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1) := fun x =>
  (logPolePhysicalPeriodizedSeed_radial_hasDerivWithinAt hd0.le hd (boundaryHeight d) θ0 hR hR1 _).differentiableWithinAt.sub
    (logPoleCorrection_cut_differentiable hd0 hd hα hα1 hδ hδ1 θ0 hR hR1 θ0 x).differentiableWithinAt

theorem boundaryMonopole_other_cutDifferentiable {θ1 gap : ℝ} (hgap0 : 0 < gap)
    (hgap : gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))) (hRg : 8 * R ≤ gap) :
    CutDifferentiable d θ1 R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1) := by
  intro x
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  have hout := outsideHole_near_other_centre (y := (cutPoint d θ1 R x).2) hk hgap0 hgap
    (cut_angle_near (boundaryHeight d) hk hR.le hRg x) (by linarith : 4 * R ≤ gap) (cutPoint d θ1 R x).1
  have hs := (logPolePhysicalPeriodizedSeed_native_residual hd0.le hd hα1.le (boundaryHeight d)
    ⟨(cutPoint d θ1 R x).1, cutPoint_mem (by linarith) hR.le x⟩ θ0 (cutPoint d θ1 R x).2 hR hR1.le
    (cutPoint_mem (by linarith) hR.le x) (fun n => (hout n).le)).1
  have h1 : DifferentiableAt ℝ (fun r => logPolePhysicalPeriodizedSeed (boundaryHeight d) θ0 (cutPoint d θ1 r x)) R :=
    (hs.differentiableAt (by norm_num)).comp R
      ((contDiff_filledPhysicalRadialCurve _ _ _).differentiable (by norm_num)).differentiableAt
  exact (h1.sub (logPoleCorrection_cut_differentiable hd0 hd hα hα1 hδ hδ1 θ0 hR hR1 θ1 x)).differentiableWithinAt

/-- The monopole is a homogeneous solution outside its hole, with the Neumann condition. -/
theorem boundaryMonopole_homogeneous :
    IsHomogeneousLift hd0 hd (filledDoublingA d) θ0 R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1) := by
  refine ⟨fun s θ hs hout => logPoleHomogeneousField_boundaryCentre_native hd0 hd hα hα1 hδ hδ1 (boundaryHeight d)
    ⟨s, hs.le⟩ θ0 θ hR hR1.le rfl hs (fun n => (hout n).le), fun θ hout => ?_⟩
  have hc : 0 < filledDoublingC d := filledDoublingC_pos hd
  have h := logPoleHomogeneousField_physical_neumann_closed hd0 hd hα hα1 hδ hδ1 hR hR1.le θ0 θ (fun n => by
    refine (hout n).le.trans (le_of_eq ?_)
    have he : (⟨filledDoublingScale d (filledDoublingA d) * (filledDoublingA d - filledDoublingA d),
        filledDoublingScale d (filledDoublingA d) * (θ - θ0)⟩ : ℂ) +
        (((n : ℝ) * (2 * Real.pi * filledDoublingScale d (filledDoublingA d)) : ℝ) : ℂ) * Complex.I =
        ((filledDoublingScale d (filledDoublingA d) * (θ + n * (2 * Real.pi) - θ0) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
        ring
    refine (congrArg norm he).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hl : HasDerivAt (fun s : ℝ => filledDoublingC d * (s - filledDoublingA d)) (filledDoublingC d) (filledDoublingA d) := by
    simpa using ((hasDerivAt_id (filledDoublingA d)).sub_const (filledDoublingA d)).const_mul (filledDoublingC d)
  have h' : HasDerivWithinAt (fun s => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le
      (filledDoublingA d + s / filledDoublingC d, θ)) 0 (Ici 0) (filledDoublingC d * (filledDoublingA d - filledDoublingA d)) := by
    rw [sub_self, mul_zero]
    exact h
  have h2 := h'.comp (filledDoublingA d) hl.hasDerivWithinAt
    (fun s (hs : filledDoublingA d ≤ s) => mul_nonneg hc.le (sub_nonneg.mpr hs))
  rw [zero_mul] at h2
  refine h2.congr (fun s _ => ?_) ?_ <;>
  · change _ = logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 hR hR1.le
      (filledDoublingA d + filledDoublingC d * (_ - filledDoublingA d) / filledDoublingC d, θ)
    rw [mul_div_cancel_left₀ _ hc.ne', add_sub_cancel]

end


theorem jacobi_const_mul {d c : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {u : ℝ × ℝ → ℝ} (q : ℝ × ℝ)
    (hu : ContDiffAt ℝ 2 u q) (h0 : filledDoublingNativeGlobalConjugatedJacobi hd0 hd u q = 0) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun p => c * u p) q = 0 := by
  have h1 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd q (contDiffAt_const (c := c) |>.mul hu)
  have h2 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd q hu
  rw [h0, mul_zero] at h2
  have h := (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd q.1)).ne'
  simp only [deriv_const_mul_field] at h1
  refine (mul_eq_zero.mp (h1.trans ?_)).resolve_left h
  linear_combination (-c) * h2


end Steklov.Realization.Analytic
