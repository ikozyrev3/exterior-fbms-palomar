module

public import SteklovLean.Realization.Analytic.NeckActualOperator
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields
public import SteklovLean.Realization.Nonlinear.PatchCurvature

@[expose] public section

/-! **The heights of the fixed spaces are C² functions**, for lem:nonlinear: the functions of a neck height of def:broken, read in the coordinates `(σ, φ)`, are the derivatives of the first one on the open neck. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open SteklovLean.Realization.Finite
set_option autoImplicit false
local instance localInstance_13e90517_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem realCoordinateDifferential_apply (a b : ℝ) (v : ℝ × ℝ) : realCoordinateDifferential a b v = a * v.1 + b * v.2 := by
  simp [realCoordinateDifferential]

/-- A jet of continuous functions on an open set is the jet of a C² function. -/
theorem isJet_contDiffOn {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) (hc : ∀ m, ContinuousOn (u m) D) :
    ContDiffOn ℝ 2 (u 0) D ∧ ∀ p ∈ D, ∀ m, vjet (u 0) p m = u m p := by
  have n1 {p : ℝ × ℝ} (hp : p ∈ D) : {t : ℝ | (t, p.2) ∈ D} ∈ 𝓝 p.1 := (hD.preimage (by fun_prop : Continuous fun t : ℝ => (t, p.2))).mem_nhds hp
  have n2 {p : ℝ × ℝ} (hp : p ∈ D) : {t : ℝ | (p.1, t) ∈ D} ∈ 𝓝 p.2 := (hD.preimage (by fun_prop : Continuous fun t : ℝ => (p.1, t))).mem_nhds hp
  have f0 {p} (hp : p ∈ D) := hasStrictFDerivAt_of_continuous_coordinate_partials hD (hc 1) (hc 2) (fun p hp => (hu.d1 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d2 p hp).hasDerivAt (n2 hp)) hp
  have f1 {p} (hp : p ∈ D) := hasStrictFDerivAt_of_continuous_coordinate_partials hD (hc 3) (hc 4) (fun p hp => (hu.d11 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d12 p hp).hasDerivAt (n2 hp)) hp
  have f2 {p} (hp : p ∈ D) := hasStrictFDerivAt_of_continuous_coordinate_partials hD (hc 4) (hc 5) (fun p hp => (hu.d21 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d22 p hp).hasDerivAt (n2 hp)) hp
  have c {g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g D) (hh : ContinuousOn h D) : ContinuousOn (fun p => realCoordinateDifferential (g p) (h p)) D :=
    (hg.smul continuousOn_const).add (hh.smul continuousOn_const)
  have one {f g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g D) (hh : ContinuousOn h D) (H : ∀ {p}, p ∈ D → HasStrictFDerivAt f (realCoordinateDifferential (g p) (h p)) p) : ContDiffOn ℝ 1 f D := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hD]
    exact ⟨fun p hp => (H hp).hasFDerivAt.differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.mpr ((c hg hh).congr fun p hp => (H hp).hasFDerivAt.fderiv)⟩
  have c1 := one (hc 3) (hc 4) f1
  have c2 := one (hc 4) (hc 5) f2
  have e0 (p) (hp : p ∈ D) : fderiv ℝ (u 0) p = realCoordinateDifferential (u 1 p) (u 2 p) := (f0 hp).hasFDerivAt.fderiv
  refine ⟨?_, fun p hp m => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hD]
    refine ⟨fun p hp => (f0 hp).hasFDerivAt.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((c1.smul contDiffOn_const).add (c2.smul contDiffOn_const)).congr e0
  · have h2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (u 0)) p v w = realCoordinateDifferential (u 3 p) (u 4 p) v * w.1 + realCoordinateDifferential (u 4 p) (u 5 p) v * w.2 := by
      have ee : fderiv ℝ (u 0) =ᶠ[𝓝 p] fun q => realCoordinateDifferential (u 1 q) (u 2 q) := by filter_upwards [hD.mem_nhds hp] with q hq using e0 q hq
      have hh : HasFDerivAt (fun q => realCoordinateDifferential (u 1 q) (u 2 q)) _ p := ((f1 hp).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add ((f2 hp).hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
      rw [ee.fderiv_eq, hh.fderiv]
      simp [mul_comm]
    fin_cases m <;> simp [vjet, e0 p hp, h2, realCoordinateDifferential_apply]

/-- The functions of a neck height are a jet on the open neck. -/
theorem heightJet_isJet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) : IsJet {q | |q.1| < S} (heightJet hS U) := by
  have ra (V : NeckC2HolderAmbient S α) (i j : Fin 6) (H : ∀ (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)),
      HasDerivWithinAt (neckRadialExtension hS (neckC2CoordinateLinear S α i V) θ) (values (neckC2CoordinateLinear S α j V) (t, θ)) (Icc (-S) S) t.val) (p : ℝ × ℝ) (hp : |p.1| < S) :
      HasDerivWithinAt (fun t => values (neckC2CoordinateLinear S α i V) (projIcc (-S) S (by linarith) t, (p.2 : AddCircle (2 * Real.pi))))
        (values (neckC2CoordinateLinear S α j V) (projIcc (-S) S (by linarith) p.1, (p.2 : AddCircle (2 * Real.pi)))) {t | |t| < S} p.1 := by
    have h := H ⟨p.1, (abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩ p.2
    rw [projIcc_of_mem _ ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩]
    exact h.mono fun t ht => ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩
  exact ⟨fun p hp => ra U.val 0 1 (neckC2HolderJet_radial_hasDerivWithinAt U) p hp, fun p _ => (neckC2HolderJet_angular_hasDerivAt U (projIcc (-S) S (by linarith) p.1) p.2).hasDerivWithinAt,
    fun p hp => ra U.val 1 3 (neckC2HolderJet_radial_first_hasDerivWithinAt U) p hp, fun p _ => (neckC2HolderJet_radial_first_angular_hasDerivAt U (projIcc (-S) S (by linarith) p.1) p.2).hasDerivWithinAt,
    fun p hp => ra U.val 2 4 (neckC2HolderJet_angular_first_radial_hasDerivWithinAt U) p hp, fun p _ => (neckC2HolderJet_angular_first_angular_hasDerivAt U (projIcc (-S) S (by linarith) p.1) p.2).hasDerivWithinAt⟩

theorem heightJet_continuous {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (m : Fin 6) : Continuous (heightJet hS U m) :=
  (values (neckC2CoordinateLinear S α m U.val)).continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (continuous_quotient_mk'.comp continuous_snd))

/-- **A neck height is a C² function on the open neck, and its functions are its derivatives.** -/
theorem heightJet_vjet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) :
    ContDiffOn ℝ 2 (heightJet hS U 0) {q | |q.1| < S} ∧ ∀ p : ℝ × ℝ, |p.1| < S → ∀ m, vjet (heightJet hS U 0) p m = heightJet hS U m p :=
  isJet_contDiffOn (isOpen_lt (by fun_prop) continuous_const) (heightJet_isJet hS U) fun m => (heightJet_continuous hS U m).continuousOn


end Steklov.Realization.Nonlinear
