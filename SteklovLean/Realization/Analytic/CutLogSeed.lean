module

public import SteklovLean.Realization.Analytic.PatchC2Full
public import SteklovLean.Realization.Analytic.SheetHeightNorm

@[expose] public section

/-! For the height norm of the monopoles in lem:sheet: a logarithm with a smooth cutoff has the `C^{2,α}` norm `O(ρ⁻³)` at
distance at least `ρ` from its centre. Multiples in the height norm. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_b24627eb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The Euclidean norm on the plane. -/
def planeNorm (z : ℝ × ℝ) : ℝ := ‖(⟨z.1, z.2⟩ : ℂ)‖

theorem abs_snd_le_planeNorm (z : ℝ × ℝ) : |z.2| ≤ planeNorm z := Complex.abs_im_le_norm ⟨z.1, z.2⟩

theorem abs_fst_le_planeNorm (z : ℝ × ℝ) : |z.1| ≤ planeNorm z := Complex.abs_re_le_norm ⟨z.1, z.2⟩

theorem planeNorm_sq (z : ℝ × ℝ) : planeNorm z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  unfold planeNorm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change z.1 * z.1 + z.2 * z.2 = _
  ring

theorem log_planeNorm (z : ℝ × ℝ) : Real.log (z.1 ^ 2 + z.2 ^ 2) / 2 = Real.log (planeNorm z) := by
  rw [← planeNorm_sq, Real.log_pow]
  push_cast
  ring

theorem abs_planeNorm_sub_le (z w : ℝ × ℝ) : |planeNorm z - planeNorm w| ≤ 2 * dist z w := by
  have h := dist_symm_le z w
  rw [dist_eq_norm] at h
  exact (abs_norm_sub_norm_le _ _).trans h

theorem hasCompactSupport_of_planeNorm {χ : ℝ × ℝ → ℝ} {X : ℝ} (h : ∀ z, X < planeNorm z → χ z = 0) : HasCompactSupport χ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) X) fun z hz => h z ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hz
  exact hz.trans_le (max_le (abs_fst_le_planeNorm z) (abs_snd_le_planeNorm z))

theorem isOpen_lt_planeNorm (X : ℝ) : IsOpen {z : ℝ × ℝ | X < planeNorm z} := by
  have h : Continuous planeNorm := (Complex.equivRealProdCLM.symm.continuous).norm
  exact isOpen_lt continuous_const h

/-- **The logarithm with a cutoff, away from its centre.** -/
theorem cutLog_full {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {X : ℝ} (hX : 1 ≤ X)
    (hzero : ∀ z, X < planeNorm z → χ z = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → ∃ J,
      IsPatchJet {z | ρ ≤ planeNorm z} (fun z => χ z * (Real.log (z.1 ^ 2 + z.2 ^ 2) / 2)) J ∧
      IsFullBound α {z | ρ ≤ planeNorm z} J (A * (ρ⁻¹) ^ 3) ∧ ∀ i z, X < planeNorm z → J i z = 0 := by
  obtain ⟨M, hM, hb⟩ := exists_smoothJet_bound hχ (hasCompactSupport_of_planeNorm hzero) hα1
  refine ⟨16 * (M * (8 + 2 * (X + 2))), by positivity, fun {ρ} hρ hρ1 => ?_⟩
  have hi1 : 1 ≤ (ρ⁻¹) ^ 3 := one_le_pow₀ ((one_le_inv₀ hρ).mpr hρ1)
  have hJ0 (i : Fin 6) (z : ℝ × ℝ) (hz : X < planeNorm z) : jetProduct (smoothJet χ) logJet i z = 0 := by
    have h0 (j) : smoothJet χ j z = 0 := smoothJet_zero (by
      filter_upwards [(isOpen_lt_planeNorm X).mem_nhds hz] with w hw using hzero w hw) j
    fin_cases i <;> simp [jetProduct, h0]
  obtain ⟨N, hN⟩ : ∃ N, N = 8 * (M * (8 * (ρ⁻¹) ^ 3 + 2 * (X + 2))) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hNle : 2 * N ≤ 16 * (M * (8 + 2 * (X + 2))) * (ρ⁻¹) ^ 3 := by
    have h1 : 2 * (X + 2) ≤ 2 * (X + 2) * (ρ⁻¹) ^ 3 := le_mul_of_one_le_right (by linarith) hi1
    calc 2 * N = 16 * (M * (8 * (ρ⁻¹) ^ 3 + 2 * (X + 2))) := by rw [hN]; ring
      _ ≤ 16 * (M * (8 * (ρ⁻¹) ^ 3 + 2 * (X + 2) * (ρ⁻¹) ^ 3)) := by gcongr
      _ = _ := by ring
  have hin := (hb {z : ℝ × ℝ | ρ ≤ ‖(⟨z.1, z.2⟩ : ℂ)‖ ∧ ‖(⟨z.1, z.2⟩ : ℂ)‖ ≤ X + 2}).mul
    (logJet_bound hρ hρ1 (by linarith : (1 : ℝ) ≤ X + 2) hα1) hM (by positivity)
  rw [← hN] at hin
  have hv (z : ℝ × ℝ) (hz : ρ ≤ planeNorm z) (i) : |jetProduct (smoothJet χ) logJet i z| ≤ N := by
    rcases le_or_gt (planeNorm z) (X + 2) with h | h
    · exact hin.1 z ⟨hz, h⟩ i
    · rw [hJ0 i z (by linarith), abs_zero]; exact hN0
  refine ⟨_, (smoothJet_isPatchJet hχ _).mul (logJet_isPatchJet fun z hz => ?_), ⟨fun z hz i => (hv z hz i).trans
    (by linarith), fun i z hz w hw => ?_⟩, hJ0⟩
  · rw [← planeNorm_sq]
    exact pow_pos (hρ.trans_le hz) 2
  · have hr : 0 ≤ dist z w ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hNle hr)
    rcases lt_or_ge (dist z w) 1 with h | h
    · have h1 := (abs_le.mp ((abs_planeNorm_sub_le z w).trans (by linarith : 2 * dist z w ≤ 2)))
      have h0 : 0 ≤ N * dist z w ^ (α : ℝ) := mul_nonneg hN0 hr
      rcases le_or_gt (planeNorm z) (X + 2) with hz' | hz'
      · rcases le_or_gt (planeNorm w) (X + 2) with hw' | hw'
        · exact (hin.2 i z ⟨hz, hz'⟩ w ⟨hw, hw'⟩).trans (by linarith)
        · rw [hJ0 i w (by linarith), hJ0 i z (by linarith [h1.1]), sub_zero, abs_zero]
          linarith
      · rw [hJ0 i w (by linarith [h1.2]), hJ0 i z (by linarith), sub_zero, abs_zero]
        linarith
    · calc _ ≤ 2 * N := (abs_sub _ _).trans (by linarith [hv z hz i, hv w hw i])
        _ ≤ _ := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow h α.coe_nonneg)

theorem PatchC2Bound.smul {α : ℝ≥0} {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ} (h : PatchC2Bound α D g M) (b : ℝ) :
    PatchC2Bound α D (fun z => b * g z) (|b| * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  have e {k : ℝ × ℝ → ℝ} {p q : ℝ} {z} (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) D z) :
      HasFDerivWithinAt (fun z => b * k z) (realCoordinateDifferential (b * p) (b * q)) D z :=
    (hk.const_mul b).congr_fderiv (by ext <;> simp [realCoordinateDifferential])
  refine ⟨fun i z => b * G i z, ⟨fun z hz => congrArg (b * ·) (g0 z hz), fun z hz => e (g1 z hz), fun z hz => e (g2 z hz),
    fun z hz => e (g3 z hz)⟩, fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · change |b * G i z| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 z hz i) (abs_nonneg _)
  · change |b * G i z - b * G i w| ≤ _
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 i hi z hz w hw) (abs_nonneg _)

section
variable {ι : Type*} {α : ℝ≥0} {δ a S M M' : ℝ} {τ c Sh κ : ι → ℝ} {u v : ℝ × ℝ → ℝ}

theorem SheetHeightBound.smul (h : SheetHeightBound α δ a τ c Sh κ S u M) (b : ℝ) :
    SheetHeightBound α δ a τ c Sh κ S (fun p => b * u p) (|b| * M) := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  refine ⟨fun j => (h1 j).smul b, h2.smul b, b * l, fun p => b * w p, ?_, fun p hp => ?_, h5.smul b⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  · beta_reduce
    rw [h4 p hp]
    ring

theorem SheetHeightBound.sub (h : SheetHeightBound α δ a τ c Sh κ S u M) (h' : SheetHeightBound α δ a τ c Sh κ S v M') :
    SheetHeightBound α δ a τ c Sh κ S (fun p => u p - v p) (M + M') := by
  have h1 := h.add (h'.smul (-1))
  rw [abs_neg, abs_one, one_mul] at h1
  have e : (fun p => u p + -1 * v p) = fun p => u p - v p := by funext p; ring
  rwa [e] at h1

end

/-- An affine function of the first variable. -/
theorem patchC2Bound_affine {α : ℝ≥0} {D : Set (ℝ × ℝ)} {b Λ : ℝ} (hΛ : 0 ≤ Λ) (hD : ∀ z ∈ D, |z.1| ≤ Λ) :
    PatchC2Bound α D (fun z => b - z.1) (|b| + Λ + 1) := by
  have hb := abs_nonneg b
  have h0 (x : ℝ) (z : ℝ × ℝ) : HasFDerivWithinAt (fun _ : ℝ × ℝ => x) (realCoordinateDifferential 0 0) D z :=
    (hasFDerivWithinAt_const x z D).congr_fderiv (by ext <;> simp [realCoordinateDifferential])
  refine ⟨![fun z => b - z.1, fun _ => -1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0],
    ⟨fun _ _ => rfl, fun z _ => ?_, fun z _ => h0 _ z, fun z _ => h0 _ z⟩, fun z hz i => ?_, fun i hi z _ w _ => ?_⟩
  · refine ((hasFDerivAt_fst.const_sub b).congr_fderiv ?_).hasFDerivWithinAt
    ext <;> simp [realCoordinateDifferential]
  · fin_cases i
    · exact (abs_sub _ _).trans (by linarith [hD z hz])
    · change |(-1 : ℝ)| ≤ _
      rw [abs_neg, abs_one]; linarith
    all_goals
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]; linarith
  · have hr : 0 ≤ (|b| + Λ + 1) * dist z w ^ (α : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg dist_nonneg _)
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals
      change |(0 : ℝ) - 0| ≤ _
      rwa [sub_zero, abs_zero]

end Steklov.Realization.Analytic
