module

public import SteklovLean.Realization.Analytic.FilledC2JetProduct
public import SteklovLean.Realization.Analytic.FilledPoissonCompatibleJet
public import SteklovLean.Realization.Analytic.PeriodizedSeedCutNormal

@[expose] public section

/-! For lem:lift: the explicit main part `v_R` (exterior Poisson extension times the radial cutoff) in the
logarithmic coordinate `σ = log (r/R)`. It is a `C^{2,α}` jet on the whole half-cylinder `σ ≥ 0`, with norm at
most `C(α) ‖f‖`, uniformly in `R`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_58098e69_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `χ(R e^σ)` and its first three `σ`-derivatives. -/
def logCutoffField (R : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun s => filledRadialCutoffDerivative 0 (R * Real.exp s),
    fun s => R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s),
    fun s => R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
      (R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s),
    fun s => R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
      3 * ((R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s)) +
      (R * Real.exp s) ^ 3 * filledRadialCutoffDerivative 3 (R * Real.exp s)]

/-- A bound for all four functions, independent of `R`. -/
def logCutoffConstant : ℝ :=
  filledRadialCutoffBound 0 + 2 * filledRadialCutoffBound 1 + 12 * filledRadialCutoffBound 2 +
    8 * filledRadialCutoffBound 3

theorem logCutoffConstant_nonneg : 0 ≤ logCutoffConstant := by
  have h0 := filledRadialCutoffBound_nonneg 0
  have h1 := filledRadialCutoffBound_nonneg 1
  have h2 := filledRadialCutoffBound_nonneg 2
  have h3 := filledRadialCutoffBound_nonneg 3
  unfold logCutoffConstant; positivity

theorem pow_mul_cutoff_le {r : ℝ} (hr : 0 ≤ r) (m n : ℕ) :
    |r ^ m * filledRadialCutoffDerivative n r| ≤ 2 ^ m * filledRadialCutoffBound n := by
  have hb := filledRadialCutoffBound_nonneg n
  rcases le_or_gt r 2 with h | h
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hr m)]
    exact mul_le_mul (pow_le_pow_left₀ hr h m) (abs_filledRadialCutoffDerivative_le n r) (abs_nonneg _)
      (by positivity)
  · rw [filledRadialCutoffDerivative_zero_outside (by rw [abs_of_nonneg hr]; linarith), mul_zero, abs_zero]
    positivity

theorem abs_logCutoffField_le {R : ℝ} (hR : 0 ≤ R) (n : Fin 4) (s : ℝ) :
    |logCutoffField R n s| ≤ logCutoffConstant := by
  have hr : 0 ≤ R * Real.exp s := mul_nonneg hR (Real.exp_pos s).le
  have h0 := pow_mul_cutoff_le hr 0 0
  have h1 := pow_mul_cutoff_le hr 1 1
  have h2 := pow_mul_cutoff_le hr 2 2
  have h3 := pow_mul_cutoff_le hr 3 3
  have b0 := filledRadialCutoffBound_nonneg 0
  have b1 := filledRadialCutoffBound_nonneg 1
  have b2 := filledRadialCutoffBound_nonneg 2
  have b3 := filledRadialCutoffBound_nonneg 3
  rw [pow_zero, pow_zero, one_mul, one_mul, abs_le] at h0
  rw [pow_one, pow_one, abs_le] at h1
  rw [abs_le] at h2 h3
  obtain ⟨l0, u0⟩ := h0
  obtain ⟨l1, u1⟩ := h1
  obtain ⟨l2, u2⟩ := h2
  obtain ⟨l3, u3⟩ := h3
  unfold logCutoffConstant
  rw [abs_le]
  fin_cases n
  · change _ ≤ filledRadialCutoffDerivative 0 (R * Real.exp s) ∧ filledRadialCutoffDerivative 0 (R * Real.exp s) ≤ _
    constructor <;> linarith
  · change _ ≤ R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) ∧
      R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) ≤ _
    constructor <;> linarith
  · change _ ≤ R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
        (R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s) ∧
      R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
        (R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s) ≤ _
    constructor <;> linarith
  · change _ ≤ R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
        3 * ((R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s)) +
        (R * Real.exp s) ^ 3 * filledRadialCutoffDerivative 3 (R * Real.exp s) ∧
      R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
        3 * ((R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s)) +
        (R * Real.exp s) ^ 3 * filledRadialCutoffDerivative 3 (R * Real.exp s) ≤ _
    constructor <;> linarith

theorem hasDerivAt_logCutoffField (R : ℝ) (n : Fin 3) (s : ℝ) :
    HasDerivAt (logCutoffField R n.castSucc) (logCutoffField R n.succ s) s := by
  have hr : HasDerivAt (fun s => R * Real.exp s) (R * Real.exp s) s := (Real.hasDerivAt_exp s).const_mul R
  have hc (m : ℕ) : HasDerivAt (fun s => filledRadialCutoffDerivative m (R * Real.exp s))
      (filledRadialCutoffDerivative (m + 1) (R * Real.exp s) * (R * Real.exp s)) s :=
    (filledRadialCutoffDerivative_hasDerivAt m (R * Real.exp s)).comp s hr
  fin_cases n
  · exact (hc 0).congr_deriv (mul_comm _ _)
  · refine (hr.mul (hc 1)).congr_deriv ?_
    change _ = R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
      (R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s)
    ring
  · refine ((hr.mul (hc 1)).add ((hr.pow 2).mul (hc 2))).congr_deriv ?_
    change _ = R * Real.exp s * filledRadialCutoffDerivative 1 (R * Real.exp s) +
      3 * ((R * Real.exp s) ^ 2 * filledRadialCutoffDerivative 2 (R * Real.exp s)) +
      (R * Real.exp s) ^ 3 * filledRadialCutoffDerivative 3 (R * Real.exp s)
    simp only [Pi.pow_apply]
    push_cast
    ring

/-- The cutoff as a jet on the half-cylinder. -/
theorem exists_logCutoffJet {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Ψ : FilledC2HolderJet 0 α, ‖Ψ‖ ≤ 2 * logCutoffConstant ∧
      ∀ p, values (Ψ.val 0) p = filledRadialCutoffDerivative 0 (R * Real.exp p.1.val) := by
  have hC := logCutoffConstant_nonneg
  have hd := hasDerivAt_logCutoffField R
  have hb := abs_logCutoffField_le hR
  have hder (n : Fin 3) (t : ℝ) : HasDerivAt (logCutoffField R n.castSucc)
      (deriv (logCutoffField R n.castSucc) t) t := by
    rw [(hd n t).deriv]; exact hd n t
  let P (n : Fin 3) : FilledCylinderSource 0 α :=
    filledCylinderProfileSource (M := logCutoffConstant) (L := logCutoffConstant) hα1
      (logCutoffField R n.castSucc) (hder n) (fun t _ => hb _ t) hC
      (fun t _ => by rw [(hd n t).deriv]; exact hb _ t)
  have hP (n : Fin 3) : ‖P n‖ ≤ 2 * logCutoffConstant :=
    (norm_filledCylinderProfileSource_le hα1 _ (hder n) hC _ hC _).trans (max_le le_rfl (by linarith))
  refine ⟨filledCylinderRadialC2Jet (P 0) (P 1) (P 2) (logCutoffField R 0) (logCutoffField R 1)
    (logCutoffField R 2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun t _ => (hd 0 t).hasDerivWithinAt) (fun t _ => (hd 1 t).hasDerivWithinAt),
    norm_filledCylinderRadialC2Jet_le _ _ _ _ _ _ _ _ _ _ _ (by linarith) (hP 0) (hP 1) (hP 2), fun p => rfl⟩

/-- The constant in the norm bound of the main part. It depends only on `α`. -/
def exteriorSeedConstant (α : ℝ≥0) : ℝ := 16 * logCutoffConstant * poissonC2HolderConstant α

/-- **The main part of the lift.** The function `v_R` in the coordinates `(σ, φ)`, `r = R e^σ`, is a `C^{2,α}` jet on
the closed half-cylinder `σ ≥ 0`, and its norm is at most `C(α) ‖f‖`, uniformly in `R`. -/
theorem exists_exteriorSeedJet {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {R : ℝ} (hR : 0 < R)
    (f : CircleC2Jet α) :
    ∃ W : FilledC2HolderJet 0 α, ‖W‖ ≤ exteriorSeedConstant α * ‖f‖ ∧
      ∀ (s : Ici (0 : ℝ)) (φ : AddCircle (2 * Real.pi)), values (W.val 0) (s, φ) =
        holeCartesianFixedCutoffComplexValue R f (holePolarPoint (R * Real.exp s.val) 1 φ) := by
  obtain ⟨Ψ, hΨ, hv⟩ := exists_logCutoffJet hα1.le hR.le
  refine ⟨filledC2JetProduct Ψ (filledPoissonCompatibleJet hα hα1 f), ?_, fun s φ => ?_⟩
  · have hC := logCutoffConstant_nonneg
    refine (norm_filledC2JetProduct_le _ _).trans ?_
    calc _ ≤ 8 * (2 * logCutoffConstant) * (poissonC2HolderConstant α * ‖f‖) := by
          gcongr
          exact norm_filledPoissonCompatibleJet_le hα hα1 f
      _ = _ := by unfold exteriorSeedConstant; ring
  · have hr : 0 < R * Real.exp s.val := mul_pos hR (Real.exp_pos _)
    rw [holeCartesianFixedCutoffComplexValue_radial hr, holeFixedCutoffValue, holeExteriorPoissonValue,
      mul_div_cancel_left₀ _ hR.ne', Real.log_exp, logarithmicPoissonValue_eq_halfCylinder]
    change values (Ψ.val 0) (s, φ) * values ((filledPoissonCompatibleJet hα hα1 f).val 0) (s, φ) = _
    rw [hv]
    exact congrArg _ (filledPoissonCoordinates_values hα hα1 f (s, φ) 0)


end Steklov.Realization.Analytic
