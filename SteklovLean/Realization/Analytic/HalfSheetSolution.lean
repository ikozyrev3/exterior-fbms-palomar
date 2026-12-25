module

public import SteklovLean.Realization.Analytic.CanonicalHalfPreconditionedNormal
public import SteklovLean.Realization.Analytic.HalfSheetSuperposition
public import SteklovLean.Realization.Analytic.LiftCutDifferentiable
public import SteklovLean.Realization.Analytic.LiftOwnCornerCondition
public import SteklovLean.Realization.Analytic.LogPoleMonopoleOwnTrace
public import SteklovLean.Realization.Analytic.StackingLiftCollected

@[expose] public section

/-! lem:sheet for a sheet all of whose holes are half holes (the stacking): existence and the derivative trace, for the
actual monopoles and lifts. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_5c160508_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Only the values of the leading terms matter. -/
theorem HalfCutNeumannTraces.congr_leading {α : ℝ≥0} {d t1 θ1 S M : ℝ} {u : ℝ × ℝ → ℝ} {v w v' w' : NeckHalfAngle → ℝ}
    (h : HalfCutNeumannTraces α d t1 θ1 S u v w M) (hv : ∀ x, v' x = v x) (hw : ∀ x, w' x = w x) :
    HalfCutNeumannTraces α d t1 θ1 S u v' w' M := by
  rw [show v' = v from funext hv, show w' = w from funext hw]
  exact h

section
variable {β : ℕ} {A : Fin β → AddCircle (2 * Real.pi)} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ gap B : ℝ}
  {n : ℕ} {d : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {R : ℝ} {i : Fin β} {θ : Fin β → ℝ}
  {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}

theorem lift_cutDifferentiable (h : HalfCentresCutLift A hα hα1 δ (min 1 gap) B n hd0 hd R i (θ i) E)
    (hθ : ∀ j, (θ j : AddCircle (2 * Real.pi)) = A j) (hR : 0 < R) (hRg : 8 * R < min 1 gap) (j : Fin β)
    (f : HalfMeanZeroC2Jet α) : CutDifferentiable d (θ j) R (E f) := by
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  by_cases hij : i = j
  · subst hij
    exact (h.height f).elim fun κ hκ => lift_own_cutDifferentiable (by linarith) hR hκ.1 hκ.2.2.2.1
  · exact lift_other_cutDifferentiable hk hR hRg (h.at_half_centres f j hij (θ j) (hθ j))

/-- All traces of a lift, with the corner condition for the errors. -/
theorem lift_neumannTraces (h : HalfCentresCutLift A hα hα1 δ (min 1 gap) B n hd0 hd R i (θ i) E)
    (hang : ∀ i j : Fin β, i ≠ j → gap ≤ dist (A i) (A j)) (hθ : ∀ j, (θ j : AddCircle (2 * Real.pi)) = A j)
    (hR : 0 < R) (hRg : 8 * R < min 1 gap) (j : Fin β) (f : HalfMeanZeroC2Jet α) :
    HalfCutNeumannTraces α d (filledDoublingA d) (θ j) R (E f) (fun x => if i = j then f.val.val.val.1 x else 0)
      (fun x => if i = j then (halfDataPrincipalNormalCLM hα hα1 f).val.1 x else 0)
      (B * R * (1 + |Real.log R|) ^ n * ‖f‖) := by
  by_cases hij : i = j
  · subst hij
    have hg : min 1 gap / 4 ≤ 1 := by linarith [min_le_left (1 : ℝ) gap]
    exact ((h.own_traces f).neumann fun V hV => (h.height f).elim fun κ hκ =>
      homogeneousLift_own_value_mem_neumann hd0 hd hR hκ.1 (hκ.2.1.trans hg) (h.homogeneous f)
        hκ.2.2.2.1 f.val.val V f.val.property hV).congr_leading (fun _ => if_pos rfl)
      (fun x => (if_pos rfl).trans (halfDataPrincipalNormalCLM_value hα hα1 f x))
  · refine ((h.half_traces f j hij (θ j) (hθ j)).neumann fun V hV => ?_).congr_leading (fun _ => if_neg hij)
      (fun _ => if_neg hij)
    refine homogeneousLift_other_value_mem_neumann hd0 hd hR hRg (min_le_right 1 gap) ?_ (h.homogeneous f)
      (h.at_half_centres f j hij (θ j) (hθ j)) V fun x => (hV x).trans (zero_add _)
    rw [hθ, hθ]
    exact hang j i (Ne.symm hij)

end

/-- The matrix `𝒢 = (log R) Id + 𝒦` for half centres: entry of the cut `j` and the source `i`. -/
def halfSheetGreenEntry {β : ℕ} {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (θ : Fin β → ℝ) (R : ℝ) (j i : Fin β) : ℝ :=
  if i = j then Real.log R + logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θ i)
  else logPoleCrossConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θ i) (θ j)

theorem rate_raise {c c' R Y : ℝ} {m n : ℕ} (hc : c ≤ c') (hc' : 0 ≤ c') (hR : 0 ≤ R) (hY : 1 ≤ Y) (hmn : m ≤ n) :
    c * (R * Y ^ m) ≤ c' * (R * Y ^ n) := by
  have h1 : R * Y ^ m ≤ R * Y ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY hmn) hR
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (mul_le_mul_of_nonneg_left h1 hc')


/-- The constants for the monopoles are at most a power of `1 + |log R|`, uniformly in `d`. -/
theorem logPole_constants_le {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hD : 1 ≤ D) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {d Y : ℝ}, FilledPole d → d ≤ 1 / 2 → 1 ≤ Y → 1 / |d| ≤ D * Y →
      logPoleJetBound δ 1 d hα1.le + logPoleRegularRate δ 1 d (filledDoublingA d) (filledDoublingA d + 3) hα1.le ≤ K * Y ^ 44 := by
  set J := 256 * (8 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ 1) * logPoleEnvelope hα1.le with hJ
  set P := 8 * stripRatePolynomialConstant α δ 1 * (10 * D + 1 + 4) * D ^ 41 with hP
  set N := |logPoleDifferenceNorm hα1.le| with hN
  refine ⟨|J| * D ^ 41 + |P| * N, by positivity, ?_⟩
  intro d Y hd0 hd hY hdY
  have hX0 : 0 ≤ 1 / |d| := by positivity
  have hY44 : Y ^ 41 ≤ Y ^ 44 := pow_le_pow_right₀ hY (by norm_num)
  have h1 : logPoleJetBound δ 1 d hα1.le ≤ |J| * D ^ 41 * Y ^ 44 := by
    have e : logPoleJetBound δ 1 d hα1.le = J * (1 / |d|) ^ 41 := by
      rw [hJ]
      unfold logPoleJetBound
      ring
    rw [e]
    calc _ ≤ |J| * (D * Y) ^ 41 :=
          mul_le_mul (le_abs_self J) (pow_le_pow_left₀ hX0 hdY 41) (by positivity) (abs_nonneg _)
      _ = |J| * D ^ 41 * Y ^ 41 := by ring
      _ ≤ _ := by gcongr
  have h2 : logPoleRegularRate δ 1 d (filledDoublingA d) (filledDoublingA d + 3) hα1.le ≤ |P| * N * Y ^ 44 := by
    have hAT := doublingA_le_T hd0 hd
    have hn : 0 ≤ logPoleDifferenceNorm hα1.le := logPoleDifferenceNorm_nonneg hα hα1.le
    have h3 := gradient_constant_le_full hα hδ hδ1 zero_le_one hD hd0 hd hY hdY hn le_rfl
      (by linarith : filledDoublingA d ≤ filledDoublingT d + 1) (u := filledDoublingA d + 3) ⟨by linarith, by linarith⟩
    have h4 := logPoleRegularRate_nonneg δ 1 d (filledDoublingA d) (filledDoublingA d + 3) hα1.le
    change 4 * logPoleRegularRate δ 1 d (filledDoublingA d) (filledDoublingA d + 3) hα1.le * Y ^ 2 ≤ _ at h3
    have h5 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have h6 := mul_le_mul_of_nonneg_left h5 h4
    have h7 : P * Y ^ 44 * logPoleDifferenceNorm hα1.le ≤ |P| * N * Y ^ 44 := by
      rw [hN, abs_of_nonneg hn]
      have := mul_le_mul_of_nonneg_right (le_abs_self P) (by positivity : 0 ≤ Y ^ 44 * logPoleDifferenceNorm hα1.le)
      linarith
    nlinarith
  linarith

/-- The monopoles of a family of half centres, with constants independent of `d`. -/
theorem monopole_neumannTraces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap D : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {β : ℕ} (A : Fin β → AddCircle (2 * Real.pi)),
      (∀ i j : Fin β, i ≠ j → gap ≤ dist (A i) (A j)) → ∀ θ : Fin β → ℝ,
      (∀ j, (θ j : AddCircle (2 * Real.pi)) = A j) → ∀ {R : ℝ} (hR : 0 < R) (hR1 : R < 1), R ≤ gap / 16 →
      1 / |d| ≤ D * (1 + |Real.log R|) → ∀ i j,
      HalfCutNeumannTraces α d (filledDoublingA d) (θ j) R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (θ i) hR hR1)
        (fun _ => halfSheetGreenEntry hd0 hd hα hα1 hδ hδ1 θ R j i) (fun _ => if i = j then -1 else 0)
        (B * (R * (1 + |Real.log R|) ^ 47)) := by
  obtain ⟨C, hC, hcross⟩ := logPoleHomogeneousField_cross_traces hα hα1 hgap
  obtain ⟨K, hK, hconst⟩ := logPole_constants_le hα hα1 hδ hδ1 hD
  set F0 := (256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * 4000)) with hF0
  have hF : 0 ≤ F0 := by positivity
  have hc3 : 0 ≤ 64 * (1 + 2 * Real.exp 2) := by positivity
  refine ⟨F0 * (C + K) + 64 * (1 + 2 * Real.exp 2), by positivity, ?_⟩
  intro d hd0 hd β A hang θ hθ R hR hR1 hRgap hdY i j
  have hAT : (boundaryHeight d).val ≤ filledDoublingT d + 1 := by
    have h := doublingA_le_T hd0 hd
    change filledDoublingA d ≤ _
    linarith
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have hk := hconst hd0 hd hY hdY
  set c := logPoleJetBound δ 1 d hα1.le + logPoleRegularRate δ 1 d (filledDoublingA d) (filledDoublingA d + 3) hα1.le with hc
  set Y := 1 + |Real.log R| with hYd
  have hRY : R ≤ R * Y ^ 47 := le_mul_of_one_le_right hR.le (one_le_pow₀ hY)
  have hmain (C' : ℝ) (hC' : 0 ≤ C') (hCC : C' ≤ C) : F0 * (C' + c) * (R * Y ^ 3) ≤ F0 * (C + K) * (R * Y ^ 47) := by
    have h1 : C' + c ≤ (C + K) * Y ^ 44 := by
      have h2 : 1 ≤ Y ^ 44 := one_le_pow₀ hY
      have h3 := mul_le_mul_of_nonneg_left h2 hC
      linarith
    calc _ ≤ F0 * ((C + K) * Y ^ 44) * (R * Y ^ 3) := by gcongr
      _ = _ := by ring
  by_cases hij : i = j
  · subst hij
    unfold halfSheetGreenEntry
    simp only [if_true]
    refine (logPoleHomogeneousField_own_traces hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θ i) rfl hAT hR hR1).mono ?_
    have h1 := hmain 0 le_rfl hC
    have h2 := mul_le_mul_of_nonneg_left hRY hc3
    have e : (256 * (1 + 2 * Real.exp 2) + 1) * (logPoleTraceConstant δ 1 d (boundaryHeight d).val hα1.le * (R * Y ^ 3)) =
        F0 * (0 + c) * (R * Y ^ 3) := by
      unfold logPoleTraceConstant
      rw [hF0, hc]
      change _ * (320 * (512 * (4000 * (_ + logPoleRegularRate δ 1 d (filledDoublingA d) _ _))) * _) = _
      ring
    rw [e]
    linarith
  · unfold halfSheetGreenEntry
    simp only [if_neg hij]
    refine (hcross hd0 hd hδ hδ1 (boundaryHeight d) (θ i) (θ j) rfl (by rw [hθ, hθ]; exact hang j i (Ne.symm hij)) hAT hR
      hR1.le hRgap).mono ?_
    have h1 := hmain C hC le_rfl
    have h2 : 0 ≤ 64 * (1 + 2 * Real.exp 2) * (R * Y ^ 47) := by positivity
    have e : (256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (4000 * (C + logPoleJetBound δ 1 d hα1.le +
        logPoleRegularRate δ 1 d (boundaryHeight d).val (filledDoublingA d + 3) hα1.le))) * (R * Y ^ 3)) =
        F0 * (C + c) * (R * Y ^ 3) := by
      rw [hF0, hc]
      change _ * (320 * (512 * (4000 * (_ + logPoleRegularRate δ 1 d (filledDoublingA d) _ _))) * _) = _
      ring
    rw [e]
    linarith


end Steklov.Realization.Analytic
