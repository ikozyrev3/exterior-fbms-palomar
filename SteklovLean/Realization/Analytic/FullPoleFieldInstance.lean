module

public import SteklovLean.Realization.Analytic.Interface.ExactDoublingFullPoleFieldFamily
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfBoundaryPoleMatrix

@[expose] public section

/-! **The pole fields of the full centres exist.** For arbitrary centre heights and angles the field `log`-singularity plus regular part has the
two properties required in `ExactDoublingFullPoleFieldFamily`: the Fourier formula off the height of the source and continuity off the source. -/
noncomputable section
open scoped Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_b55bf518_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The logarithmic singularity is continuous off the source. -/
theorem continuousAt_filledGreenLogSingularOnCircle {t s : ℝ} {ψ : AddCircle (2 * Real.pi)} (h : t ≠ s ∨ ψ ≠ 0) :
    ContinuousAt (fun p : ℝ × AddCircle (2 * Real.pi) => filledGreenLogSingularOnCircle p.1 s p.2) (t, ψ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  have hq : IsOpenQuotientMap (Prod.map id (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) : ℝ × ℝ → ℝ × AddCircle (2 * Real.pi)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  refine (hq.continuousAt_comp_iff (x := (t, x))).mp ?_
  have he : (fun p : ℝ × AddCircle (2 * Real.pi) => filledGreenLogSingularOnCircle p.1 s p.2) ∘
      (Prod.map id (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) =
      fun p : ℝ × ℝ => Real.log ‖1 - Complex.exp ((-|p.1 - s| : ℝ) + (p.2 : ℂ) * Complex.I)‖ := by
    funext p
    refine (filledGreenLogSingularOnCircle_coe p.1 s p.2).trans ?_
    unfold filledGreenLogSingularReal
    congr 4
    apply Complex.ext <;> simp
  rw [he]
  refine ContinuousAt.log (by fun_prop) ?_
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1.symm
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp at hre him
  rcases h with h | h
  · exact h (sub_eq_zero.mp hre)
  · refine h ((AddCircle.coe_eq_zero_iff _).mpr ⟨n, ?_⟩)
    rw [zsmul_eq_mul]
    linarith

/-- The field of a pole at height `s` and angle `φ`: the logarithm plus the regular part, on `t ≥ a`. -/
def fullPoleFieldValue (d s : ℝ) (φ : AddCircle (2 * Real.pi)) (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  filledGreenLogSingularOnCircle t s (θ - φ) + filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) t s (θ - φ)

theorem continuousAt_fullPoleFieldValue {d s t : ℝ} {φ θ : AddCircle (2 * Real.pi)} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (hs : filledDoublingA d < s)
    (ht : filledDoublingA d < t) (h : (t, θ) ≠ (s, φ)) :
    ContinuousAt (fun p : ℝ × AddCircle (2 * Real.pi) => fullPoleFieldValue d s φ p.1 p.2) (t, θ) := by
  have hc : 1 / 2 ≤ filledDoublingC d := filledDoublingC_lower hd
  have hc1 : filledDoublingC d ≤ 1 := (filledDoublingC_upper hd0.le).trans (by norm_num)
  refine ContinuousAt.add ?_ ?_
  · have h1 : t ≠ s ∨ θ - φ ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h (Prod.ext hn.1 (sub_eq_zero.mp hn.2))
    exact ContinuousAt.comp (f := fun p : ℝ × AddCircle (2 * Real.pi) => (p.1, p.2 - φ)) (x := (t, θ))
      (continuousAt_filledGreenLogSingularOnCircle h1) (by fun_prop)
  · have hj := continuous_filledGreenLogRegularPartOnCircle_joint (a := filledDoublingA d) hc hc1 hd
    have hp : Continuous fun p : ℝ × AddCircle (2 * Real.pi) =>
        (((⟨max (filledDoublingA d) p.1, mem_Ici.mpr (le_max_left _ _)⟩, ⟨s, hs⟩), p.2 - φ) : (Ici (filledDoublingA d) × Ioi (filledDoublingA d)) × AddCircle (2 * Real.pi)) := by
      fun_prop
    refine (hj.comp hp).continuousAt.congr ?_
    filter_upwards [(continuous_fst.tendsto (t, θ)).eventually (lt_mem_nhds ht)] with p hp1
    have : max (filledDoublingA d) p.1 = p.1 := max_eq_right hp1.le
    simp only [Function.comp_apply, this]

/-- **The interface of the full pole fields is instantiated** by any centre heights above the boundary and any angles. -/
def fullPoleFieldFamily {γ : ℕ} (centres : ExactDoublingCentreOffsets (Fin γ)) (angles : ExactDoublingFullCentreAngles γ)
    (h : ∀ d, 0 < d → d ≤ 1 / 2 → ∀ j, filledDoublingA d < articleDoublingFullCentreHeight centres d j) : ExactDoublingFullPoleFieldFamily γ where
  centres := centres
  angles := angles
  poleField := fun d j t θ => fullPoleFieldValue d (articleDoublingFullCentreHeight centres d j) (angles.angle d j) t θ
  poleField_eq_formula := fun d hd0 hd j t θ ht hts =>
    (articleFullBoundedPoleField_eq_log_singular_add_regularPart (filledDoublingC_lower hd) ((filledDoublingC_upper hd0.le).trans (by norm_num)) hd ht (h d hd0 hd j).le
      hts θ (angles.angle d j)).symm
  poleField_continuousAt_off_source := fun d hd0 hd j t θ ht hne => continuousAt_fullPoleFieldValue hd0 hd (h d hd0 hd j) ht hne

/-- The regular values of the poles on the boundary at arbitrary angles, by the formulas of lem:bkernel. -/
def halfPolesOfAngles {b : ℕ} (H : ExactDoublingHalfCentreAngles b) : ExactDoublingHalfBoundaryPoleRegularMatrix b where
  toExactDoublingHalfCentreAngles := H
  diagonal :=
    { regularDiagonal := fun d => filledDoublingC d / (2 * d) +
        (articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d - Real.sqrt (1 - (filledDoublingC d) ^ 2)) +
          articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d + Real.sqrt (1 - (filledDoublingC d) ^ 2))) / 2
      regularDiagonal_eq := fun _ _ _ => rfl }
  regularValue := fun d i j => if i = j then
      filledDoublingC d / (2 * d) +
        (articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d - Real.sqrt (1 - (filledDoublingC d) ^ 2)) +
          articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d + Real.sqrt (1 - (filledDoublingC d) ^ 2))) / 2
    else filledDoublingC d / (2 * d) +
      filledGreenLogSingularOnCircle 0 0 (H.angle d i - H.angle d j) +
      (articleBoundaryPoleKernelSeriesCorrection (filledDoublingC d - Real.sqrt (1 - (filledDoublingC d) ^ 2)) (H.angle d i - H.angle d j) +
        articleBoundaryPoleKernelSeriesCorrection (filledDoublingC d + Real.sqrt (1 - (filledDoublingC d) ^ 2)) (H.angle d i - H.angle d j)) / 2
  regularValue_eq_diagonal := fun _ _ => ite_eq_left rfl
  regularValue_eq_offDiagonal_kernel := fun _ _ _ _ _ h => ite_eq_right h


end Steklov.Realization.Analytic
