module

public import SteklovLean.Realization.Analytic.DyadicRadiusLimit
public import SteklovLean.Realization.Analytic.FilledPatchFirstBounds
public import SteklovLean.Realization.Analytic.LogPoleRadiusDifferenceBound

@[expose] public section

/-! For (eq:monopole), half centres. The correction of the logarithmic field with cut radius `R` converges at every
point of the sheet as `R → 0`. The limit is the regular part of the monopole, the error is `O*(R)`, and the gradient
grows at most like a power of the logarithm. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_1fbe17d5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem filledNativeCorrectionC2Jet_sub {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (z w : ℝ × FilledC2HolderJet (filledDoublingA d) α) :
    filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 (z - w).1 (z - w).2 =
      filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 z.1 z.2 - filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 w.1 w.2 := by
  apply filledC2HolderJet_ext_value
  intro p
  change values ((filledOmegaC2Jet hd0 hd hα1).val 0) p *
      ((z.1 - w.1) + Real.exp (-δ * p.1.val) * (values (z.2.val 0) p - values (w.2.val 0) p)) =
    values ((filledOmegaC2Jet hd0 hd hα1).val 0) p * (z.1 + Real.exp (-δ * p.1.val) * values (z.2.val 0) p) -
      values ((filledOmegaC2Jet hd0 hd hα1).val 0) p * (w.1 + Real.exp (-δ * p.1.val) * values (w.2.val 0) p)
  ring

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

/-- The jet of the correction with cut radius `R`; zero for `R` outside `(0, 1]`. -/
def logPoleCorrectionJet (R : ℝ) : FilledC2HolderJet (filledDoublingA d) α := by
  classical
  exact if h : 0 < R ∧ R ≤ 1 then
    filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 h.1 h.2).1
      (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 h.1 h.2).2
  else 0

theorem logPoleCorrectionJet_of_mem {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R =
      filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le
        (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1).1
        (logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1).2 := by
  unfold logPoleCorrectionJet
  rw [dif_pos ⟨hR, hR1⟩]

/-- The rate constant for the strip `t ≤ b`. -/
def logPoleRegularRate (δ L d t b : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  holeGlobalNativeStripLogRateConstant α δ L d t b (logPoleDifferenceNorm hα1)

theorem logPoleRegularRate_nonneg (δ L d t b : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    0 ≤ logPoleRegularRate δ L d t b hα1 := holeGlobalNativeStripLogRateConstant_nonneg _ _ _ _ _ _ _

/-- One dyadic step: values change by `O*(R)`, first derivatives by a power of the logarithm. -/
theorem logPoleCorrectionJet_step (hcentre : t.val = filledDoublingA d) {L : ℝ} (ht : t.val ≤ filledDoublingT d + L)
    (b : ℝ) (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) (R S : ℝ) (hS : 0 < S) (hSR : S ≤ R)
    (hRS : R ≤ 2 * S) (hR1 : R ≤ 1) :
    let J := logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0
    let P := logPoleRegularRate δ L d t.val b hα1.le
    dist (values ((J R).val 0) p) (values ((J S).val 0) p) ≤ P * (R * (1 + |Real.log R|) ^ 2) ∧
    dist (values ((J R).val 1) p) (values ((J S).val 1) p) ≤ 4 * P * (1 + |Real.log R|) ^ 2 ∧
    dist (values ((J R).val 2) p) (values ((J S).val 2) p) ≤ 4 * P * (1 + |Real.log R|) ^ 2 := by
  intro J P
  have hR : 0 < R := hS.trans_le hSR
  have h1 := (logPoleFilledCorrection_radius_bounds hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1 hS (hSR.trans hR1) hcentre hSR
    hRS ht).2 b
  rw [← logPoleFilledCorrection_sub hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1 hS (hSR.trans hR1),
    filledNativeCorrectionC2Jet_sub, ← logPoleCorrectionJet_of_mem, ← logPoleCorrectionJet_of_mem] at h1
  obtain ⟨h3, h4, h5⟩ := filledScaledPatch_log_bounds (J R - J S) _ hR h1 (le_refl P) (show p ∈ {p | _} from hp)
  exact ⟨(h3.trans_eq (by ring) : |values ((J R).val 0) p - values ((J S).val 0) p| ≤ _), h4, h5⟩

/-- **The regular value**: the correction converges as the cut radius tends to zero, with error `O*(R)`. -/
theorem exists_logPoleRegularValue (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) (p : FilledCylinder (filledDoublingA d)) :
    ∃ K : ℝ, Tendsto (fun R => values ((logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R).val 0) p) (𝓝[>] 0) (𝓝 K) ∧
      ∀ b : ℝ, p.1.val ≤ b → ∀ R : ℝ, 0 < R → R ≤ 1 →
        |values ((logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R).val 0) p - K| ≤
          12 * logPoleRegularRate δ L d t.val b hα1.le * (R * (1 + |Real.log R|) ^ 2) := by
  have key := fun (b : ℝ) (hb : p.1.val ≤ b) =>
    exists_limit_of_dyadic (F := fun R => values ((logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R).val 0) p)
      (logPoleRegularRate_nonneg δ L d t.val b hα1.le)
      (fun R S hS hSR hRS hR1 =>
        (logPoleCorrectionJet_step hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht b p hb R S hS hSR hRS hR1).1)
  obtain ⟨K, hK, _⟩ := key p.1.val le_rfl
  refine ⟨K, hK, fun b hb R hR hR1 => ?_⟩
  obtain ⟨K', hK', h⟩ := key b hb
  rw [tendsto_nhds_unique hK hK']
  exact h R hR hR1

/-- The regular part of the monopole with centre `t`, `θ0`: the limit of the corrections. -/
def logPoleRegularValue (p : FilledCylinder (filledDoublingA d)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun R => values ((logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R).val 0) p)

theorem abs_logPoleCorrectionJet_sub_regularValue_le (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) {b : ℝ} (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) :
    |values ((logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R).val 0) p -
        logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 p| ≤
      12 * logPoleRegularRate δ L d t.val b hα1.le * (R * (1 + |Real.log R|) ^ 2) := by
  obtain ⟨K, hK, h⟩ := exists_logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht p
  have hlim : logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 p = K := hK.limUnder_eq
  rw [hlim]
  exact h b hp R hR hR1

/-- The first derivatives of the correction grow at most like the third power of the logarithm. -/
theorem logPoleCorrectionJet_gradient_le (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) {b : ℝ} (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) :
    let J := logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0
    |values ((J R).val 1) p| ≤ |values ((J 1).val 1) p| +
      12 * logPoleRegularRate δ L d t.val b hα1.le * (1 + |Real.log R|) ^ 3 ∧
    |values ((J R).val 2) p| ≤ |values ((J 1).val 2) p| +
      12 * logPoleRegularRate δ L d t.val b hα1.le * (1 + |Real.log R|) ^ 3 := by
  intro J
  have hP : 0 ≤ 4 * logPoleRegularRate δ L d t.val b hα1.le :=
    mul_nonneg (by norm_num) (logPoleRegularRate_nonneg _ _ _ _ _ _)
  have h1 := dist_one_le_of_dyadic_log (F := fun R => values ((J R).val 1) p) hP
    (fun R S hS hSR hRS hR1 =>
      (logPoleCorrectionJet_step hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht b p hp R S hS hSR hRS hR1).2.1) hR hR1
  have h2 := dist_one_le_of_dyadic_log (F := fun R => values ((J R).val 2) p) hP
    (fun R S hS hSR hRS hR1 =>
      (logPoleCorrectionJet_step hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht b p hp R S hS hSR hRS hR1).2.2) hR hR1
  rw [Real.dist_eq] at h1 h2
  constructor
  · have := abs_sub_abs_le_abs_sub (values ((J R).val 1) p) (values ((J 1).val 1) p)
    rw [abs_sub_comm] at this
    linarith
  · have := abs_sub_abs_le_abs_sub (values ((J R).val 2) p) (values ((J 1).val 2) p)
    rw [abs_sub_comm] at this
    linarith

end


end Steklov.Realization.Analytic
