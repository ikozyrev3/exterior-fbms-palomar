module

public import SteklovLean.Realization.Analytic.HalfSheetSuperposition
public import SteklovLean.Realization.Analytic.SheetFarSource
public import SteklovLean.Realization.Analytic.SheetFieldSum
public import SteklovLean.Realization.Analytic.SheetZeroTraces

@[expose] public section

/-! For lem:sheet, particular solutions: fields with sources on the whole filled sheet, and their finite sums. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_cc5be4a3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u` solves the equation with source `g` on the whole filled sheet, up to the boundary with the Neumann condition, is
bounded, has `u_t → 0` at the end, and is radially differentiable at all half cuts of radius at most one. -/
structure IsFilledField {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (u g : ℝ × ℝ → ℝ) : Prop where
  field : IsSheetField hd0 hd (fun e : Empty => (e.elim : ℝ)) 0 (filledDoublingA d) u g
  decay : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD (filledDoublingA d) u p| ≤ ε
  cut : ∀ (θ1 R : ℝ), 0 < R → R ≤ 1 → CutDifferentiable d θ1 R u

section
variable {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {u v g h : ℝ × ℝ → ℝ}

theorem IsFilledField.regular (hu : IsFilledField hd0 hd u g) {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) :
    RegularAt (filledDoublingA d) u p := hu.field.regular p hp fun j => j.elim

theorem IsFilledField.add (hu : IsFilledField hd0 hd u g) (hv : IsFilledField hd0 hd v h) :
    IsFilledField hd0 hd (fun p => u p + v p) (fun p => g p + h p) := by
  have hreg {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) : RegularAt (filledDoublingA d) (fun p => u p + v p) p := by
    simpa only [one_mul] using (hu.regular hp).combination hp 1 (hv.regular hp)
  have hrad {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1) : radialD (filledDoublingA d) (fun p => u p + v p) p =
      radialD (filledDoublingA d) u p + radialD (filledDoublingA d) v p := by
    simpa only [one_mul] using radialD_combination hp 1 ((hu.regular hp).lines.self_of_nhdsWithin hp).1
      ((hv.regular hp).lines.self_of_nhdsWithin hp).1
  refine ⟨⟨fun p hp _ => hreg hp, fun p hp hj => (hu.field.source p hp hj).add (hv.field.source p hp hj), fun p hp hj => ?_,
    fun θ hj => ?_, fun t θ => ?_, ?_⟩, fun ε hε => ?_, fun θ1 R hR hR1 x => (hu.cut θ1 R hR hR1 x).add (hv.cut θ1 R hR hR1 x)⟩
  · rw [filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p ((hu.regular hp.le).interior hp) ((hv.regular hp.le).interior hp),
      mul_add, hu.field.equation p hp hj, hv.field.equation p hp hj]
  · rw [hrad (p := (filledDoublingA d, θ)) le_rfl, hu.field.neumann θ hj, hv.field.neumann θ hj, add_zero]
  · simp only [hu.field.periodic, hv.field.periodic]
  · obtain ⟨M, hM⟩ := hu.field.bounded
    obtain ⟨M', hM'⟩ := hv.field.bounded
    exact ⟨M + M', fun p hp => (abs_add_le _ _).trans (add_le_add (hM p hp) (hM' p hp))⟩
  · obtain ⟨T, hT⟩ := hu.decay (ε / 2) (by positivity)
    obtain ⟨T', hT'⟩ := hv.decay (ε / 2) (by positivity)
    refine ⟨max (max T T') (filledDoublingA d), fun p hp => ?_⟩
    rw [hrad ((le_max_right _ _).trans hp)]
    have h1 := hT p ((le_max_left _ _).trans ((le_max_left _ _).trans hp))
    have h2 := hT' p ((le_max_right _ _).trans ((le_max_left _ _).trans hp))
    linarith [abs_add_le (radialD (filledDoublingA d) u p) (radialD (filledDoublingA d) v p)]

theorem HalfCutNeumannTraces.add {α : ℝ≥0} {θ1 R M N : ℝ} (hu : HalfCutNeumannTraces α d (filledDoublingA d) θ1 R u (fun _ => 0)
    (fun _ => 0) M) (hv : HalfCutNeumannTraces α d (filledDoublingA d) θ1 R v (fun _ => 0) (fun _ => 0) N)
    (hcu : CutDifferentiable d θ1 R u) (hcv : CutDifferentiable d θ1 R v) :
    HalfCutNeumannTraces α d (filledDoublingA d) θ1 R (fun p => u p + v p) (fun _ => 0) (fun _ => 0) (M + N) := by
  refine hu.elim fun V hu => hu.elim fun W hu => hv.elim fun V' hv => hv.elim fun W' hv => ?_
  refine ⟨V + V', W + W', Submodule.add_mem _ hu.1 hv.1, ?_, fun x => ⟨?_, ?_⟩⟩
  · have h1 := norm_add_le V V'
    have h2 := norm_add_le W W'
    have h3 := hu.2.1
    have h4 := hv.2.1
    linarith
  · have h1 := (hu.2.2 x).1
    have h2 := (hv.2.2 x).1
    change _ + _ = 0 + (V.val.1 x + V'.val.1 x)
    rw [h1, h2]
    ring
  · have h1 := (hu.2.2 x).2
    have h2 := (hv.2.2 x).2
    change _ = 0 + (W.val.1 x + W'.val.1 x)
    have e : filledPhysicalCutScaledConormalTrace d (filledDoublingScale d (filledDoublingA d)) (filledDoublingA d, θ1)
        (x.val : AddCircle (2 * Real.pi)) R (fun p => u p + v p) =
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d (filledDoublingA d)) (filledDoublingA d, θ1)
          (x.val : AddCircle (2 * Real.pi)) R u +
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d (filledDoublingA d)) (filledDoublingA d, θ1)
          (x.val : AddCircle (2 * Real.pi)) R v := by
      unfold filledPhysicalCutScaledConormalTrace
      rw [← mul_add]
      exact congrArg _ (((hcu x).hasDerivWithinAt.add (hcv x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici R R self_mem_Ici))
    rw [e, h1, h2]
    ring

theorem isFilledField_zero (hd0 : FilledRange d) (hd : d ≤ 1 / 2) : IsFilledField hd0 hd (fun _ => 0) (fun _ => 0) :=
  let h := isSheetSolution_zero hd0 hd (fun e : Empty => (e.elim : ℝ)) 0 0 (filledDoublingA d)
  ⟨h.field, h.decay, fun _ _ _ _ _ => differentiableWithinAt_const _⟩

theorem halfCutNeumannTraces_zero (α : ℝ≥0) (d θ1 R : ℝ) :
    HalfCutNeumannTraces α d (filledDoublingA d) θ1 R (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 := by
  refine ⟨0, 0, Submodule.zero_mem _, by simp, fun x => ⟨?_, ?_⟩⟩
  · change (0 : ℝ) = 0 + 0
    ring
  · change _ = (0 : ℝ) + 0
    unfold filledPhysicalCutScaledConormalTrace
    simp


end

/-- The solutions of lem:filled are such fields. -/
theorem correction_isFilledField {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ = 0) {g : ℝ × ℝ → ℝ}
    (h : IsSheetField hd0 hd (fun e : Empty => (e.elim : ℝ)) 0 (filledDoublingA d)
      (filledNativeOmegaCorrection hd hα1 hδ.le hδ1 C U) g) :
    IsFilledField hd0 hd (filledNativeOmegaCorrection hd hα1 hδ.le hδ1 C U) g := by
  refine ⟨h, filledCorrection_radialD_tendsto hd0 hd hα1 hδ hδ1 C U, fun θ1 R hR hR1 x => ?_⟩
  have hcos : 0 ≤ circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) := by
    rw [circleFirstCosine_real]
    exact Real.cos_nonneg_of_mem_Icc x.property
  exact (filledBoundaryNativeRadial_hasDerivAt hd0 hd hα hα1 hδ.le hδ1 C U hRobin (boundaryHeight d) rfl θ1 hR
    (x.val : AddCircle (2 * Real.pi)) hcos).differentiableAt.differentiableWithinAt

theorem holeSourceField_isFilledField {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : CompactFourSource α) :
    IsFilledField hd0.le hd (holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q)
      (fun y => (filledDoublingScale d y.1) ^ 2 *
        filledPhysicalPeriodizedForcing t θ0 q.val (sheetJetPoint (filledDoublingA d) y)) :=
  correction_isFilledField hd0.le hd hα hα1.le hδ hδ1.le _ _
    (filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q).2.1
    (holeSourceField_isSheetField hd0 hd hα hα1 hδ hδ1 t θ0 q _ 0 le_rfl)

theorem farSourceField_isFilledField {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (F : FilledCylinderSource (filledDoublingA d) α) :
    IsFilledField hd0.le hd (farSourceField hd0 hd hα hα1 hδ hδ1 F)
      (fun y => (filledDoublingScale d y.1) ^ 2 * (Real.exp (-δ * (sheetJetPoint (filledDoublingA d) y).1.val) *
        values F (sheetJetPoint (filledDoublingA d) y) /
          filledNativeToCylinderFactor d (sheetJetPoint (filledDoublingA d) y).1.val)) :=
  correction_isFilledField hd0.le hd hα hα1.le hδ hδ1.le _ _
    (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 F).2.2.1
    (farSourceField_isSheetField hd0 hd hα hα1 hδ hδ1 F _ 0 le_rfl)

end Steklov.Realization.Analytic
