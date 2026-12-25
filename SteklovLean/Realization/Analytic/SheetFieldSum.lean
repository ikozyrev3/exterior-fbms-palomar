module

public import Mathlib
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.NativeGlobalJacobiFiniteSum
public import SteklovLean.Realization.Analytic.SheetTraceGreen

@[expose] public section

/-! The class of fields used for uniqueness in lem:sheet is closed under linear combinations. -/

noncomputable section
open scoped Topology
open Set Filter
namespace Steklov.Realization.Analytic

section
variable {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem radialD_combination {q : ℝ × ℝ} (hq : a ≤ q.1) (b : ℝ) (hu : DifferentiableWithinAt ℝ (fun t => u (t, q.2)) (Ici a) q.1)
    (hv : DifferentiableWithinAt ℝ (fun t => v (t, q.2)) (Ici a) q.1) :
    radialD a (fun q => b * u q + v q) q = b * radialD a u q + radialD a v q :=
  ((hu.hasDerivWithinAt.const_mul b).add hv.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici a q.1 hq)

theorem angularD_combination {q : ℝ × ℝ} (b : ℝ) (hu : DifferentiableAt ℝ (fun θ => u (q.1, θ)) q.2)
    (hv : DifferentiableAt ℝ (fun θ => v (q.1, θ)) q.2) :
    angularD (fun q => b * u q + v q) q = b * angularD u q + angularD v q :=
  ((hu.hasDerivAt.const_mul b).add hv.hasDerivAt).deriv

theorem RegularAt.combination (hp : a ≤ p.1) (b : ℝ) (hu : RegularAt a u p) (hv : RegularAt a v p) :
    RegularAt a (fun q => b * u q + v q) p := by
  have hs := hu.lines.self_of_nhdsWithin hp
  have ht := hv.lines.self_of_nhdsWithin hp
  refine ⟨(continuousWithinAt_const.mul hu.value).add hv.value, ?_, ?_,
    fun h => (contDiffAt_const.mul (hu.interior h)).add (hv.interior h), ?_⟩
  · refine ((continuousWithinAt_const.mul hu.radial).add hv.radial).congr_of_eventuallyEq ?_
      (radialD_combination hp b hs.1 ht.1)
    filter_upwards [hu.lines, hv.lines, self_mem_nhdsWithin] with q h1 h2 h3
    exact radialD_combination h3 b h1.1 h2.1
  · refine ((continuousWithinAt_const.mul hu.angular).add hv.angular).congr_of_eventuallyEq ?_
      (angularD_combination b hs.2 ht.2)
    filter_upwards [hu.lines, hv.lines] with q h1 h2
    exact angularD_combination b h1.2 h2.2
  · filter_upwards [hu.lines, hv.lines] with q h1 h2
    exact ⟨(h1.1.const_mul b).add h2.1, (h1.2.const_mul b).add h2.2⟩

end

/-- Homogeneous fields on the sheet with half holes whose `t`-derivative tends to zero at the end, with continuous traces on
all cuts whose value part is the restriction of the field. The fields constructed in lem:sheet are of this kind. -/
structure IsSheetSolution {ι : Type*} {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (c : ι → ℝ) (Sh S0 T1 : ℝ)
    (u : ℝ × ℝ → ℝ) : Prop where
  field : IsSheetField hd0 hd c Sh T1 u (fun _ => 0)
  decay : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD (filledDoublingA d) u p| ≤ ε
  traces : ∀ j, ∃ D, HasCutTraces (filledDoublingA d) (c j) Sh S0 u (fun z => u (filledDoublingA d + z.1, c j + z.2)) D

section
variable {ι : Type*} {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {c : ι → ℝ} {Sh S0 T1 : ℝ} {u v : ℝ × ℝ → ℝ}


theorem isSheetSolution_zero (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (c : ι → ℝ) (Sh S0 T1 : ℝ) :
    IsSheetSolution hd0 hd c Sh S0 T1 (fun _ => 0) := by
  have hr : radialD (filledDoublingA d) (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun q => by simp [radialD]
  have ha : angularD (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => by simp [angularD]
  have hJ (p : ℝ × ℝ) : filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun _ => 0) p = 0 := by
    have h := filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p (contDiffAt_const (c := (0 : ℝ)))
      (contDiffAt_const (c := (0 : ℝ)))
    simp only [add_zero] at h
    linarith
  refine ⟨⟨fun p _ _ => ⟨continuousWithinAt_const, by rw [hr]; exact continuousWithinAt_const,
      by rw [ha]; exact continuousWithinAt_const, fun _ => contDiffAt_const,
      Eventually.of_forall fun q => ⟨differentiableWithinAt_const _, differentiableAt_const _⟩⟩,
    fun _ _ _ => continuousWithinAt_const, fun p _ _ => mul_eq_zero_of_right _ (hJ p), fun θ _ => by rw [hr], fun _ _ => rfl,
    ⟨0, fun p _ => by simp⟩⟩, fun ε hε => ⟨0, fun p _ => by rw [hr]; simpa using hε.le⟩, fun j => ⟨fun _ => 0,
      continuousOn_const, continuousOn_const, fun _ _ _ => rfl, fun z _ _ => by unfold flatRadial; rw [hr, ha]; simp⟩⟩


end


end Steklov.Realization.Analytic
