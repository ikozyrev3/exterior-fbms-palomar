module

public import SteklovLean.Realization.Analytic.ReparametrizedPatch
public import SteklovLean.Realization.Nonlinear.NeckChartBounds

@[expose] public section

/-! **The chart of a neck near the cut**, for lem:nonlinear. Near the cut the neck is the graph `ringSurface` in the shifted coordinates `v + endShift v`. The shift has only three bounded derivatives; the graph has four.
Here: the identity itself, the translation of a chart, the bounds of the change of coordinates, and the dependence of the remainder on the germ of the chart. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false

theorem vjet_translate {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] (f : ℝ × ℝ → C) (x₀ p : ℝ × ℝ) : vjet (fun z => f (z + x₀)) p = vjet f (p + x₀) := by
  have e1 : fderiv ℝ (fun z => f (z + x₀)) = fun z => fderiv ℝ f (z + x₀) := funext fun z => fderiv_comp_add_right x₀
  have e2 : fderiv ℝ (fderiv ℝ fun z => f (z + x₀)) p = fderiv ℝ (fderiv ℝ f) (p + x₀) := by rw [e1]; exact fderiv_comp_add_right x₀
  simp only [vjet, e2]
  rw [e1]

/-- Translation of the parameters. -/
theorem ChartBounds.translate {M c B α r : ℝ} {E : Set (ℝ × ℝ)} {P : ExteriorAmbient} {Y : ℝ × ℝ → ExteriorAmbient} (b : ChartBounds M c B E (hd α) r P Y) (x₀ : ℝ × ℝ) :
    ChartBounds M c B {z | z + x₀ ∈ E} (hd α) r P fun z => Y (z + x₀) := by
  have d (p q : ℝ × ℝ) : hd α (p + x₀) (q + x₀) = hd α p q := by simp only [hd, dist_add_right]
  have f1 : fderiv ℝ (fun z => Y (z + x₀)) = fun z => fderiv ℝ Y (z + x₀) := funext fun z => fderiv_comp_add_right x₀
  have j0 (p) := vjet_translate Y x₀ p
  have j1 (p) : vjet (fderiv ℝ fun z => Y (z + x₀)) p = vjet (fderiv ℝ Y) (p + x₀) := by rw [f1]; exact vjet_translate (fderiv ℝ Y) x₀ p
  refine ⟨b.base, fun p hp => ContDiffAt.comp p (g := Y) (b.smooth _ hp) (by fun_prop), fun p hp => ?_, fun p hp => b.exterior _ hp, ⟨fun p hp => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_,
    ⟨fun p hp => ?_, fun p hp q hq => ?_⟩, fun p hp q hq => ?_⟩
  · rw [f1]; exact b.area _ hp
  · rw [j0]; exact b.chart.bound _ hp
  · rw [j0, j0, ← d]; exact b.chart.incr _ hp _ hq
  · rw [j0, j0, ← d]; exact b.chart_incr _ hp _ hq
  · rw [j1]; exact b.diff.bound _ hp
  · rw [j1, j1, ← d]; exact b.diff.incr _ hp _ hq
  · rw [j1, j1, ← d]; exact b.diff_incr _ hp _ hq

/-- **The change of coordinates `v ↦ v - x₀ + η v`** with a small displacement `η`: bounds of the 2-jet with increments, Jacobian, distances. -/
theorem shift_bounds {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDc : Convex ℝ D) {x₀ : ℝ × ℝ} (hDb : D ⊆ ball x₀ 1) {η : ℝ × ℝ → ℝ × ℝ} (hη : C3Bound D (1 / 8) η) :
    let ψ := fun v => v + η v - x₀
    (∀ p ∈ D, ContDiffAt ℝ 3 ψ p) ∧ VB D (hd α) 4 (vjet ψ) ∧ (∀ p ∈ D, 1 / 2 ≤ planeJac ψ p) ∧ ∀ p ∈ D, ∀ q ∈ D, hd α (ψ p) (ψ q) ≤ 2 * hd α p q := by
  intro ψ
  have lin : C3Bound D 1 fun v : ℝ × ℝ => v - x₀ := by
    refine ⟨by fun_prop, fun j hj p hp => ?_⟩
    have f1 : fderiv ℝ (fun v : ℝ × ℝ => v - x₀) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := funext fun v => ((hasFDerivAt_id v).sub_const x₀).fderiv
    rcases j with - | - | j
    · rw [norm_iteratedFDeriv_zero]; exact (mem_ball_iff_norm.mp (hDb hp)).le
    · rw [zero_add, norm_iteratedFDeriv_one, f1]; exact ContinuousLinearMap.norm_id_le
    · rw [← norm_iteratedFDeriv_fderiv, f1, iteratedFDeriv_const_of_ne (by omega)]; simp
  have sum : C3Bound D 2 ψ := ((lin.add hD hη).mono (by norm_num)).congr hD fun v _ => by simp only [ψ]; abel
  have sm (p) (hp : p ∈ D) : ContDiffAt ℝ 3 ψ p := sum.smooth.contDiffAt (hD.mem_nhds hp)
  have dη (p) (hp : p ∈ D) : HasFDerivAt η (fderiv ℝ η p) p := ((hη.smooth.contDiffAt (hD.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have nη (p) (hp : p ∈ D) : ‖fderiv ℝ η p‖ ≤ 1 / 8 := by rw [← norm_iteratedFDeriv_one]; exact hη.bound 1 (by norm_num) p hp
  have dψ (p) (hp : p ∈ D) : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (ℝ × ℝ) + fderiv ℝ η p) p := ((hasFDerivAt_id p).add (dη p hp)).sub_const x₀
  refine ⟨sm, by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using VB_vjet hD hDc hα hα1 (by norm_num) sum.smooth sum.bound, fun p hp => ?_, fun p hp q hq => ?_⟩
  · have a : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have b : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have k {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) : |(fderiv ℝ η p w).1| ≤ 1 / 8 ∧ |(fderiv ℝ η p w).2| ≤ 1 / 8 := by
      have h := ((fderiv ℝ η p).le_opNorm w).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (nη p hp))
      exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩
    obtain ⟨a1, a2⟩ := k a
    obtain ⟨b1, b2⟩ := k b
    rw [abs_le] at a1 a2 b1 b2
    unfold planeJac
    rw [(dψ p hp).fderiv]
    simp only [add_apply, ContinuousLinearMap.id_apply, Prod.fst_add, Prod.snd_add]
    nlinarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  · have l : ‖η p - η q‖ ≤ 1 / 8 * ‖p - q‖ := hDc.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (dη x hx).hasFDerivWithinAt) nη hq hp
    have l2 : dist (ψ p) (ψ q) ≤ 2 * dist p q := by
      rw [dist_eq_norm, dist_eq_norm, show ψ p - ψ q = (p - q) + (η p - η q) by simp only [ψ]; abel]
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg (p - q)])
    unfold hd
    refine (Real.rpow_le_rpow dist_nonneg l2 hα).trans ?_
    rw [Real.mul_rpow (by norm_num) dist_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1


end Steklov.Realization.Nonlinear
