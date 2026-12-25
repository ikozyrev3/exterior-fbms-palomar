module

public import SteklovLean.Realization.Analytic.SheetCutTransport

@[expose] public section

/-! **lem:continuity, assembly: general facts.** A family of operators into a product is continuous if its components are, and a component is continuous if it differs from a continuous family by an operator that does not depend on the
parameter. The traces of the heights on moving sheets are such constant terms (`SheetLink.traces_eq_traces`). -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_5d3e9966_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section general
variable {P X Y Z : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A family that differs from a continuous family by a constant operator is continuous. -/
theorem continuous_of_constant_difference {T S : P → X →L[ℝ] Y} (hS : Continuous S) (o : P) (h : ∀ F x, T F x - S F x = T o x - S o x) : Continuous T := by
  have e : T = fun F => S F + (T o - S o) := funext fun F => ContinuousLinearMap.ext fun x => by
    change T F x = S F x + (T o x - S o x)
    rw [← h F x]
    abel
  rw [e]
  exact hS.add continuous_const

theorem continuous_clm_prod {T : P → X →L[ℝ] Y × Z} (h1 : Continuous fun F => (ContinuousLinearMap.fst ℝ Y Z).comp (T F)) (h2 : Continuous fun F => (ContinuousLinearMap.snd ℝ Y Z).comp (T F)) : Continuous T :=
  ((ContinuousLinearMap.compL ℝ X Y (Y × Z) (ContinuousLinearMap.inl ℝ Y Z)).continuous.comp h1 |>.add
    ((ContinuousLinearMap.compL ℝ X Z (Y × Z) (ContinuousLinearMap.inr ℝ Y Z)).continuous.comp h2)).congr fun F => ContinuousLinearMap.ext fun x => by
      change ((T F x).1, (0 : Z)) + ((0 : Y), (T F x).2) = T F x
      rw [Prod.mk_add_mk, add_zero, zero_add]

theorem continuous_clm_pi {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] {T : P → X →L[ℝ] ∀ i, V i}
    (h : ∀ i, Continuous fun F => (ContinuousLinearMap.proj (R := ℝ) (φ := V) i).comp (T F)) : Continuous T := by
  classical
  refine (continuous_finsetSum Finset.univ fun i _ => (ContinuousLinearMap.compL ℝ X (V i) (∀ i, V i) (ContinuousLinearMap.single ℝ V i)).continuous.comp (h i)).congr fun F => ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.sum_apply]
  exact Finset.univ_sum_single (T F x)
end general

section
variable {γ β : ℕ} {d : ℝ} {B : SheetBase d} {C K C' K' : ℝ} {m m₁ m₂ : SheetMarks γ β d} {Φ Ψ : ℝ × ℝ → ℝ × ℝ}

/-- **The traces of one height on two moved sheets are equal.** -/
theorem SheetLink.traces_eq_traces (L : SheetLink B C K m m₁ Φ) (L' : SheetLink B C' K' m m₂ Ψ) {w : (B.sheet m).Space} {v : (B.sheet m₁).Space} {v' : (B.sheet m₂).Space}
    (h : ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun w p = (B.sheet m₁).toFun v (Φ p)) (h' : ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun w p = (B.sheet m₂).toFun v' (Ψ p))
    (far : ∀ j, filledDoublingA d + 1 ≤ (m.tF j).val) {Y Y' : ∀ j, MixV (Fin γ) (Fin β) B.α j} {W W' : ∀ j, MixT (Fin γ) (Fin β) B.α j}
    (hv : (B.sheet m₁).T.HasTraces B.R ((B.sheet m₁).toFun v) Y W) (hv' : (B.sheet m₂).T.HasTraces B.R ((B.sheet m₂).toFun v') Y' W') : Y = Y' ∧ W = W' := by
  have R0 := B.pos
  refine ⟨funext fun j => mixV_injective j (funext fun x => ?_), funext fun j => (mixTW B.α j).injective (mixW_injective j (funext fun x => ?_))⟩
  · exact (hv.values j x).symm.trans ((L.height_ray h far j x le_rfl (by linarith)).symm.trans ((L'.height_ray h' far j x le_rfl (by linarith)).trans (hv'.values j x)))
  · refine (hv.normal j x).symm.trans (Eq.trans ?_ (hv'.normal j x))
    have ev : ∀ᶠ r : ℝ in 𝓝[Ici B.R] B.R, r ≤ 2 * B.R := nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))
    refine congrArg (-B.R * ·) (Filter.EventuallyEq.derivWithin_eq ?_ ((L.height_ray h far j x le_rfl (by linarith)).symm.trans (L'.height_ray h' far j x le_rfl (by linarith))))
    filter_upwards [self_mem_nhdsWithin, ev] with r h1 h2 using (L.height_ray h far j x h1 h2).symm.trans (L'.height_ray h' far j x h1 h2)
end


end Steklov.Realization.Analytic
