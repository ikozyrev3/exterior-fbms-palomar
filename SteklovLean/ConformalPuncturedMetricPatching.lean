module

public import SteklovLean.ConformalMetricPatching

@[expose] public section

/-! # Patching a metric whose original coefficient is singular at the puncture

Only the punctured-disk regularity of the original coefficient is needed.
The patched coefficient is constant near the added point. The positive
conformal multiplier is asserted only away from that point.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace SteklovLean.ConformalMetricPatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flatness of the cutoff near the puncture removes any requirement on the
original coefficient at that point, even continuity. -/
theorem contDiffOn_patchedCoefficient_of_punctured
    {n : WithTop ℕ∞} {χ μ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hχ : ContDiffOn ℝ n χ U)
    (hμ : ContDiffOn ℝ n μ (U \ {0}))
    (hχone : χ =ᶠ[𝓝 (0 : E)] 1) :
    ContDiffOn ℝ n (patchedCoefficient χ μ) U := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    exact (contDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_patchedCoefficient_one hχone)).contDiffWithinAt
  · have hpunctured := contDiffOn_patchedCoefficient
      (hχ.mono sdiff_subset) hμ
    exact (hpunctured.contDiffAt
      ((hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hx0⟩)).contDiffWithinAt

/-- The original coefficient need only be positive off the puncture. -/
theorem patchedCoefficient_pos_of_punctured
    {χ μ : E → ℝ} {U : Set E}
    (hχrange : ∀ x ∈ U, χ x ∈ Icc (0 : ℝ) 1)
    (hμpos : ∀ x ∈ U \ {0}, 0 < μ x)
    (hχzero : χ 0 = 1) {x : E} (hx : x ∈ U) :
    0 < patchedCoefficient χ μ x := by
  by_cases hx0 : x = 0
  · subst x
    rw [patchedCoefficient_eq_one_of_eq_one hχzero]
    exact zero_lt_one
  · exact patchedCoefficient_pos (hχrange x hx).1 (hχrange x hx).2
      (hμpos x ⟨hx, hx0⟩)

/-- The ratio with the old coefficient is smooth only where the old metric
is defined; no extension at the puncture is required. -/
theorem contDiffOn_conformalMultiplier_of_punctured
    {n : WithTop ℕ∞} {χ μ : E → ℝ} {U : Set E}
    (hχ : ContDiffOn ℝ n χ U)
    (hμ : ContDiffOn ℝ n μ (U \ {0}))
    (hμpos : ∀ x ∈ U \ {0}, 0 < μ x) :
    ContDiffOn ℝ n (conformalMultiplier χ μ) (U \ {0}) :=
  contDiffOn_conformalMultiplier (hχ.mono sdiff_subset) hμ
    (fun x hx ↦ (hμpos x hx).ne')


end SteklovLean.ConformalMetricPatching


