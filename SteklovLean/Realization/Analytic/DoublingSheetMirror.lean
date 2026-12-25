module

public import SteklovLean.Realization.Analytic.ForceFactors
public import SteklovLean.Realization.Analytic.HalfOuterMirror

@[expose] public section

/-! **The sheets of the doublings are symmetric.** For small `d` and all small forces the reflection of space maps each outer sheet to itself, `θ ↦ -θ`, at chord distance at least `τ` from all centres (`doubling_sheets_mirror`), also far out on the ends: there the height is small against the distance from the origin. -/
noncomputable section
open Set Filter Topology
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

theorem cylinderPoint_flp (T : ℝ) (p : Pl) : StackOuter.cylinderPoint T (flp p) = cylinderAngularReflection (StackOuter.cylinderPoint T p) := Prod.ext rfl (AddCircle.coe_neg _)

/-- **The sheets of the doublings are symmetric** under `(t, θ) ↦ (t, -θ)`. -/
theorem doubling_sheets_mirror (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → ∀ (i : Fin 2) (p : Pl),
        poleSeparated (referenceData γ b d z) (referenceWaist γ b d) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p) →
          doublingOuter d (referenceWaist γ b d) (referenceData γ b d z) i (flp p) = Mir (doublingOuter d (referenceWaist γ b d) (referenceData γ b d z) i p) := by
  obtain ⟨ε, hε, sheet⟩ := outerSheet_reflected_relative
  have DF := matched_doublingFamily γ b
  obtain ⟨L, hL, weights⟩ := DF.weights
  filter_upwards [weights, DF.waist, relative_small DF.pos hL hε, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d weights waist small hd hd1 F hF z hz i p sep
  change 0 < d at hd
  have hA : matchedFamily γ b d (referenceData γ b d z) (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
  obtain ⟨w1, w2, w3⟩ := weights _ _ hA
  obtain ⟨t1, sm⟩ := small _ (waist _ _ hA)
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  set q := StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) p
  have h := doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2 (critical_neck_lower hd hd1) ht t1 q (referenceWaist γ b d) hd
    (realizationCriticalParameter_criticality (by linarith)) (referenceData γ b d z) w1 w2 w3 sep
  unfold doublingOuter
  rw [cylinderPoint_flp]
  refine sheet ?_ (annulusCylinderPosition_exterior hc.1 hc.2 q) (le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right sm (norm_nonneg _))))
  · simp only [doublingSheets, finiteDoublingField_reflection _ d _ (referenceData_reflected z)]
  · unfold doublingSheets
    split_ifs
    · rw [abs_neg]
    · exact le_rfl


end Steklov.Realization.Analytic
