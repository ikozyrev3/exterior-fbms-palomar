module

public import SteklovLean.Realization.Finite.NativeTwoPointCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The ORIGINAL two-interior-pole field is uniformly bounded on every
compact four-coordinate off-diagonal, uniformly in the native base angle. -/
theorem criticalInteriorOffDiagonal_uniform_bound
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ∀ base : AddCircle (2*Real.pi),
      |interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
        (realizationCriticalHeight d+z.1.1) (realizationCriticalHeight d+z.1.2) z.2.1 z.2.2| ≤ B := by
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      |interiorFlatLogTarget z.1.1 z.1.2 z.2.1 z.2.2|) K := by
    intro z hz
    have hh := (interiorFlatLogTarget_contDiffAt ((z.1.1,z.2.1),(z.1.2,z.2.2)) (hsep z hz)).continuousAt
    have hm : ContinuousAt (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((y.1.1,y.2.1),(y.1.2,y.2.2))) z := by fun_prop
    exact (hh.comp (f := fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((y.1.1,y.2.1),(y.1.2,y.2.2))) hm).abs.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  obtain ⟨C,hC,hbound⟩ := interiorCylinderTwoAnglePullback_mixed_critical_compact_bound 0 0 0 0 hK hsep
  have ht : Tendsto (fun d : ℝ => C*((1+realizationCriticalHeight d)*d^(20 : ℕ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using realizationCriticalHeight_weighted_tendsto_zero.const_mul C
  refine ⟨max B 0+1,by positivity,?_⟩
  filter_upwards [hbound,ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with d hd hs
  intro z hz base
  have he := hd z hz base
  simp only [fourCoordinateMixedDerivative,iteratedDeriv_zero] at he
  have hb := hB (mem_image_of_mem _ hz)
  have ha := abs_add_le
    (interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
      (realizationCriticalHeight d+z.1.1) (realizationCriticalHeight d+z.1.2) z.2.1 z.2.2-
      interiorFlatLogTarget z.1.1 z.1.2 z.2.1 z.2.2)
    (interiorFlatLogTarget z.1.1 z.1.2 z.2.1 z.2.2)
  simp only [sub_add_cancel] at ha
  rw [← mul_assoc] at hs
  linarith [le_max_left B 0]

/-- The original interior-to-interior HEIGHT interaction therefore has an
O(d) estimate, uniform on compact separated source/evaluation coordinates. -/
theorem criticalInteriorOffDiagonal_height_linear_rate
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ∀ base : AddCircle (2*Real.pi),
      |d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
        (realizationCriticalHeight d+z.1.1) (realizationCriticalHeight d+z.1.2) z.2.1 z.2.2| ≤ B*d := by
  obtain ⟨B,hB,hbound⟩ := criticalInteriorOffDiagonal_uniform_bound hK hsep
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hd hdpos
  intro z hz base
  have hp : 0 < d := hdpos
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hd z hz base) hp.le).trans_eq (mul_comm d B)

/-- Exact native-field version, retaining the actual strict source carrier
and observation carrier. Complex separation proves native noncoincidence. -/
theorem criticalInteriorOffDiagonal_native_height_linear_rate
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ∀ base : AddCircle (2*Real.pi),
      ∀ ht : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+z.1.1,
      ∀ hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+z.1.2,
      |d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        (twoPointNativePole (realizationCriticalParameter d) (base+(z.2.2 : AddCircle (2*Real.pi)))
          (realizationCriticalHeight d+z.1.2) hs)
        (twoPointNativeEvaluation (realizationCriticalParameter d) base
          (realizationCriticalHeight d+z.1.1) ht z.2.1)| ≤ B*d := by
  obtain ⟨B,hB,hbound⟩ := criticalInteriorOffDiagonal_height_linear_rate hK hsep
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with d hd
  intro z hz base ht hs
  have hn := (twoAngleComplexPoints_ne_iff_relative
    (realizationCriticalHeight d+z.1.1) (realizationCriticalHeight d+z.1.2) z.2.1 z.2.2).mpr
    (relativeComplexPoints_translate_ne (realizationCriticalHeight d) z.1.1 z.1.2 (z.2.1-z.2.2)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp (hsep z hz)))
  rw [interiorCylinderPoleFieldExtension,dite_eq_right (twoAngleNativeEvaluation_ne base ht hs hn),
    ← interiorCylinderTwoAnglePullback_eq_native base ht hs hn]
  exact hd z hz base

end SteklovLean.Realization.Finite


