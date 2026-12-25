module

public import SteklovLean.Realization.Finite.NativeExternalCentre
public import SteklovLean.Realization.Finite.ShrinkingNativeLogJets

@[expose] public section

/-! The external-centre estimate for the actual critical-height error. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The scalar and parameter of the actual nonreflected error in the
normalized critical coordinates. -/
def criticalNativeErrorScale (d : ℝ) : ℝ :=
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  Real.exp (-2*T) * (1+(T-Real.artanh c+c⁻¹))

def criticalNativeErrorParameter (d : ℝ) : ℝ × ℝ :=
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let a := T-Real.artanh c+c⁻¹
  (Real.exp (-2*T), a/(1+a))

/-- On a punctured native patch the actual nonreflected error minus its
scaled smooth affine jet has the quadratic logarithmic Hölder bound. -/
theorem exists_nativeCriticalNonreflected_externalCentre_holder_bound (k : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ Λ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s t : Set ArticlePoleCoordinates,
      IsOpen s → Convex ℝ s → s ⊆ t → Convex ℝ t → t ⊆ K →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) →
      ∀ z ∈ t, (∀ x ∈ t, dist x z ≤ 2*r) →
      (∀ q ∈ s, κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ 1 ∧
        ‖articlePoleRelativePlaneCLM q‖ ≤ Λ*r ∧
        Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
          Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I)) →
      let p := criticalNativeErrorParameter d
      let b := criticalNativeErrorScale d
      let f := fun x => nativeCriticalNonreflectedError d x -
        b * (nativeScaledRemainder p z + fderiv ℝ (nativeScaledRemainder p) z (x-z))
      ScaledHolder.MemScaledHolder s k α r f ∧
      ScaledHolder.scaledHolderNorm s k α r f ≤
        C * (1+realizationCriticalHeight d) * d^20 *
          (1+|Real.log κ|+|Real.log r|)*r^2 := by
  obtain ⟨A,hA,ha⟩ := exists_nativeError_externalCentre_holder_bound k hK
    (Λ := Λ) hκ hα hα1
  refine ⟨3*A, by positivity, ?_⟩
  filter_upwards [nonreflectedCriticalParameters_eventually, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hp hd hd1
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,hd1⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd
  intro r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist hsep
  dsimp only
  let p := criticalNativeErrorParameter d
  let b := criticalNativeErrorScale d
  have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := hp.2.2.1
  have hb : 0 ≤ b := hp.2.2.2.1
  have hb' : b ≤ 3*(1+realizationCriticalHeight d)*d^20 := hp.2.2.2.2
  obtain ⟨hm,hn⟩ := ha p hp' r hr hr1 s t hs hcs hst hct ht hdiam z hz hdist hsep
  have he : EqOn (fun x => b • nativeErrorWithSmoothJetRemoved p z x)
      (fun x => nativeCriticalNonreflectedError d x -
        b * (nativeScaledRemainder p z + fderiv ℝ (nativeScaledRemainder p) z (x-z))) s := by
    intro x hx
    have hne := (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp (hsep x hx).2.2.2
    have hh := interiorNonreflectedError_eq_normalized hc.1 hc.2 hcrit
      (realizationCriticalHeight d) x.1.1 x.1.2 (x.2.1-x.2.2) hp.2.1 hne
    change nativeCriticalNonreflectedError d x = b * nativeScaledError p x at hh
    dsimp only [Pi.smul_apply, smul_eq_mul, nativeErrorWithSmoothJetRemoved]
    rw [hh]
    ring
  have hm' := (hm.const_smul hs.uniqueDiffOn b).congr he
  refine ⟨hm', ?_⟩
  have hn' := congrArg ENNReal.toReal
    (ScaledHolder.eScaledHolderNorm_congr s k α r he)
  change ScaledHolder.scaledHolderNorm s k α r
    (b • nativeErrorWithSmoothJetRemoved p z) = _ at hn'
  rw [ScaledHolder.scaledHolderNorm_smul s hs.uniqueDiffOn hm b, Real.norm_eq_abs,
    abs_of_nonneg hb] at hn'
  change b * ScaledHolder.scaledHolderNorm s k α r (nativeErrorWithSmoothJetRemoved p z) =
    ScaledHolder.scaledHolderNorm s k α r
      (fun x => nativeCriticalNonreflectedError d x -
        b * (nativeScaledRemainder p z + fderiv ℝ (nativeScaledRemainder p) z (x-z))) at hn'
  change ScaledHolder.scaledHolderNorm s k α r
      (fun x => nativeCriticalNonreflectedError d x -
        b * (nativeScaledRemainder p z + fderiv ℝ (nativeScaledRemainder p) z (x-z))) ≤ _
  rw [← hn']
  have hL : 0 ≤ (1+|Real.log κ|+|Real.log r|)*r^2 := by positivity
  calc
    _ ≤ b * (A * (1+|Real.log κ|+|Real.log r|)*r^2) :=
      mul_le_mul_of_nonneg_left hn hb
    _ ≤ (3*(1+realizationCriticalHeight d)*d^20) *
        (A * (1+|Real.log κ|+|Real.log r|)*r^2) :=
      mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = _ := by ring

end SteklovLean.Realization.Finite


