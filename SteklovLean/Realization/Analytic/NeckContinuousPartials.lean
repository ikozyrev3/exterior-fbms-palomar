module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public section

/-! Genuine multivariate regularity from continuous actual coordinate derivatives on open subsets. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic.Neck
open Set

def realCoordinateDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ+b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem hasStrictFDerivAt_of_continuous_coordinate_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (df₁ : ∀ p ∈ U, HasDerivAt (fun x => f (x,p.2)) (g p) p.1)
    (df₂ : ∀ p ∈ U, HasDerivAt (fun y => f (p.1,y)) (h p) p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) : HasStrictFDerivAt f (realCoordinateDifferential (g p) (h p)) p := by
  have h0 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun x y => f (x,y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (g (x,y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (h (x,y)))
    (by filter_upwards [hU.mem_nhds hp] with q hq; exact (df₁ q hq).hasFDerivAt)
    (by filter_upwards [hU.mem_nhds hp] with q hq; exact (df₂ q hq).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp ((hg p hp).continuousAt (hU.mem_nhds hp)))
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp ((hh p hp).continuousAt (hU.mem_nhds hp)))
  have h1 : HasStrictFDerivAt f
      ((ContinuousLinearMap.toSpanSingleton ℝ (g p)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (h p))) p := by
    simpa only [Function.uncurry_def] using! h0
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (g p)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (h p)) = realCoordinateDifferential (g p) (h p) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.1*g p+v.2*h p = g p*v.1+h p*v.2
    ring
  rw [he] at h1
  exact h1

theorem contDiffOn_one_of_continuous_coordinate_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f g h : ℝ × ℝ → ℝ} (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (df₁ : ∀ p ∈ U, HasDerivAt (fun x => f (x,p.2)) (g p) p.1)
    (df₂ : ∀ p ∈ U, HasDerivAt (fun y => f (p.1,y)) (h p) p.2) : ContDiffOn ℝ 1 f U := by
  have hd (p : ℝ × ℝ) (hp : p ∈ U) :=
    (hasStrictFDerivAt_of_continuous_coordinate_partials hU hg hh df₁ df₂ hp).hasFDerivAt
  rw [show (1 : ℕ∞ω) = 0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (fun p => realCoordinateDifferential (g p) (h p)) U :=
    (hg.smul continuousOn_const).add (hh.smul continuousOn_const)
  apply hc.congr
  intro p hp
  exact (hd p hp).fderiv

theorem contDiffOn_two_of_continuous_coordinate_seconds {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f g h rr ra ar aa : ℝ × ℝ → ℝ}
    (hrr : ContinuousOn rr U) (hra : ContinuousOn ra U)
    (har : ContinuousOn ar U) (haa : ContinuousOn aa U)
    (df₁ : ∀ p ∈ U, HasDerivAt (fun x => f (x,p.2)) (g p) p.1)
    (df₂ : ∀ p ∈ U, HasDerivAt (fun y => f (p.1,y)) (h p) p.2)
    (dg₁ : ∀ p ∈ U, HasDerivAt (fun x => g (x,p.2)) (rr p) p.1)
    (dg₂ : ∀ p ∈ U, HasDerivAt (fun y => g (p.1,y)) (ra p) p.2)
    (dh₁ : ∀ p ∈ U, HasDerivAt (fun x => h (x,p.2)) (ar p) p.1)
    (dh₂ : ∀ p ∈ U, HasDerivAt (fun y => h (p.1,y)) (aa p) p.2) : ContDiffOn ℝ 2 f U := by
  have hg := contDiffOn_one_of_continuous_coordinate_partials hU hrr hra dg₁ dg₂
  have hh := contDiffOn_one_of_continuous_coordinate_partials hU har haa dh₁ dh₂
  have hd (p : ℝ × ℝ) (hp : p ∈ U) :=
    (hasStrictFDerivAt_of_continuous_coordinate_partials hU hg.continuousOn hh.continuousOn df₁ df₂ hp).hasFDerivAt
  rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ((hg.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add (hh.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr
  intro p hp
  exact (hd p hp).fderiv

end Steklov.Realization.Analytic.Neck
