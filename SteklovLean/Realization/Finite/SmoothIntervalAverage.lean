module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The partial derivative in the parameter variable of a smooth
integrand on a product neighborhood. -/
def averageParamDerivative (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem averageParamDerivative_smooth {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (averageParamDerivative f) (U ×ˢ V) := by
  exact (hf.fderiv_of_isOpen (hU.prod hV) (by simp)).clm_comp contDiffOn_const

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem averageParamDerivative_hasFDerivAt {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {x : E} {t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasFDerivAt (fun y => f (y,t)) (averageParamDerivative f (x,t)) x := by
  have hp : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    have he : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
        ContinuousLinearMap.inl ℝ E ℝ := by ext <;> rfl
    rw [← he]
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  exact ((hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hx,ht⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp x hp

/-- Differentiation under the integral over a compact time interval.
Local bounds follow from compactness of a parameter ball and the interval. -/
theorem intervalAverage_hasFDerivAt {U : Set E} {V : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hIV : Icc a b ⊆ V) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in Icc a b, f (y,t))
      (∫ t in Icc a b, averageParamDerivative f (x,t)) x := by
  have hdf := averageParamDerivative_smooth hU hV hf
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R := r/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRU : closedBall x R ⊆ U := (closedBall_subset_ball (by dsimp [R]; linarith)).trans hrU
  let μ := volume.restrict (Icc a b)
  have hcomp : IsCompact (closedBall x R ×ˢ Icc a b) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : closedBall x R ×ˢ Icc a b ⊆ U ×ˢ V :=
    fun _ h => ⟨hRU h.1,hIV h.2⟩
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn (hdf.continuousOn.mono hsub)
  have hmeas (g : E × ℝ → F) (hg : ContinuousOn g (U ×ˢ V))
      (y : E) (hy : y ∈ U) : AEStronglyMeasurable (fun t => g (y,t)) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy,hIV ht⟩)
  have hint : Integrable (fun t => f (x,t)) μ :=
    ContinuousOn.integrableOn_compact (isCompact_Icc : IsCompact (Icc a b))
      (hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx,hIV ht⟩))
  have hmeasD : AEStronglyMeasurable (fun t => averageParamDerivative f (x,t)) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    exact hdf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx,hIV ht⟩)
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := fun y t => f (y,t)) (F' := fun y t => averageParamDerivative f (y,t))
    (s := closedBall x R) (x₀ := x) (bound := fun _ => C)
    (closedBall_mem_nhds _ hR)
    (by filter_upwards [hU.mem_nhds hx] with y hy
        exact hmeas f hf.continuousOn y hy)
    hint hmeasD
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
        exact hC (y,t) ⟨hy,ht⟩)
    (integrable_const _)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
        exact averageParamDerivative_hasFDerivAt hU hV hf (hRU hy) (hIV ht))
  exact hh


/-- The compact-interval average of a smooth family is smooth. The
induction differentiates the genuine integral in the parameter variable. -/
theorem intervalAverage_contDiffOn {U : Set E} {V : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hIV : Icc a b ⊆ V) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in Icc a b, f (x,t)) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (intervalAverage_hasFDerivAt hU hV hIV hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hdf := averageParamDerivative_smooth hU hV hf
    have hi := ih (F := E →L[ℝ] F) hdf
    have he : EqOn (fderiv ℝ (fun x => ∫ t in Icc a b, f (x,t)))
        (fun x => ∫ t in Icc a b, averageParamDerivative f (x,t)) U :=
      fun x hx => (intervalAverage_hasFDerivAt hU hV hIV hf hx).fderiv
    have hd : DifferentiableOn ℝ (fun x => ∫ t in Icc a b, f (x,t)) U :=
      fun x hx => (intervalAverage_hasFDerivAt hU hV hIV hf hx).differentiableAt.differentiableWithinAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hd,by simp,hi.congr he⟩

end SteklovLean.Realization.Finite


