module

public import SteklovLean.Realization.Analytic.NativeGlobalJacobiFiniteSum

@[expose] public section

/-! Genuine local-finite interchange for the native operator. The local
support condition is a neighborhood statement, not pointwise finiteness. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Filter

theorem filledDoublingNativeGlobalConjugatedJacobi_locally_finite {ι : Type*} {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (u : ι→(ℝ×ℝ)→ℝ) (p : ℝ×ℝ)
    (hreg : ∀ i, ContDiffAt ℝ 2 (u i) p)
    (s : Finset ι) (hlocal : ∀ᶠ q in nhds p, ∀ i, i∉s → u i q=0) :
    ContDiffAt ℝ 2 (fun q ↦ ∑' i, u i q) p ∧
    Summable (fun i ↦ filledDoublingNativeGlobalConjugatedJacobi hd0 hd (u i) p) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q ↦ ∑' i, u i q) p=
      ∑' i, filledDoublingNativeGlobalConjugatedJacobi hd0 hd (u i) p := by
  classical
  have he : (fun q ↦ ∑' i, u i q) =ᶠ[nhds p] (fun q ↦ ∑ i∈s,u i q) := by
    filter_upwards [hlocal] with q hq
    exact tsum_eq_sum (fun i hi ↦ hq i hi)
  have hfin : ContDiffAt ℝ 2 (fun q ↦ ∑ i∈s,u i q) p :=
    ContDiffAt.sum (fun i _ ↦ hreg i)
  have hsum : ContDiffAt ℝ 2 (fun q ↦ ∑' i,u i q) p := hfin.congr_of_eventuallyEq he
  have hzero (i : ι) (hi : i∉s) :
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd (u i) p=0 := by
    have hzi : u i =ᶠ[nhds p] (fun _ ↦ 0) := by
      filter_upwards [hlocal] with q hq
      exact hq i hi
    exact (filledDoublingNativeGlobalConjugatedJacobi_congr_nhds hd0 hd p hzi (hreg i)
      contDiffAt_const).trans (filledDoublingNativeGlobalConjugatedJacobi_zero hd0 hd p)
  refine ⟨hsum,?_,?_⟩
  · exact summable_of_ne_finset_zero (fun i hi ↦ hzero i hi)
  · exact (filledDoublingNativeGlobalConjugatedJacobi_congr_nhds hd0 hd p he hsum hfin).trans
      ((filledDoublingNativeGlobalConjugatedJacobi_finset_sum hd0 hd s u p
        (fun i _ ↦ hreg i)).trans (tsum_eq_sum hzero).symm)

end Steklov.Realization.Analytic
