module

public import SteklovLean.Realization.Finite.StackingFullRegularity
public import SteklovLean.Realization.Finite.StackingFullSeparation

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Upgrade ANY actual full IFT family through the proved nondegenerate
base, retaining that SAME family rather than choosing another solution. -/
theorem stackingFullFamily_eventually_smooth (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta)
    (E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
    (hE : HasFDerivAt (fun p => stackingFullMatchingMap n m v q 0 (0,p)) E.toContinuousLinearMap (x,Y))
    (psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m))
    (hpsi : psi 0 = (x,Y)) (hsmooth : ContDiffAt ℝ ∞ psi 0)
    (hsol : ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m), stackingFullMatchingMap n m v q t.2 (t.1,psi t) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m), ContDiffAt ℝ ∞ psi t := by
  have hpair : ContinuousAt (fun t => (t,psi t)) 0 := continuousAt_id.prodMk hsmooth.continuousAt
  have hnd := stackingFullImplicitMap_eventually_nondegenerate n m v q x Y delta hd hsep E hE
  have hnd' : ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m),
      ∃ e : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
          (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)),
        HasFDerivAt (fun p => stackingFullImplicitMap n m v q (t,p)) e.toContinuousLinearMap (psi t) := by
    have hh := hnd
    rw [← hpsi] at hh
    exact hpair.eventually hh
  have hc1 : ContDiffAt ℝ 1 psi 0 := hsmooth.of_le (by simp)
  have hbase : stackingPhaseMetricSeparated n m v (psi 0).1 delta := by simpa only [hpsi] using hsep
  have hgeom := stackingPhaseMetricSeparated_family 0 n m v (fun t => (psi t).1)
    hsmooth.continuousAt.fst delta hd hbase
  have hdata := hsol.and (hgeom.and ((hc1.eventually (by simp)).and hnd'))
  obtain ⟨U,hU,hopen,hmem⟩ := mem_nhds_iff.mp hdata
  filter_upwards [hopen.mem_nhds hmem] with t ht
  have hh := hU ht
  obtain ⟨e,he⟩ := hh.2.2.2
  have hnear : ∀ᶠ z in 𝓝 t, stackingFullImplicitMap n m v q (z,psi z) = 0 := by
    filter_upwards [hopen.mem_nhds ht] with z hz
    exact (hU hz).1
  exact stackingFullImplicit_solution_contDiffAt n m v q psi t hh.2.2.1.continuousAt
    (delta/2) (half_pos hd) hh.2.1 hh.1 hnear e he


end SteklovLean.Realization.Finite
