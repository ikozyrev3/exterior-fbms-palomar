module

public import SteklovLean.Realization.Finite.BoundaryCubicSeventhJointJets
public import SteklovLean.Realization.Finite.BoundaryPhysicalInverseGap

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual seventh-frequency residual remains C⁵ up to the physical
edge under any genuine smooth inverse of the spherical horizontal chart;
its first physical jet is the within-native jet composed with that inverse. -/
theorem boundaryPoleCubicSeventhResidual_physical_closed_germ {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hside : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) :
    let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
    let S : Set ℂ := {z | 0 ≤ z.re}
    let F : ℝ × ℝ → ℝ := fun q => boundaryPoleCubicSeventhResidual c q.1 q.2
    let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let P : ℂ → ℝ := fun z => F (W z)
    ∃ ε : ℝ, 0 < ε ∧ ContDiffOn ℝ 5 P (S ∩ Metric.ball 0 ε) ∧
      HasFDerivWithinAt P ((fderivWithin ℝ F H 0).comp (fderiv ℝ W 0)) S 0 := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let S : Set ℂ := {z | 0 ≤ z.re}
  let F : ℝ × ℝ → ℝ := fun q => boundaryPoleCubicSeventhResidual c q.1 q.2
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let P : ℂ → ℝ := fun z => F (W z)
  have hF : ContDiffOn ℝ 5 F H := boundaryPoleCubicSeventhResidual_closed_contDiffOn_five hc hc1
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hphys : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ (W z).1 ↔ 0 ≤ z.re := hpair.eventually hside
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0,
      ContDiffAt ℝ 5 W z ∧ (∀ᶠ y : ℂ in 𝓝 z, 0 ≤ y.re → 0 ≤ (W y).1) := by
    filter_upwards [(hW.of_le (show (5:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),hphys.eventually_nhds] with z hz hs
    refine ⟨hz,?_⟩
    filter_upwards [hs] with y hy hypos
    exact hy.mpr hypos
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hlocal
  have hreg : ContDiffOn ℝ 5 P (S ∩ Metric.ball 0 ε) := by
    intro z hz
    have hzloc := hεsub hz.2
    have hqside : W z ∈ H := (mem_of_mem_nhds hzloc.2) hz.1
    have hpre : W ⁻¹' H ∈ 𝓝[S ∩ Metric.ball 0 ε] z := by
      filter_upwards [hzloc.2.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyS
      exact hy hyS.1
    exact (hF (W z) hqside).comp_of_preimage_mem_nhdsWithin z hzloc.1.contDiffWithinAt hpre
  have hF0 : HasFDerivWithinAt F (fderivWithin ℝ F H 0) H 0 :=
    ((hF 0 (by change 0 ≤ (0:ℝ × ℝ).1; simp)).of_le (show (1:ℕ∞ω) ≤ 5 by norm_num)).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
  have hWder : HasFDerivAt W (fderiv ℝ W 0) 0 :=
    ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hpre : ∀ᶠ z : ℂ in 𝓝[S] 0, W z ∈ H := by
    filter_upwards [hphys.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    exact hz.mpr hs
  have hlim : Tendsto W (𝓝[S] 0) (𝓝[H] (W 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hWder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hpre⟩
  have hF0' : HasFDerivWithinAt F (fderivWithin ℝ F H 0) H (W 0) := by simpa [hW0] using hF0
  have hcomp := hF0'.comp_of_tendsto 0 hWder.hasFDerivWithinAt hlim
  exact ⟨ε,hε,hreg,by simpa [P,F,W,H,S,Function.comp_def] using hcomp⟩


end SteklovLean.Realization.Finite
