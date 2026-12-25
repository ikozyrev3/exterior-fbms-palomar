module

public import SteklovLean.Realization.Finite.BoundaryPhysicalHalfGap
public import SteklovLean.Realization.Finite.BoundarySmoothInverse
public import SteklovLean.Realization.Finite.HorizontalSmoothInverse

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual spherical horizontal map preserves the closed side of the
annulus boundary locally, including its continuation to the opposite side. -/
theorem nativeBoundaryHorizontal_local_preserves_side {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      (0 ≤ (nativeBoundaryHorizontal c θ w).1 ↔ 0 ≤ w.1) := by
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let T : ℝ × ℝ → ℝ × ℝ := fun w => q+w
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  have hH : ContDiffAt ℝ 2 H q :=
    ((articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst).of_le (by simp)
  have hHT : ContDiffAt ℝ 2 (fun w => H (T w)) 0 := by
    have hh : ContDiffAt ℝ 2 H (T 0) := by simpa [T] using hH
    exact hh.comp 0 (hT.of_le (by simp)).contDiffAt
  have he : (fun w => H (T w)) = nativeBoundaryHorizontal c θ := by
    funext w
    cases w
    rfl
  rw [he] at hHT
  have hdT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    simpa [T] using (hasFDerivAt_id (0:ℝ × ℝ)).const_add q
  have hdH : HasFDerivAt H (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (T 0) := by
    simpa [H,T,q] using articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
  have hd := hdH.comp 0 hdT
  have hd' : HasFDerivAt (nativeBoundaryHorizontal c θ)
      (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    change HasFDerivAt (fun w => H (T w)) _ 0 at hd
    rw [he] at hd
    simpa only [ContinuousLinearMap.comp_id] using hd
  have hdf := (hasFDerivAt_fst (𝕜 := ℝ) (p := nativeBoundaryHorizontal c θ 0)).comp 0 hd'
  change HasFDerivAt (fun w => (nativeBoundaryHorizontal c θ w).1) _ 0 at hdf
  have hdf' : fderiv ℝ (fun w => (nativeBoundaryHorizontal c θ w).1) 0 (1,0) = c := by
    rw [hdf.fderiv]
    simp
  have hz : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      w.1 = 0 → (nativeBoundaryHorizontal c θ w).1 = 0 := by
    filter_upwards [] with w hw
    change (articleActualAnnulusChart c θ 0 (Real.artanh c+w.1) (θ+w.2)).ofLp 0 = 0
    rw [hw,add_zero]
    exact articleActualAnnulusChart_boundary_axis hc hc1 θ 0 (θ+w.2)
  apply BoundaryIntrinsicFlux.preserves_side (p := (0:ℝ × ℝ)) rfl hHT.fst
  · rw [hdf']; exact hc
  · exact hz

/-- In the same neighborhood the actual open annulus and open horizontal
half-plane correspond exactly. -/
theorem nativeBoundaryHorizontal_local_preserves_open_side {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      (0 < (nativeBoundaryHorizontal c θ w).1 ↔ 0 < w.1) := by
  filter_upwards [nativeBoundaryHorizontal_local_preserves_side hc hc1 θ,
    nativeBoundaryHorizontal_interior_pos hc hc1 θ] with w hs hp
  constructor
  · intro hx
    have hw : 0 ≤ w.1 := hs.mp hx.le
    by_contra hn
    have hz : w.1 = 0 := le_antisymm (le_of_not_gt hn) hw
    have he : (nativeBoundaryHorizontal c θ w).1 = 0 := by
      change (articleActualAnnulusChart c θ 0 (Real.artanh c+w.1) (θ+w.2)).ofLp 0 = 0
      rw [hz,add_zero]
      exact articleActualAnnulusChart_boundary_axis hc hc1 θ 0 (θ+w.2)
    linarith
  · exact hp

/-- Native displacement recovered from the actual joint smooth inverse. -/
def nativeBoundaryPhysicalInverse (c θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  g ((c,θ),x) - (Real.artanh c,θ)

/-- The actual inverse is smooth at the centre, is a right inverse for the
horizontal projection, and preserves both closed and open physical sides. -/
theorem nativeBoundaryPhysicalInverse_exists {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0 ∧
      nativeBoundaryPhysicalInverse c θ g 0 = 0 ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 0,
        nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
        (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
        (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) := by
  obtain ⟨g,hg,hg0,hginv⟩ := articleHorizontalProjection_exists_joint_smooth_inverse (θ := θ) hc hc1
  let W := nativeBoundaryPhysicalInverse c θ g
  have hmap : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((c,θ),x)) := by fun_prop
  have hG : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => g ((c,θ),x)) 0 := by
    have hh := hg.comp (0:ℝ × ℝ) hmap.contDiffAt
    simpa only [Function.comp_def] using hh
  have hW : ContDiffAt ℝ ∞ W 0 := by
    exact hG.sub contDiffAt_const
  have hW0 : W 0 = 0 := by simp [W,nativeBoundaryPhysicalInverse,hg0]
  have ht : Tendsto W (𝓝 0) (𝓝 0) := by simpa only [hW0] using hW.continuousAt.tendsto
  have hproj : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (W x) = x := by
    have hp : Tendsto (fun x : ℝ × ℝ => ((c,θ),x)) (𝓝 0) (𝓝 ((c,θ),0)) := by
      simpa using hmap.continuous.continuousAt.tendsto (x := (0:ℝ × ℝ))
    filter_upwards [hp.eventually hginv] with x hx
    have hw : (Real.artanh c+(W x).1,θ+(W x).2) = g ((c,θ),x) := by
      dsimp [W,nativeBoundaryPhysicalInverse]
      ext <;> simp
    simpa [nativeBoundaryHorizontal,articleJointHorizontalProjection,hw] using hx
  refine ⟨g,hW,hW0,?_⟩
  filter_upwards [hproj,ht.eventually (nativeBoundaryHorizontal_local_preserves_side hc hc1 θ),
    ht.eventually (nativeBoundaryHorizontal_local_preserves_open_side hc hc1 θ)] with x hp hs ho
  rw [hp] at hs ho
  exact ⟨hp,hs.symm,ho.symm⟩

namespace BridgeScale


end BridgeScale

end SteklovLean.Realization.Finite


