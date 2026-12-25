module

public import SteklovLean.Realization.Finite.BoundaryCubicExplicitPhysicalJet
public import SteklovLean.Realization.Finite.BoundaryCubicFixedPhysical
public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalAssembly
public import SteklovLean.Realization.Finite.BoundaryPowerFixedPhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The exact original cubic series estimate in any supplied physical inverse. -/
theorem boundaryPoleCubicSeries_fixedPhysical_centered_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) :
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let G := fun z : ℂ => boundaryPoleCubicSeries c (W z).1 (W z).2
      ∃ L : ℂ →L[ℝ] ℝ, HasFDerivWithinAt G L {z : ℂ | 0 ≤ z.re} 0 ∧
        ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 →
          PhysicalQuadraticLogHolder k α (physicalCentered G L) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let S : Set ℂ := {z | 0 ≤ z.re}
  let F7 : ℝ × ℝ → ℝ := fun q => boundaryPoleCubicSeventhResidual c q.1 q.2
  let G : ℂ → ℝ := fun z => boundaryPoleCubicSeries c (W z).1 (W z).2
  let T3 : ℂ → ℝ := fun z => -boundaryCubicPrincipalCoefficient c (Real.artanh c+(W z).1) *
    boundaryDampedCosinePowerSeries 3 (W z).1 (W z).2
  let Q3 : ℂ → ℝ := fun z => -boundaryCubicPrincipalCoefficient c (Real.artanh c+(W z).1) *
    (boundaryDampedCosinePowerSeries 3 0 0-boundaryDampedSquareSeries 0 0*(W z).1)
  let T4 : ℂ → ℝ := fun z => boundaryCubicFourthCoefficient c (Real.artanh c+(W z).1) *
    boundaryDampedCosinePowerSeries 4 (W z).1 (W z).2
  let Q4 : ℂ → ℝ := fun z => boundaryCubicFourthCoefficient c (Real.artanh c+(W z).1) *
    (boundaryDampedCosinePowerSeries 4 0 0 + fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 4 q.1 q.2) H 0 (W z))
  let T5 : ℂ → ℝ := fun z => boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+(W z).1) *
    boundaryDampedCosinePowerSeries 5 (W z).1 (W z).2
  let Q5 : ℂ → ℝ := fun z => boundaryCubicFifthPrincipalCoefficient c (Real.artanh c+(W z).1) *
    (boundaryDampedCosinePowerSeries 5 0 0 + fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 5 q.1 q.2) H 0 (W z))
  let T6 : ℂ → ℝ := fun z => boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+(W z).1) *
    boundaryDampedCosinePowerSeries 6 (W z).1 (W z).2
  let Q6 : ℂ → ℝ := fun z => boundaryCubicSixthPrincipalCoefficient c (Real.artanh c+(W z).1) *
    (boundaryDampedCosinePowerSeries 6 0 0 + fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 6 q.1 q.2) H 0 (W z))
  let T7 : ℂ → ℝ := fun z => F7 (W z)
  let L7 : ℂ →L[ℝ] ℝ := (fderivWithin ℝ F7 H 0).comp (fderiv ℝ W 0)
  let T : ℂ → ℝ := T3+T4+T5+T6+T7
  let L : ℂ →L[ℝ] ℝ := fderiv ℝ Q3 0+fderiv ℝ Q4 0+fderiv ℝ Q5 0+fderiv ℝ Q6 0+L7
  have h4smooth : ContDiff ℝ ∞ (boundaryCubicFourthCoefficient c) := by
    unfold boundaryCubicFourthCoefficient boundaryCubicPrincipalCoefficient
    exact (contDiff_const.mul (contDiff_const.sub radialW_contDiff)).add
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul radialW_contDiff)))
  have h56smooth := boundaryCubicFifthSixthPrincipalCoefficient_contDiff c
  have h3 := boundaryCubicPrincipalMode_fixedPhysical_centered_closed_holder hc hc1 θ g hg hg0 hgeom
  have h4 := boundaryPowerMode_fixedPhysical_centered_closed_holder (m := 2) (by omega)
    (boundaryCubicFourthCoefficient c) h4smooth hc hc1 θ g hg hg0 hgeom
  have h5 := boundaryPowerMode_fixedPhysical_centered_closed_holder (m := 3) (by omega)
    (boundaryCubicFifthPrincipalCoefficient c) h56smooth.1 hc hc1 θ g hg hg0 hgeom
  have h6 := boundaryPowerMode_fixedPhysical_centered_closed_holder (m := 4) (by omega)
    (boundaryCubicSixthPrincipalCoefficient c) h56smooth.2 hc hc1 θ g hg hg0 hgeom
  have h7 := boundaryPoleCubicSeventhResidual_fixedPhysical_centered_quadratic_holder hc hc1 θ g hg hg0 hgeom
  obtain ⟨δ₇,hδ₇,hreg₇,hder₇⟩ := boundaryPoleCubicSeventhResidual_physical_closed_germ hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => hx.2.1))
  have hsumder : HasFDerivWithinAt T L S 0 := by
    exact ((((h3.1.add h4.1).add h5.1).add h6.1).add hder₇)
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hphys : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → 0 ≤ (W z).1 := by
    filter_upwards [hpair.eventually hgeom] with z hz hside
    exact hz.2.1.mpr hside
  have heq : G =ᶠ[𝓝[S] 0] T := by
    filter_upwards [hphys.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hside
    have hp : 0 ≤ (W z).1 := hz hside
    change boundaryPoleCubicSeries c (W z).1 (W z).2 = _
    rw [boundaryPoleCubicSeries_fourth_decomposition hc hc1 hp,
      boundaryPoleCubicFifthResidual_sixth_decomposition hc hc1 hp]
    dsimp [T,T3,T4,T5,T6,T7,F7]
    ring
  have heq0 : G 0 = T 0 := heq.eq_of_nhdsWithin (by simp [S])
  refine ⟨L,hsumder.congr_of_eventuallyEq heq heq0,?_⟩
  intro k hk α hα hα1
  have hb3 : PhysicalQuadraticLogHolder k α (physicalCentered T3 (fderiv ℝ Q3 0)) := h3.2 k α hα hα1
  have hb4 : PhysicalQuadraticLogHolder k α (physicalCentered T4 (fderiv ℝ Q4 0)) := h4.2 k α hα hα1
  have hb5 : PhysicalQuadraticLogHolder k α (physicalCentered T5 (fderiv ℝ Q5 0)) := h5.2 k α hα hα1
  have hb6 : PhysicalQuadraticLogHolder k α (physicalCentered T6 (fderiv ℝ Q6 0)) := h6.2 k α hα hα1
  have hb7 : PhysicalQuadraticLogHolder k α (physicalCentered T7 L7) :=
    physicalQuadraticLogHolder_of_quadratic (h7 k hk α hα hα1)
  have hsum : PhysicalQuadraticLogHolder k α (physicalCentered T L) := by
    dsimp only [T,L]
    rw [physicalCentered_add,physicalCentered_add,physicalCentered_add,physicalCentered_add]
    exact physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add
      (physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add hb3 hb4) hb5) hb6) hb7
  obtain ⟨ε,C,hε,hC,hbound⟩ := hsum
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp heq)
  refine ⟨min ε (δ/3),C,lt_min hε (by positivity),hC,?_⟩
  intro r hr hre
  have hb := hbound r hr (hre.trans_le (min_le_left _ _))
  let D := complexHalfAnnulus r (2*r)
  have hEqOn : EqOn (physicalCentered T L) (physicalCentered G L) D := by
    intro z hz
    have hzδ : dist z 0 < δ := by
      have hh := hz.1.2
      have hrδ := hre.trans_le (min_le_right ε (δ/3))
      simpa [dist_zero_right] using (show ‖z‖ < δ by linarith)
    have hzEq : G z = T z := hnear hzδ hz.2
    simp [physicalCentered,hzEq,heq0]
  have hnorm := congrArg ENNReal.toReal (eScaledHolderNorm_congr D k α r hEqOn)
  refine ⟨hb.1.congr hEqOn,?_⟩
  change scaledHolderNorm D k α r (physicalCentered G L) ≤ _
  change scaledHolderNorm D k α r (physicalCentered T L) =
    scaledHolderNorm D k α r (physicalCentered G L) at hnorm
  rw [← hnorm]
  exact hb.2


theorem boundaryPoleCubicSeries_fixedPhysical_explicitJet_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) :
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let G := fun z : ℂ => boundaryPoleCubicSeries c (W z).1 (W z).2
      let L := ((∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) •
        ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ W 0)
      HasFDerivWithinAt G L {z : ℂ | 0 ≤ z.re} 0 ∧
        ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 →
          PhysicalQuadraticLogHolder k α (physicalCentered G L) := by
  dsimp only
  obtain ⟨L,hL,hbound⟩ := boundaryPoleCubicSeries_fixedPhysical_centered_closed_holder hc hc1 θ g hg hg0 hgeom
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let S : Set ℂ := {z | 0 ≤ z.re}
  let G : ℂ → ℝ := fun z => boundaryPoleCubicSeries c (W z).1 (W z).2
  let J : (ℝ × ℝ) →L[ℝ] ℝ :=
    (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hside : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → 0 ≤ (W z).1 := by
    filter_upwards [hpair.eventually hgeom] with z hz hpos
    exact hz.2.1.mpr hpos
  have hWder : HasFDerivAt W (fderiv ℝ W 0) 0 :=
    ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hpre : ∀ᶠ z : ℂ in 𝓝[S] 0, W z ∈ H := by
    filter_upwards [hside.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    exact hz hs
  have hlim : Tendsto W (𝓝[S] 0) (𝓝[H] (W 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hWder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hpre⟩
  have hnat : HasFDerivWithinAt (fun q : ℝ × ℝ => boundaryPoleCubicSeries c q.1 q.2) J H (W 0) := by
    simpa [hW0,J,H] using boundaryPoleCubicSeries_center_hasFDerivWithinAt hc hc1
  have hG : HasFDerivWithinAt G (J.comp (fderiv ℝ W 0)) S 0 := by
    exact hnat.comp_of_tendsto 0 hWder.hasFDerivWithinAt hlim
  have hS : UniqueDiffWithinAt ℝ S 0 := by
    have hT := complexClosedHalfDisk_uniqueDiffOn (r := 1) (by norm_num : (0:ℝ)<1)
    have h0 : (0:ℂ) ∈ complexClosedHalfDisk 1 := by simp [complexClosedHalfDisk]
    exact (hT 0 h0).mono inter_subset_right
  have hEq : L = J.comp (fderiv ℝ W 0) := (hL.fderivWithin hS).symm.trans (hG.fderivWithin hS)
  rw [← hEq]
  exact ⟨hL,hbound⟩

/-- The physical estimate uses exactly the native radial subtraction in the
boundary-pole first-jet identity, including the nonlinear physical inverse. -/
theorem boundaryPoleCubicSeries_fixedPhysical_nativeRadial_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) :
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let R := fun z : ℂ => boundaryPoleCubicSeries c (W z).1 (W z).2 -
        boundaryPoleCubicSeries c 0 0 -
        (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k)*(W z).1
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 →
        PhysicalQuadraticLogHolder k α R := by
  dsimp only
  obtain ⟨hG,hbound⟩ := boundaryPoleCubicSeries_fixedPhysical_explicitJet_closed_holder hc hc1 θ g hg hg0 hgeom
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let G : ℂ → ℝ := fun z => boundaryPoleCubicSeries c (W z).1 (W z).2
  let D : ℝ := ∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k
  let J : (ℝ × ℝ) →L[ℝ] ℝ := D • ContinuousLinearMap.fst ℝ ℝ ℝ
  let L : ℂ →L[ℝ] ℝ := J.comp (fderiv ℝ W 0)
  let Q : ℂ → ℝ := fun z => -D*(W z).1
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hQ : ContDiffAt ℝ ∞ Q 0 := contDiffAt_const.mul hW.fst
  have hQ0 : Q 0 = 0 := by simp [Q,hW0]
  have hQder : fderiv ℝ Q 0 = -L := by
    have hWd : HasFDerivAt W (fderiv ℝ W 0) 0 :=
      ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := ((-J).hasFDerivAt.comp 0 hWd).fderiv
    have he : Q = (-J) ∘ W := by
      funext z
      simp [Q,J,smul_eq_mul,Function.comp_def]
    rw [he,hh]
    ext z
    simp [L]
  intro k hk α hα hα1
  have h1 : PhysicalQuadraticLogHolder k α (physicalCentered G L) := hbound k hk α hα hα1
  have h2 : PhysicalQuadraticLogHolder k α (centeredAffineRemainder Q) :=
    physicalQuadraticLogHolder_of_quadratic (smoothGerm_centered_closed_halfAnnulus_holder Q hQ k hα hα1)
  have hh := physicalQuadraticLogHolder_add h1 h2
  have he : physicalCentered G L + centeredAffineRemainder Q =
      (fun z : ℂ => boundaryPoleCubicSeries c (W z).1 (W z).2 -
        boundaryPoleCubicSeries c 0 0 - D*(W z).1) := by
    funext z
    dsimp [physicalCentered,centeredAffineRemainder]
    rw [hQ0,hQder]
    simp only [add_zero,neg_apply,Pi.add_apply]
    have hG0 : G 0 = boundaryPoleCubicSeries c 0 0 := by simp [G,hW0]
    rw [hG0]
    dsimp [G,Q]
    ring
  rw [he] at hh
  exact hh


end SteklovLean.Realization.Finite
