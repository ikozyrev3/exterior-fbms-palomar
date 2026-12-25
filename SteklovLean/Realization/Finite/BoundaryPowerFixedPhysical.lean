module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalCoefficient
public import SteklovLean.Realization.Finite.BoundaryPowerPhysicalCoefficient

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The weighted mode estimate holds in any supplied actual physical inverse. -/
theorem boundaryPowerCoefficient_centered_fixedPhysical_holder
    {m : ℕ} (hm : 2 ≤ m) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) :
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let P := fun z : ℂ => a (Real.artanh c+(W z).1) *
        (boundaryPowerCenteredCosine m) (W z)
      ∀ (k : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ r : ℝ, 0 < r → r < ε →
          MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ C*r^2*(1+|Real.log r|) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let Q : ℂ → ℝ := fun z => a (Real.artanh c+(W z).1)
  let P : ℂ → ℝ := fun z => (boundaryPowerCenteredCosine m) (W z)
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hQ : ContDiffAt ℝ ∞ Q 0 :=
    ha.contDiffAt.comp 0 (contDiffAt_const.add hW.fst)
  intro k α hα hα1
  obtain ⟨hcjets,_,hcclosed,_⟩ := boundaryPowerCentered_native_quadratic_jets hm
  obtain ⟨B,hB,hjets⟩ := nativeQuadratic_physical_jets (boundaryPowerCenteredCosine m) hcjets hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)) (k+1)
  have hs := nativeQuadratic_physical_halfAnnulus_contDiff (boundaryPowerCenteredCosine m) hcclosed hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) (k+1)
  exact smoothGerm_mul_quadraticLog_closed_holder Q P hQ k hα hα1 hB hjets hs

/-- The entire smooth-coefficient inverse-power term is centered by its genuine physical first jet. -/
theorem boundaryPowerMode_fixedPhysical_centered_closed_holder
    {m : ℕ} (hm : 2 ≤ m) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) :
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let T := fun z : ℂ => a (Real.artanh c+(W z).1) *
        boundaryDampedCosinePowerSeries (m+2) (W z).1 (W z).2
      let Q := fun z : ℂ => a (Real.artanh c+(W z).1) *
        (boundaryDampedCosinePowerSeries (m+2) 0 0 + fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2) {q | 0 ≤ q.1} 0 (W z))
      HasFDerivWithinAt T (fderiv ℝ Q 0) {z : ℂ | 0 ≤ z.re} 0 ∧
      ∀ (k : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ r : ℝ, 0 < r → r < ε →
          MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (fun z => T z-(T 0+fderiv ℝ Q 0 z)) ∧
          scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => T z-(T 0+fderiv ℝ Q 0 z)) ≤
            C*r^2*(1+|Real.log r|) := by
  dsimp only
  have hweighted := boundaryPowerCoefficient_centered_fixedPhysical_holder hm a ha hc hc1 θ g hg hg0 hgeom
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let S : Set ℂ := {z | 0 ≤ z.re}
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let A : ℂ → ℝ := fun z => a (Real.artanh c+(W z).1)
  let R : ℂ → ℝ := fun z => A z*(boundaryPowerCenteredCosine m) (W z)
  let Q : ℂ → ℝ := fun z => A z*(boundaryDampedCosinePowerSeries (m+2) 0 0 + fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2) {q | 0 ≤ q.1} 0 (W z))
  let T : ℂ → ℝ := fun z => A z*boundaryDampedCosinePowerSeries (m+2) (W z).1 (W z).2
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hA : ContDiffAt ℝ ∞ A 0 :=
    ha.contDiffAt.comp 0 (contDiffAt_const.add hW.fst)
  have hQ : ContDiffAt ℝ ∞ Q 0 := hA.mul
    (contDiffAt_const.add ((fderivWithin ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2) H 0).contDiff.contDiffAt.comp 0 hW))
  have hR0 : R 0 = 0 := by simp [R,boundaryPowerCenteredCosine,nativeCenteredAffine,hW0]
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hphys : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ (W z).1 ↔ 0 ≤ z.re :=
    hpair.eventually (hgeom.mono (fun _ hx => hx.2.1))
  have hWder : HasFDerivAt W (fderiv ℝ W 0) 0 :=
    ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hpre : ∀ᶠ z : ℂ in 𝓝[S] 0, W z ∈ H := by
    filter_upwards [hphys.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hs
    exact hz.mpr hs
  have hlim : Tendsto W (𝓝[S] 0) (𝓝[H] (W 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hWder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hpre⟩
  have hE : HasFDerivWithinAt (boundaryPowerCenteredCosine m) (0 : (ℝ × ℝ) →L[ℝ] ℝ) H (W 0) := by
    simpa [hW0,H] using boundaryPowerCenteredCosine_center_hasFDerivWithinAt hm
  have hEcomp := hE.comp_of_tendsto 0 hWder.hasFDerivWithinAt hlim
  have hAder : HasFDerivAt A (fderiv ℝ A 0) 0 :=
    ((hA.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hRder : HasFDerivWithinAt R (0 : ℂ →L[ℝ] ℝ) S 0 := by
    have hh := hAder.hasFDerivWithinAt.mul hEcomp
    convert hh using 1 <;> ext z <;> simp [R,hW0,boundaryPowerCenteredCosine,nativeCenteredAffine,Function.comp_def]
  have hT : T = fun z => R z+Q z := by
    funext z
    dsimp [T,R,Q,A,boundaryPowerCenteredCosine,nativeCenteredAffine]
    ring
  have hT0 : T 0 = Q 0 := by rw [hT]; simp [hR0]
  have hQder : HasFDerivAt Q (fderiv ℝ Q 0) 0 :=
    ((hQ.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hTder : HasFDerivWithinAt T (fderiv ℝ Q 0) S 0 := by
    have hh := hRder.add hQder.hasFDerivWithinAt
    have he : T = R+Q := by funext z; exact congrFun hT z
    rw [he]
    simpa only [zero_add] using hh
  refine ⟨hTder,?_⟩
  intro k α hα hα1
  obtain ⟨ε₁,C₁,hε₁,hC₁,hR⟩ := hweighted k α hα hα1
  obtain ⟨ε₂,C₂,hε₂,hC₂,hQbound⟩ := smoothGerm_centered_closed_halfAnnulus_holder Q hQ k hα hα1
  refine ⟨min ε₁ ε₂,C₁+C₂,lt_min hε₁ hε₂,by positivity,?_⟩
  intro r hr hre
  have h1 := hR r hr (hre.trans_le (min_le_left _ _))
  have h2 := hQbound r hr (hre.trans_le (min_le_right _ _))
  let D := complexHalfAnnulus r (2*r)
  have hD : UniqueDiffOn ℝ D := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have he : (fun z => T z-(T 0+fderiv ℝ Q 0 z)) = fun z => R z+centeredAffineRemainder Q z := by
    funext z
    rw [hT0,hT]
    dsimp [centeredAffineRemainder]
    ring
  rw [he]
  refine ⟨h1.1.add h2.1 hD,?_⟩
  have hn := scaledHolderNorm_add_le hD h1.1 h2.1
  calc
    _ ≤ scaledHolderNorm D k α r R + scaledHolderNorm D k α r (centeredAffineRemainder Q) := hn
    _ ≤ C₁*r^2*(1+|Real.log r|)+C₂*r^2 := add_le_add h1.2 h2.2
    _ ≤ (C₁+C₂)*r^2*(1+|Real.log r|) := by nlinarith [mul_nonneg (mul_nonneg hC₂.le (sq_nonneg r)) (abs_nonneg (Real.log r))]


end SteklovLean.Realization.Finite
