module

public import SteklovLean.Realization.Finite.BoundaryComplexComposition

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A quadratic scaled rate implies the linear one on small annuli. -/
theorem physicalRateHolder_quadratic_to_linear {k : ℕ} {α : ℝ} {f : ℂ → ℝ}
    (hf : PhysicalRateHolder k α f (fun r => r^2)) :
    PhysicalRateHolder k α f (fun r => r) := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hf
  refine ⟨min ε 1,C,lt_min hε (by norm_num),hC,?_⟩
  intro r hr hre
  have hh := hf r hr (hre.trans_le (min_le_left _ _))
  have hr1 : r ≤ 1 := (hre.trans_le (min_le_right _ _)).le
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hr2 : r^2 ≤ r := by nlinarith
  exact mul_le_mul_of_nonneg_left hr2 hC.le

/-- The actual nonlinear inverse chart changes the exact closed-edge
half-tail by a quadratic scaled Hölder remainder of every finite order. -/
theorem nativeBoundary_halfTail_fixedPhysical_closed_holder {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z => boundaryPoleNativeHalfTail c (W z) -
      boundaryPoleNativeHalfTail 1 (z.re,z.im)) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let A : ℂ → ℝ := fun z => c*(W z).1-z.re
  let B : ℂ → ℝ := fun z => c*(W z).2-z.im
  let J : ℂ → ℝ := fun z => Complex.arg (Complex.mk (W z).1 (W z).2)-Complex.arg z
  let Y : ℂ → ℝ := fun z => c*(W z).2
  have hc0 : 0 < c := by linarith
  obtain ⟨hA,hA0,hAd,hB,hB0,hBd⟩ := nativeBoundary_normalizedInverseDeviation_zero_jet hc0 hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => hx.1))
  have hA' : PhysicalRateHolder k α A (fun r => r^2) :=
    physicalRateHolder_smooth_zero_jet A hA hA0 hAd k hα hα1
  have hB' : PhysicalRateHolder k α B (fun r => r^2) :=
    physicalRateHolder_smooth_zero_jet B hB hB0 hBd k hα hα1
  have hArg : PhysicalRateHolder k α Complex.arg (fun _ => 1) := by
    obtain ⟨C,hC,h⟩ := physicalHalfAngle_complex_closed_holder k hα hα1
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have hJ : PhysicalRateHolder k α J (fun r => r) :=
    nativeBoundary_inverse_argument_change_closed_holder hc0 hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.1)) k hα hα1
  have hIm : PhysicalRateHolder k α (fun z : ℂ => z.im) (fun r => r) := by
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) z :=
      Complex.imCLM.contDiff.contDiffAt
    have hh (r : ℝ) (hr : 0 < r) (z : ℂ) : (r • z).im = r^1*z.im := by simp
    obtain ⟨C,hC,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.im) 1 k hα hα1 hs hh
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have hYsum := physicalRateHolder_add hIm (physicalRateHolder_quadratic_to_linear hB')
  have hYeq : (fun z : ℂ => z.im)+B = Y := by
    funext z
    dsimp [B,Y]
    ring
  rw [hYeq] at hYsum
  have hBA := physicalRateHolder_mul (fun r _ => sq_nonneg r) (fun _ _ => zero_le_one) hB' hArg
  have hYJ := physicalRateHolder_mul (fun r hr => hr.le) (fun r hr => hr.le) hYsum hJ
  have hBA' : PhysicalRateHolder k α (fun z => B z*Complex.arg z) (fun r => r^2) := by simpa using hBA
  have hYJ' : PhysicalRateHolder k α (fun z => Y z*J z) (fun r => r^2) := by simpa [pow_two] using hYJ
  have hsum := physicalRateHolder_add (physicalRateHolder_add hA' hBA') hYJ'
  have hneg := physicalRateHolder_smul (fun r _ => sq_nonneg r) (-1) hsum
  have heq : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → z ≠ 0 →
      ((-1:ℝ) • ((A+(fun z => B z*Complex.arg z))+(fun z => Y z*J z))) z =
        boundaryPoleNativeHalfTail c (W z)-boundaryPoleNativeHalfTail 1 (z.re,z.im) := by
    have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
      have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
          (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
      simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
    have hbase : nativeBoundaryHorizontal c θ 0 = 0 := by
      have hh := (mem_of_mem_nhds hgeom).1
      simpa [hg0] using hh
    filter_upwards [hpair.eventually hgeom] with z hz hzside hzne
    have hwside : 0 ≤ (W z).1 := hz.2.1.mpr hzside
    have hwne : W z ≠ 0 := by
      intro hw
      have he := hz.1
      change nativeBoundaryHorizontal c θ (W z) = (z.re,z.im) at he
      rw [hw,hbase] at he
      have hre : z.re = 0 := by have := congrArg Prod.fst he; simpa using this.symm
      have him : z.im = 0 := by have := congrArg Prod.snd he; simpa using this.symm
      exact hzne (Complex.ext hre him)
    have hzne' : Complex.mk (W z).1 (W z).2 ≠ 0 := by
      intro hh
      apply hwne
      have h1 := congrArg Complex.re hh
      have h2 := congrArg Complex.im hh
      ext
      · simpa using h1
      · simpa using h2
    have ht1 := boundaryPoleNativeHalfTail_eq_complexArg 1 hzside hzne
    have ht2 := boundaryPoleNativeHalfTail_eq_complexArg c (z := Complex.mk (W z).1 (W z).2) hwside hzne'
    dsimp [A,B,Y,J]
    simp only [neg_one_mul]
    rw [ht1,ht2]
    ring
  have hresult := hneg.congr_punctured_closed_germ heq
  exact physicalQuadraticLogHolder_of_quadratic hresult


end SteklovLean.Realization.Finite
