module

public import SteklovLean.Realization.Finite.BoundaryVerticalGaugePhysical
public import SteklovLean.Realization.Finite.PhysicalRadiusNativeJets

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Negation preserves the physical quadratic-logarithmic class. -/
theorem physicalQuadraticLogHolder_neg {k : ℕ} {α : ℝ} {f : ℂ → ℝ}
    (hf : PhysicalQuadraticLogHolder k α f) : PhysicalQuadraticLogHolder k α (-f) := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hf
  refine ⟨ε,C,hε,hC,?_⟩
  intro r hr hre
  have h := hf r hr hre
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  have hm := h.1.const_smul hu (-1 : ℝ)
  have hn := scaledHolderNorm_smul _ hu h.1 (-1 : ℝ)
  simp only [Real.norm_eq_abs,abs_neg,abs_one,one_mul] at hn
  simpa only [neg_one_smul] using And.intro hm (hn.le.trans h.2)

/-- The original vertical boundary pole, with the actual projected radius,
explicit normal correction, half-tail and regular value removed, has the
quadratic-logarithmic physical Hölder estimate on closed half-annuli. -/
theorem boundaryPole_vertical_projectedRadius_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (θ : ℝ) (v : AddCircle (2*Real.pi)) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0 ∧
      nativeBoundaryPhysicalInverse c θ g 0 = 0 ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 0,
        nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
        (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
        (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) ∧
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let G := fun z : ℂ => sphereChartDenom
        (articleActualAnnulusChart c θ 0 (Real.artanh c+(W z).1) (θ+(W z).2))*
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
          Real.log (annulusPhysicalPoleRadius c (Real.artanh c) θ (W z)) + Real.log c +
          c/2*(W z).1 - boundaryPoleNativeHalfTail c (W z) -
          boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 → PhysicalQuadraticLogHolder k α G := by
  dsimp only
  obtain ⟨g,hg,hg0,hgeom,hpole⟩ := boundaryPole_vertical_actualPhysical_closed_holder hc hc1 hd θ v
  refine ⟨g,hg,hg0,hgeom,?_⟩
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let P : ℂ → ℝ := fun z => physicalRadiusNativeCorrection (Real.artanh c) (W z)
  intro k hk α hα hα1
  have hP : PhysicalQuadraticLogHolder k α P :=
    physicalRadiusNativeCorrection_fixedPhysical_closed_holder hc hc1 θ _ g hg hg0 hgeom k hα hα1
  have hsum := physicalQuadraticLogHolder_add (hpole k hk α hα hα1) (physicalQuadraticLogHolder_neg hP)
  apply hsum.congr_punctured_closed_germ
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hWlim : Tendsto W (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh := hg.continuousAt.tendsto
    rw [hg0] at hh
    exact hh.comp hpair
  have hbase : nativeBoundaryHorizontal c θ 0 = 0 := by
    have hh := (mem_of_mem_nhds hgeom).1
    simpa [hg0] using hh
  filter_upwards [hpair.eventually hgeom,
    hWlim.eventually (physicalRadiusNativeCorrection_eq_radius (show 0 < c by linarith) hc1 (Real.artanh c) θ)] with z hz hcorr hzside hzne
  have hwne : W z ≠ 0 := by
    intro hw
    have he := hz.1
    change nativeBoundaryHorizontal c θ (W z) = (z.re,z.im) at he
    rw [hw,hbase] at he
    have hre : z.re = 0 := by have := congrArg Prod.fst he; simpa using this.symm
    have him : z.im = 0 := by have := congrArg Prod.snd he; simpa using this.symm
    apply hzne
    exact Complex.ext hre him
  have he := hcorr hwne
  have hrad : annulusRadius c (Real.artanh c) = c := annulusRadius_boundary (by linarith) hc1
  have htanh : Real.tanh (Real.artanh c) = c := Real.tanh_artanh ⟨by linarith,hc1⟩
  rw [hrad,htanh] at he
  dsimp [P] at *
  unfold physicalRadiusFlatDisplacement at he
  linarith


end SteklovLean.Realization.Finite
