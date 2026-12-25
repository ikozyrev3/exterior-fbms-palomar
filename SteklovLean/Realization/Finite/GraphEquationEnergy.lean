module

public import SteklovLean.Realization.Finite.GraphEquationWeakForm

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A compact cutoff makes a locally smooth factor globally smooth. -/
theorem compactCutoff_mul_contDiff {a η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) : ContDiff ℝ ∞ (fun z ↦ η z * a z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport η
  · exact (hη.contDiffAt).mul (ha.contDiffAt (hs.mem_nhds (hsupp hz)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simp [hw]

def heightGraphEnergyTest (f η : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  η z ^ 2 * (f z-c)

theorem heightGraphEnergyTest_tsupport (f η : ℂ → ℝ) (c : ℝ) :
    tsupport (heightGraphEnergyTest f η c) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport η)
  intro z hz
  apply subset_tsupport η
  intro he
  exact hz (by simp [heightGraphEnergyTest, he])

theorem heightGraphEnergyTest_contDiff {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (c : ℝ) :
    ContDiff ℝ ∞ (heightGraphEnergyTest f η c) := by
  have h := compactCutoff_mul_contDiff hs
    (hη.contDiffOn.mul (hf.sub (contDiffOn_const (c := c)))) hη hsupp
  convert h using 1
  funext z
  simp [heightGraphEnergyTest, pow_two, mul_assoc]

theorem heightGraphEnergyTest_fderiv {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    {z : ℂ} (hz : z ∈ s) (c : ℝ) (v : ℂ) :
    fderiv ℝ (heightGraphEnergyTest f η c) z v =
      η z ^ 2 * fderiv ℝ f z v + 2*η z*(f z-c)*fderiv ℝ η z v := by
  have hh := ((hη.differentiable (by simp) z).hasFDerivAt.pow 2).mul
    (((hf.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.sub_const c)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  change fderiv ℝ (heightGraphEnergyTest f η c) z v = _ at he
  rw [he]
  simp [smul_apply]
  <;> ring

def heightGraphCutoffEnergy (f η : ℂ → ℝ) (z : ℂ) : ℝ :=
  η z ^ 2 * ((fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2) /
    heightGraphAreaDensity f z

def heightGraphCutoffCross (f η : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  2*η z*(f z-c)*((fderiv ℝ f z 1)*(fderiv ℝ η z 1)+
    (fderiv ℝ f z Complex.I)*(fderiv ℝ η z Complex.I)) / heightGraphAreaDensity f z

theorem heightGraphEnergyTest_flux {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (c : ℝ) (z : ℂ) :
    heightGraphFluxComponent f 1 z * fderiv ℝ (heightGraphEnergyTest f η c) z 1 +
      heightGraphFluxComponent f Complex.I z *
        fderiv ℝ (heightGraphEnergyTest f η c) z Complex.I =
      heightGraphCutoffEnergy f η z + heightGraphCutoffCross f η c z := by
  by_cases hz : z ∈ tsupport η
  · rw [heightGraphEnergyTest_fderiv hs hf hη (hsupp hz),
      heightGraphEnergyTest_fderiv hs hf hη (hsupp hz)]
    unfold heightGraphFluxComponent heightGraphCutoffEnergy heightGraphCutoffCross
    ring
  · have hzero : η z = 0 := by
      by_contra hn
      exact hz (subset_tsupport η hn)
    have ht : z ∉ tsupport (heightGraphEnergyTest f η c) :=
      fun h ↦ hz (heightGraphEnergyTest_tsupport f η c h)
    rw [fderiv_of_notMem_tsupport ℝ ht]
    simp [heightGraphCutoffEnergy, heightGraphCutoffCross, hzero]

theorem heightGraphAreaDensity_continuousOn {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ContinuousOn (heightGraphAreaDensity f) s := by
  intro z hz
  exact (heightGraphAreaDensity_differentiableAt hs hf hz).continuousAt.continuousWithinAt

theorem heightGraphCutoffEnergy_integrable {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) :
    Integrable (heightGraphCutoffEnergy f η) := by
  have hD := hf.fderiv_of_isOpen hs (m := ∞) (by simp)
  have ha := (hD.clm_apply (contDiffOn_const (c := (1 : ℂ)))).continuousOn
  have hb := (hD.clm_apply (contDiffOn_const (c := Complex.I))).continuousOn
  have hw := ((ha.pow 2).add (hb.pow 2)).div
    (heightGraphAreaDensity_continuousOn hs hf)
    (fun z _ ↦ ne_of_gt (heightGraphAreaDensity_pos f z))
  have hi := compactTest_mul_integrable hw (hη.continuous.mul hη.continuous)
    (hc.mul_right (f' := η)) ((tsupport_mul_subset_left (f := η) (g := η)).trans hsupp)
  convert hi using 1
  funext z
  simp [heightGraphCutoffEnergy, pow_two, div_eq_mul_inv]
  <;> ring

theorem heightGraphCutoffCross_integrable {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) (c : ℝ) :
    Integrable (heightGraphCutoffCross f η c) := by
  have ht := heightGraphEnergyTest_contDiff hs hf hη hsupp c
  have htc : HasCompactSupport (heightGraphEnergyTest f η c) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (heightGraphEnergyTest_tsupport f η c)
  have hts := (heightGraphEnergyTest_tsupport f η c).trans hsupp
  have hi := (heightGraphFlux_test_integrable hs hf ht htc hts 1 1).add
    (heightGraphFlux_test_integrable hs hf ht htc hts Complex.I Complex.I)
  have he := heightGraphCutoffEnergy_integrable hs hf hη hc hsupp
  convert hi.sub he using 1
  funext z
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [heightGraphEnergyTest_flux hs hf hη hsupp]
  ring

def heightGraphCutoffError (f η : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  (f z-c)^2 * ((fderiv ℝ η z 1)^2+(fderiv ℝ η z Complex.I)^2) /
    heightGraphAreaDensity f z

theorem heightGraphCutoffError_integrable {f η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) (c : ℝ) :
    Integrable (heightGraphCutoffError f η c) := by
  have hw := ((hf.continuousOn.sub (continuousOn_const (c := c))).pow 2).div
    (heightGraphAreaDensity_continuousOn hs hf)
    (fun z _ ↦ ne_of_gt (heightGraphAreaDensity_pos f z))
  have hi : ∀ u : ℂ, Integrable (fun z ↦
      ((f z-c)^2 / heightGraphAreaDensity f z) * (fderiv ℝ η z u)^2) := by
    intro u
    have hd := ((hη.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := u))).continuous
    have hdc := hc.fderiv_apply ℝ u
    have hii := compactTest_mul_integrable hw (hd.mul hd)
      (hdc.mul_right (f' := fun z ↦ fderiv ℝ η z u))
      ((tsupport_mul_subset_left (f := fun z ↦ fderiv ℝ η z u)
        (g := fun z ↦ fderiv ℝ η z u)).trans
        ((tsupport_fderiv_apply_subset ℝ u).trans hsupp))
    simpa only [pow_two, Pi.mul_apply, Pi.sub_apply, Pi.div_apply] using! hii
  convert! (hi 1).add (hi Complex.I) using 1
  funext z
  simp only [Pi.add_apply, heightGraphCutoffError]
  ring

theorem heightGraphCutoff_young (f η : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    -heightGraphCutoffCross f η c z ≤ heightGraphCutoffEnergy f η z / 2 +
      2*heightGraphCutoffError f η c z := by
  have h : -2*η z*(f z-c)*((fderiv ℝ f z 1)*(fderiv ℝ η z 1)+
      (fderiv ℝ f z Complex.I)*(fderiv ℝ η z Complex.I)) ≤
      η z^2*((fderiv ℝ f z 1)^2+(fderiv ℝ f z Complex.I)^2)/2 +
        2*(f z-c)^2*((fderiv ℝ η z 1)^2+(fderiv ℝ η z Complex.I)^2) := by
    nlinarith [sq_nonneg (η z*(fderiv ℝ f z 1)+2*(f z-c)*(fderiv ℝ η z 1)),
      sq_nonneg (η z*(fderiv ℝ f z Complex.I)+2*(f z-c)*(fderiv ℝ η z Complex.I))]
  have hh := div_le_div_of_nonneg_right h (le_of_lt (heightGraphAreaDensity_pos f z))
  convert! hh using 1 <;>
    simp only [heightGraphCutoffCross, heightGraphCutoffEnergy, heightGraphCutoffError] <;> ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Exact original-height energy identity, with no gradient bound assumed. -/
theorem ArticleExteriorMinimalSurface.graph_energy_identity
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (c : ℝ) :
    (∫ z, heightGraphCutoffEnergy G.height η z) =
      -(∫ z, heightGraphCutoffCross G.height η c z) := by
  have hs := isOpen_complexExterior G.radius
  have ht := heightGraphEnergyTest_contDiff hs G.height_smooth hη hsupp c
  have htc : HasCompactSupport (heightGraphEnergyTest G.height η c) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (heightGraphEnergyTest_tsupport G.height η c)
  have hh := S.graph_weak_equation F G (heightGraphEnergyTest G.height η c) ht htc
    ((heightGraphEnergyTest_tsupport G.height η c).trans hsupp)
  simp_rw [heightGraphEnergyTest_flux hs G.height_smooth hη hsupp] at hh
  rw [integral_add (heightGraphCutoffEnergy_integrable hs G.height_smooth hη hc hsupp)
    (heightGraphCutoffCross_integrable hs G.height_smooth hη hc hsupp c)] at hh
  linarith

/-- Weighted Caccioppoli inequality for the original height, with every
integrability obligation derived and no gradient bound assumed. -/
theorem ArticleExteriorMinimalSurface.graph_caccioppoli
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (c : ℝ) :
    (∫ z, heightGraphCutoffEnergy G.height η z) ≤
      4*(∫ z, heightGraphCutoffError G.height η c z) := by
  have hs := isOpen_complexExterior G.radius
  have hE := heightGraphCutoffEnergy_integrable hs G.height_smooth hη hc hsupp
  have hC := heightGraphCutoffCross_integrable hs G.height_smooth hη hc hsupp c
  have hH := heightGraphCutoffError_integrable hs G.height_smooth hη hc hsupp c
  have hi := integral_mono hC.neg ((hE.div_const 2).add (hH.const_mul 2))
    (heightGraphCutoff_young G.height η c)
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, integral_add (hE.div_const 2) (hH.const_mul 2),
    integral_div, integral_const_mul] at hi
  have hid := S.graph_energy_identity F G η hη hc hsupp c
  linarith

end SteklovLean.Realization.Finite


