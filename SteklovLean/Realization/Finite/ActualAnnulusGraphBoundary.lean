module

public import SteklovLean.Realization.Finite.ActualAnnulusVerticalGraph
public import SteklovLean.Realization.Finite.SphereChartBoundaryRadial

@[expose] public section

/-! Neumann data of the actual local annulus graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- For an actual graph reparametrization, a meridian mapped to the
horizontal first axis forces the height's first derivative to vanish. -/
theorem article_graph_normal_derivative_zero
    (F : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ))
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hr : ∀ y ∈ e.target, F (e.symm y) = (y, (F (e.symm y)).2))
    (q : ℝ × ℝ) (hq : q ∈ e.source) (φ : ℝ → ℝ × ℝ) (u : ℝ)
    (hφ : φ u = q) (hφc : ContinuousAt φ u) (d : ℝ) (hd : d ≠ 0)
    (hF : HasDerivAt (F ∘ φ) ((d, 0), 0) u)
    (hg : DifferentiableAt ℝ (fun y => (F (e.symm y)).2) (F q).1) :
    HasDerivAt (fun x => (F (e.symm (x, (F q).1.2))).2) 0 (F q).1.1 := by
  let G := fun y => (F (e.symm y)).2
  have hEq (z : ℝ × ℝ) (hz : z ∈ e.source) : G (F z).1 = (F z).2 := by
    have hh := hr (e z) (e.map_source hz)
    rw [e.left_inv hz] at hh
    have hh' : (F z).1 = e z := congrArg Prod.fst hh
    simp [G, hh', e.left_inv hz]
  have heq : (G ∘ (fun z => (F (φ z)).1)) =ᶠ[𝓝 u] (fun z => (F (φ z)).2) := by
    filter_upwards [hφc (e.open_source.mem_nhds (hφ ▸ hq))] with z hz
    exact hEq _ hz
  have hh := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt u hF
  have hh0 : HasDerivAt (fun z => (F (φ z)).2) 0 u := by
    exact hh
  have hh' : HasDerivAt (G ∘ (fun z => (F (φ z)).1)) 0 u :=
    hh0.congr_of_eventuallyEq heq
  have hhg : HasFDerivAt G (fderiv ℝ G (F q).1) (F (φ u)).1 := by
    rw [hφ]
    exact hg.hasFDerivAt
  have hfst := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt u hF
  have hcomp := hhg.comp_hasDerivAt u hfst
  have hz : (fderiv ℝ G (F q).1) (d, 0) = 0 := hcomp.unique hh'
  have hz' : (fderiv ℝ G (F q).1) (1, 0) = 0 := by
    have he : ((d, 0) : ℝ × ℝ) = d • (1, 0) := by ext <;> simp
    rw [he, map_smul, smul_eq_mul, mul_eq_zero] at hz
    exact hz.resolve_left hd
  have hl : HasDerivAt (fun x : ℝ => (x, (F q).1.2)) (1, 0) (F q).1.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hg' : HasFDerivAt G (fderiv ℝ G (F q).1)
      ((fun x : ℝ => (x, (F q).1.2)) (F q).1.1) := by
    simpa using hg.hasFDerivAt
  simpa only [Function.comp_def, hz', G] using hg'.comp_hasDerivAt (F q).1.1 hl

/-- The actual vertical parametrization takes the meridian at every regular
boundary point to the first horizontal axis. -/
theorem articleAnnulusVerticalParam_boundary_derivative {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ φ : ℝ)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0) :
    HasDerivAt (fun t => articleAnnulusVerticalParam c θ (t, φ))
      ((c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2), 0), 0)
      (Real.artanh c) := by
  let A := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
  have h := A.hasFDerivAt.comp_hasDerivAt (Real.artanh c)
    (articleActualAnnulusChart_boundary_time_derivative hc hc1 θ 0 φ hX)
  simpa [A, Function.comp_def, articleAnnulusVerticalParam, articleAnnulusVerticalCoordinates,
    sphereChartXAxis, PiLp.single_apply, smul_eq_mul] using h

/-- The Neumann condition for the actual local graph follows from the
physical conormal identity wherever the inverse frame is regular. -/
theorem articleActualAnnulusGraph_neumann {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ φ : ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hr : ∀ y ∈ e.target, articleAnnulusVerticalParam c θ (e.symm y) =
      (y, (articleAnnulusVerticalParam c θ (e.symm y)).2))
    (hq : (Real.artanh c, φ) ∈ e.source)
    (hg : DifferentiableAt ℝ
      (fun y => (articleAnnulusVerticalParam c θ (e.symm y)).2)
      (articleAnnulusVerticalParam c θ (Real.artanh c, φ)).1)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0) :
    HasDerivAt (fun x => (articleAnnulusVerticalParam c θ
      (e.symm (x, (articleAnnulusVerticalParam c θ (Real.artanh c, φ)).1.2))).2)
      0 (articleAnnulusVerticalParam c θ (Real.artanh c, φ)).1.1 := by
  apply article_graph_normal_derivative_zero _ e hr _ hq
    (fun t => (t, φ)) (Real.artanh c) rfl (by fun_prop)
    (c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2))
    (by have : 0 < ‖(articleAnnulusHalfCenterFrame c θ 0).symm
            (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖ := norm_pos_iff.mpr hX
        positivity)
    (articleAnnulusVerticalParam_boundary_derivative hc hc1 θ φ hX) hg


end SteklovLean.Realization.Finite


