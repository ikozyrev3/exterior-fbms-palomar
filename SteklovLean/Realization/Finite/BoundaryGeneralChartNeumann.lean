module

public import SteklovLean.Realization.Finite.ActualAnnulusGraphBoundary
public import SteklovLean.Realization.Finite.BoundaryPhysicalInverseGap

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- At any regular boundary point of the same marked sphere chart, the
actual conformal denominator satisfies the exact opposite Robin derivative. -/
theorem articleActualAnnulusChart_denom_boundary_time_derivative
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ φ : ℝ)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0) :
    HasDerivAt (fun t => sphereChartDenom (articleActualAnnulusChart c θ 0 t φ))
      (-c*sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c) φ))
      (Real.artanh c) := by
  let Y := articleActualAnnulusChart c θ 0 (Real.artanh c) φ
  let X := (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (Real.artanh c) φ)
  let D := 4 / ‖X+sphereChartXAxis‖^2
  have hYaxis : Y.ofLp 0 = 0 := articleActualAnnulusChart_boundary_axis hc hc1 θ 0 φ
  have hD : sphereChartDenom Y = D := by
    exact sphereChartDenom_sphereChartInverse X hX
  have hden : HasFDerivAt sphereChartDenom (sphereChartDenomDerivative Y) Y := by
    have h := (((hasFDerivAt_const (x := Y) (c := (1 : ℝ))).sub
      sphereChartFirstCoordinateCLM.hasFDerivAt).add
      ((hasStrictFDerivAt_norm_sq Y).hasFDerivAt.const_mul (1/4 : ℝ)))
    apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_fderiv
    · ext v
      simp [sphereChartDenomDerivative, sphereChartFirstCoordinateCLM]
    · intro Z
      simp [sphereChartDenom, sphereChartFirstCoordinateCLM]
      ring
  have hy := articleActualAnnulusChart_boundary_time_derivative hc hc1 θ 0 φ hX
  change HasDerivAt (fun t => articleActualAnnulusChart c θ 0 t φ)
    ((c*D) • sphereChartXAxis) (Real.artanh c) at hy
  have hh := hden.comp_hasDerivAt (Real.artanh c) hy
  have hinner : inner ℝ Y sphereChartXAxis = Y.ofLp 0 := by
    rw [real_inner_comm]
    simp [sphereChartXAxis,EuclideanSpace.inner_single_left]
  have hi : inner ℝ Y (EuclideanSpace.single 0 1 : ExteriorAmbient) = 0 := by
    simpa [sphereChartXAxis,hYaxis] using hinner
  have he : sphereChartDenomDerivative Y ((c*D) • sphereChartXAxis) = -c*D := by
    simp [sphereChartDenomDerivative,sphereChartFirstCoordinateCLM,
      sphereChartXAxis,hi]
  change HasDerivAt (fun t => sphereChartDenom (articleActualAnnulusChart c θ 0 t φ))
    (-c*sphereChartDenom Y) (Real.artanh c)
  rw [hD]
  simpa only [Function.comp_def,he] using hh

/-- A Robin field at an arbitrary regular boundary point has zero physical
normal derivative in the same marked vertical chart. -/
theorem articleActualField_neumann_of_robin_at_boundary {c θ φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1)
    (hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis ≠ 0)
    (f : ℝ × ℝ → ℝ)
    (hf : HasDerivWithinAt (fun t => f (t,φ)) (c*f (Real.artanh c,φ))
      (Ici (Real.artanh c)) (Real.artanh c))
    (G : ℝ × ℝ → ℝ)
    (he : ∀ᶠ q in 𝓝 (Real.artanh c,φ), 0 ≤ q.1-Real.artanh c →
      G (articleHorizontalProjection (articleAnnulusVerticalParam c θ) q) =
        sphereChartDenom (articleActualAnnulusChart c θ 0 q.1 q.2)*f q)
    (hG : DifferentiableAt ℝ G
      (articleHorizontalProjection (articleAnnulusVerticalParam c θ) (Real.artanh c,φ))) :
    HasDerivAt (fun x => G (x,
      (articleHorizontalProjection (articleAnnulusVerticalParam c θ) (Real.artanh c,φ)).2)) 0 0 := by
  let H := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
  let D := sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c) φ)
  let d := c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
    (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis‖^2)
  have hdpos : 0 < d := by
    dsimp [d]
    have hn := norm_pos_iff.mpr hX
    positivity
  have hweighted : HasDerivWithinAt (fun t =>
      sphereChartDenom (articleActualAnnulusChart c θ 0 t φ)*f (t,φ)) 0
      (Ici (Real.artanh c)) (Real.artanh c) := by
    have hh := (articleActualAnnulusChart_denom_boundary_time_derivative hc hc1 θ φ hX).hasDerivWithinAt.mul hf
    have heq : (-c*D)*f (Real.artanh c,φ)+D*(c*f (Real.artanh c,φ)) = 0 := by ring
    change HasDerivWithinAt _ ((-c*D)*f (Real.artanh c,φ)+D*(c*f (Real.artanh c,φ))) _ _ at hh
    rw [heq] at hh
    exact hh
  have hcurve : HasDerivAt (fun t => H (t,φ)) (d,0) (Real.artanh c) := by
    have hh := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt
      (Real.artanh c) (articleAnnulusVerticalParam_boundary_derivative hc hc1 θ φ hX)
    change HasDerivAt (fun t => (articleAnnulusVerticalParam c θ (t,φ)).1) (d,0) _ at hh
    exact hh
  have heq : (fun t => G (H (t,φ))) =ᶠ[𝓝[≥] (Real.artanh c)]
      (fun t => sphereChartDenom (articleActualAnnulusChart c θ 0 t φ)*f (t,φ)) := by
    have hp : ContinuousAt (fun t : ℝ => (t,φ)) (Real.artanh c) := by fun_prop
    filter_upwards [(hp.tendsto.eventually he).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht'
    exact ht (sub_nonneg.mpr ht')
  have hcurveG : HasDerivWithinAt (fun t => G (H (t,φ)))
      (fderiv ℝ G (H (Real.artanh c,φ)) (d,0)) (Ici (Real.artanh c)) (Real.artanh c) :=
    (hG.hasFDerivAt.comp_hasDerivAt (Real.artanh c) hcurve).hasDerivWithinAt
  have hval : fderiv ℝ G (H (Real.artanh c,φ)) (d,0) = 0 := by
    have hh := hcurveG.congr_of_eventuallyEq_of_mem heq.symm (self_mem_Ici)
    exact (hh.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hweighted.derivWithin (uniqueDiffWithinAt_Ici _))
  have hv : fderiv ℝ G (H (Real.artanh c,φ)) (1,0) = 0 := by
    have hv' : ((d,0):ℝ × ℝ) = d • (1,0) := by ext <;> simp
    rw [hv',map_smul,smul_eq_mul] at hval
    exact (mul_eq_zero.mp hval).resolve_left hdpos.ne'
  have h0 : (H (Real.artanh c,φ)).1 = 0 := articleActualAnnulusChart_boundary_axis hc hc1 θ 0 φ
  have hbase : (0,(H (Real.artanh c,φ)).2) = H (Real.artanh c,φ) := Prod.ext h0.symm rfl
  have hG' : HasFDerivAt G (fderiv ℝ G (H (Real.artanh c,φ)))
      ((fun x : ℝ => (x,(H (Real.artanh c,φ)).2)) 0) := by
    simpa only [hbase] using hG.hasFDerivAt
  have hpath : HasDerivAt (fun x : ℝ => (x,(H (Real.artanh c,φ)).2)) (1,0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hresult := hG'.comp_hasDerivAt 0 hpath
  rw [hv] at hresult
  simpa only [Function.comp_def,H] using hresult


/-- The fixed marked chart preserves the physical side in a full
neighborhood of every boundary point sufficiently near its centre. -/
theorem articleHorizontalProjection_preserves_side_near_boundary {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ∀ᶠ φ : ℝ in 𝓝 θ, ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,φ),
      (Real.artanh c ≤ q.1 ↔ 0 ≤
        (articleHorizontalProjection (articleAnnulusVerticalParam c θ) q).1) := by
  let P : ℝ × ℝ → Prop := fun w =>
    0 ≤ (nativeBoundaryHorizontal c θ w).1 ↔ 0 ≤ w.1
  have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 (0:ℝ × ℝ), ∀ᶠ v in 𝓝 w, P v :=
    eventually_eventually_nhds.mpr (nativeBoundaryHorizontal_local_preserves_side hc hc1 θ)
  have ha : Tendsto (fun φ : ℝ => ((0,φ-θ):ℝ × ℝ)) (𝓝 θ) (𝓝 (0:ℝ × ℝ)) := by
    have hf : Continuous (fun φ : ℝ => ((0,φ-θ):ℝ × ℝ)) := by fun_prop
    change Tendsto (fun φ : ℝ => ((0,φ-θ):ℝ × ℝ)) (𝓝 θ) (𝓝 ((0,0):ℝ × ℝ))
    simpa using hf.continuousAt.tendsto (x := θ)
  filter_upwards [ha.eventually hnear] with φ hφ
  have hq : Tendsto (fun q : ℝ × ℝ => q-(Real.artanh c,θ))
      (𝓝 (Real.artanh c,φ)) (𝓝 ((0,φ-θ):ℝ × ℝ)) := by
    have hf : Continuous (fun q : ℝ × ℝ => q-(Real.artanh c,θ)) := by fun_prop
    have he : (Real.artanh c,φ)-(Real.artanh c,θ) = ((0,φ-θ):ℝ × ℝ) := by ext <;> simp
    simpa only [he] using hf.continuousAt.tendsto (x := (Real.artanh c,φ))
  filter_upwards [hq.eventually hφ] with q hq'
  have hh : nativeBoundaryHorizontal c θ (q-(Real.artanh c,θ)) =
      articleHorizontalProjection (articleAnnulusVerticalParam c θ) q := by
    cases q with
    | mk t ψ => simp [nativeBoundaryHorizontal]
  dsimp [P] at hq'
  rw [hh] at hq'
  simpa only [Prod.fst_sub,sub_nonneg] using hq'.symm


/-- Any two genuine local inverses of the marked horizontal map coincide
near the centre. -/
theorem nativeBoundaryPhysicalInverse_eq_partialInverse {c θ : ℝ}
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContinuousAt (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgproj : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : (e : (ℝ × ℝ) → (ℝ × ℝ)) =
      articleHorizontalProjection (articleAnnulusVerticalParam c θ))
    (hq : (Real.artanh c,θ) ∈ e.source) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryPhysicalInverse c θ g x = e.symm x-(Real.artanh c,θ) := by
  let W := nativeBoundaryPhysicalInverse c θ g
  let q : ℝ × ℝ := (Real.artanh c,θ)
  have hw : Tendsto W (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg.tendsto
  have hqmap : Tendsto (fun x : ℝ × ℝ => W x+q) (𝓝 0) (𝓝 q) := by
    have h : Tendsto (fun x : ℝ × ℝ => W x+q) (𝓝 0) (𝓝 ((0:ℝ × ℝ)+q)) :=
      hw.add tendsto_const_nhds
    simpa using h
  have hsrc := hqmap.eventually (e.open_source.mem_nhds hq)
  filter_upwards [hsrc,hgproj] with x hx hp
  have hparam : (Real.artanh c+(W x).1,θ+(W x).2) = W x+q := by ext <;> simp [q,add_comm]
  have heval : e (W x+q) = x := by
    rw [he]
    change articleHorizontalProjection (articleAnnulusVerticalParam c θ) (W x+q) = x
    rw [← hparam]
    exact hp
  have hleft := e.left_inv hx
  rw [heval] at hleft
  exact (eq_sub_iff_add_eq).2 hleft.symm


namespace BridgeScale


end BridgeScale

end SteklovLean.Realization.Finite


