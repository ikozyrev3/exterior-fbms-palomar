module

public import SteklovLean.Realization.Finite.ActualAnnulusGraphBoundary
public import SteklovLean.Realization.Finite.NativeAnnulusChartParameters

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SteklovLean.Realization.Finite

/-- In a local vertical graph, the height differential vanishes on any
source direction whose parametrized tangent is horizontal. -/
theorem article_graph_height_directional_derivative_zero
    (F : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ))
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hr : ∀ y ∈ e.target,
      F (e.symm y) = (y, (F (e.symm y)).2))
    (q : ℝ × ℝ) (hq : q ∈ e.source)
    (φ : ℝ → ℝ × ℝ) (u : ℝ) (hφ : φ u = q)
    (hφc : ContinuousAt φ u) (v : ℝ × ℝ)
    (hF : HasDerivAt (F ∘ φ) (v,0) u)
    (hg : DifferentiableAt ℝ (fun y => (F (e.symm y)).2) (F q).1) :
    (fderiv ℝ (fun y => (F (e.symm y)).2) (F q).1) v = 0 := by
  let G := fun y => (F (e.symm y)).2
  have hEq (z : ℝ × ℝ) (hz : z ∈ e.source) : G (F z).1 = (F z).2 := by
    have hh := hr (e z) (e.map_source hz)
    rw [e.left_inv hz] at hh
    have hh' : (F z).1 = e z := congrArg Prod.fst hh
    simp [G, hh', e.left_inv hz]
  have heq : (G ∘ (fun z => (F (φ z)).1)) =ᶠ[𝓝 u]
      (fun z => (F (φ z)).2) := by
    filter_upwards [hφc (e.open_source.mem_nhds (hφ ▸ hq))] with z hz
    exact hEq _ hz
  have hsecond : HasDerivAt (fun z => (F (φ z)).2) 0 u := by
    have hh := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt u hF
    exact hh
  have hcomposed : HasDerivAt (G ∘ (fun z => (F (φ z)).1)) 0 u :=
    hsecond.congr_of_eventuallyEq heq
  have hG : HasFDerivAt G (fderiv ℝ G (F q).1) (F (φ u)).1 := by
    rw [hφ]
    exact hg.hasFDerivAt
  have hfirst := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt u hF
  have hchain := hG.comp_hasDerivAt u hfirst
  exact hchain.unique hcomposed


/-- The local vertical graph inverse can retain its exact centre
preimage as part of the conclusion. -/
theorem article_exists_local_vertical_graph_with_center
    {n : WithTop ℕ∞} (F : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ))
    (p : ℝ × ℝ) (hF : ContDiffAt ℝ n F p)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hproj : HasFDerivAt (articleHorizontalProjection F)
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p) (hn : n ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧
      articleHorizontalProjection F p ∈ e.target ∧
      e.symm (articleHorizontalProjection F p) = p ∧
      ContDiffAt ℝ n (e.symm) (articleHorizontalProjection F p) ∧
      ContDiffAt ℝ n
        (fun y => (F (e.symm y)).2) (articleHorizontalProjection F p) ∧
      ∀ y ∈ e.target, F (e.symm y) = (y,(F (e.symm y)).2) := by
  have hprojCD : ContDiffAt ℝ n (articleHorizontalProjection F) p := by
    unfold articleHorizontalProjection
    fun_prop
  let e := hprojCD.toOpenPartialHomeomorph
    (articleHorizontalProjection F) hproj hn
  have hp : p ∈ e.source := hprojCD.mem_toOpenPartialHomeomorph_source hproj hn
  have himage : articleHorizontalProjection F p ∈ e.target :=
    hprojCD.image_mem_toOpenPartialHomeomorph_target hproj hn
  have hcenter : e.symm (articleHorizontalProjection F p) = p := e.left_inv hp
  have hInv : ContDiffAt ℝ n (e.symm) (articleHorizontalProjection F p) :=
    hprojCD.to_localInverse hproj hn
  have hFatInv : ContDiffAt ℝ n F (e.symm (articleHorizontalProjection F p)) := by
    simpa [hcenter] using hF
  have hParam : ContDiffAt ℝ n (fun y => F (e.symm y))
      (articleHorizontalProjection F p) := hFatInv.comp _ hInv
  have hSnd : ContDiff ℝ n (fun z : (ℝ × ℝ) × ℝ => z.2) := by fun_prop
  have hHeight : ContDiffAt ℝ n (fun y => (F (e.symm y)).2)
      (articleHorizontalProjection F p) := by
    change ContDiffAt ℝ n
      ((fun z : (ℝ × ℝ) × ℝ => z.2) ∘ (fun y => F (e.symm y)))
      (articleHorizontalProjection F p)
    exact hSnd.contDiffAt.comp _ hParam
  refine ⟨e,hp,himage,hcenter,hInv,hHeight,?_⟩
  intro y hy
  have hxy : articleHorizontalProjection F (e.symm y) = y := e.right_inv hy
  change (F (e.symm y)).1 = y at hxy
  exact Prod.ext hxy rfl

/-- The angular source path of the vertical annulus chart has the second
horizontal axis as its tangent, with zero vertical component. -/
theorem articleAnnulusVerticalParam_angle_derivative {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    HasDerivAt (fun φ => articleAnnulusVerticalParam c θ
      (Real.artanh c,φ)) ((0,c),0) θ := by
  let A := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
  have h := A.hasFDerivAt.comp_hasDerivAt θ
    (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
  simpa [A, Function.comp_def, articleAnnulusVerticalParam,
    articleAnnulusVerticalCoordinates, EuclideanSpace.single]
    using h

/-- The actual marked annulus has one smooth vertical graph whose height
has zero value and zero first jet at the marked point. -/
theorem articleActualAnnulus_verticalGraph_height_zero_jet
    {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Real.artanh c,θ) ∈ e.source ∧
      (0 : ℝ × ℝ) ∈ e.target ∧
      e.symm 0 = (Real.artanh c,θ) ∧
      ContDiffAt ℝ ∞ e.symm 0 ∧
      ContDiffAt ℝ ∞
        (fun w => (articleAnnulusVerticalParam c θ (e.symm w)).2) 0 ∧
      (fun w => (articleAnnulusVerticalParam c θ (e.symm w)).2) 0 = 0 ∧
      fderiv ℝ (fun w =>
        (articleAnnulusVerticalParam c θ (e.symm w)).2) 0 = 0 ∧
      ∀ w ∈ e.target,
        articleAnnulusVerticalParam c θ (e.symm w) =
          (w, (articleAnnulusVerticalParam c θ (e.symm w)).2) := by
  let F := articleAnnulusVerticalParam c θ
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let L := (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) c (ne_of_gt hc)).toContinuousLinearEquiv
  have hL : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      c • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    ext <;> simp [L, LinearEquiv.smulOfNeZero_apply]
  have hproj : HasFDerivAt (articleHorizontalProjection F)
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    rw [hL]
    exact articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
  obtain ⟨e,he,ht,hcenter,hInv,hh,hr⟩ :=
    article_exists_local_vertical_graph_with_center F q
      (articleAnnulusVerticalParam_contDiffAt hc hc1 θ) L hproj (by simp)
  have hzero : F q = (0,0) := by
    simp [F,q,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
      articleActualAnnulusChart_center hc hc1]
  have hproj0 : articleHorizontalProjection F q = 0 := by
    exact congrArg Prod.fst hzero
  have hsymm : e.symm 0 = q := by
    simpa [hproj0] using hcenter
  let G := fun w : ℝ × ℝ => (F (e.symm w)).2
  have hG0 : G 0 = 0 := by simp [G,hsymm,hzero]
  have hGdiff : DifferentiableAt ℝ (fun y => (F (e.symm y)).2)
      (articleHorizontalProjection F q) := hh.differentiableAt (by simp)
  have hGdiff0 : DifferentiableAt ℝ (fun y => (F (e.symm y)).2) 0 := by
    simpa [articleHorizontalProjection,hzero] using hGdiff
  have hX : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis ≠ 0 := by
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro hz
    have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) hz
    norm_num [sphereChartXAxis] at h
  let d := c * (4 / ‖(articleAnnulusHalfCenterFrame c θ 0).symm
    (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis‖ ^ 2)
  have hnormpos : 0 < ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis‖ :=
    norm_pos_iff.mpr hX
  have hd : 0 < d := by positivity
  have hrad := articleAnnulusVerticalParam_boundary_derivative hc hc1 θ θ hX
  have hradF : HasDerivAt (F ∘ (fun t : ℝ => (t,θ))) ((d,0),0)
      (Real.artanh c) := by
    simpa [F,d,Function.comp_def] using hrad
  have hradG := article_graph_height_directional_derivative_zero
    F e (by simpa [F] using hr) q he (fun t : ℝ => (t,θ))
    (Real.artanh c) rfl (by fun_prop) (d,0) hradF hGdiff
  have hang := articleAnnulusVerticalParam_angle_derivative hc hc1 θ
  have hangF : HasDerivAt (F ∘ (fun φ : ℝ => (Real.artanh c,φ)))
      ((0,c),0) θ := by
    simpa [F,Function.comp_def] using hang
  have hangG := article_graph_height_directional_derivative_zero
    F e (by simpa [F] using hr) q he
    (fun φ : ℝ => (Real.artanh c,φ)) θ rfl (by fun_prop) (0,c) hangF hGdiff
  have hD1 : (fderiv ℝ G 0) (1,0) = 0 := by
    have heq : ((d,0) : ℝ × ℝ) = d • (1,0) := by ext <;> simp
    have hz : (fderiv ℝ G 0) (d,0) = 0 := by
      simpa [G,hzero] using hradG
    rw [heq,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hd.ne'
  have hD2 : (fderiv ℝ G 0) (0,1) = 0 := by
    have heq : ((0,c) : ℝ × ℝ) = c • (0,1) := by ext <;> simp
    have hz : (fderiv ℝ G 0) (0,c) = 0 := by
      simpa [G,hzero] using hangG
    rw [heq,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc.ne'
  have hDzero : fderiv ℝ G 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rcases v with ⟨x,y⟩
    have hsplit : (x,y) = x • (1,0) + y • (0,1) := by ext <;> simp
    rw [hsplit,map_add,map_smul,map_smul,hD1,hD2]
    simp
  refine ⟨e,he,?_,hsymm,?_,?_,?_,?_,hr⟩
  · simpa [hproj0] using ht
  · simpa [hproj0] using hInv
  · simpa [F,G,hproj0] using hh
  · simpa [F,G] using hG0
  · simpa [F,G] using hDzero


/-! ### Rotational covariance of the actual annulus graph -/

/-- Translate the source angle coordinate so that a marked point at angle
`θ` is represented by the reference angle zero. -/
def articleAnnulusAngleTranslate (θ : ℝ) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - θ)
  invFun p := (p.1, p.2 + θ)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_const)

/-- The local annulus chart at angle `θ`, obtained from the reference chart
by precomposing with the exact angular translation. -/
def articleActualAnnulusVerticalChartAt
    (e0 : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (θ : ℝ) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (articleAnnulusAngleTranslate θ).toOpenPartialHomeomorph.trans e0

/-- Azimuthal rotation of the actual annulus is exactly undone by the
azimuthal part of the marked half-centre frame. In particular, the marked
chart of the rotational annulus is independent of the marked angle after
translating its source angle coordinate. -/
theorem articleActualAnnulusChart_azimuth_shift
    (c θ t φ : ℝ) :
    articleActualAnnulusChart c θ 0 t (φ + θ) =
      articleActualAnnulusChart c 0 0 t φ := by
  have hcos :
      Real.cos θ * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) +
        Real.sin θ * (Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ) =
          Real.cos φ := by
    calc
      _ = Real.cos φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = Real.cos φ := by rw [Real.cos_sq_add_sin_sq]; ring
  have hsin :
      -(Real.sin θ * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ)) +
        Real.cos θ * (Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ) =
          Real.sin φ := by
    calc
      _ = Real.sin φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = Real.sin φ := by rw [Real.cos_sq_add_sin_sq]; ring
  have hrot : articleAnnulusAzimuthRotation ((-θ : ℝ) : Real.Angle)
      (annulusPosition c t (φ + θ)) = annulusPosition c t φ := by
    ext i
    fin_cases i
    · calc
        _ = annulusRadius c t *
            (Real.cos θ * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) +
              Real.sin θ * (Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ)) := by
                simp [articleAnnulusAzimuthRotation, annulusPosition, annulusCoordinates,
                  Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_add, Real.sin_add]; ring
        _ = annulusRadius c t * Real.cos φ := by rw [hcos]
    · calc
        _ = annulusRadius c t *
            (-(Real.sin θ * (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ)) +
              Real.cos θ * (Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ)) := by
                simp [articleAnnulusAzimuthRotation, annulusPosition, annulusCoordinates,
                  Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_add, Real.sin_add]; ring
        _ = annulusRadius c t * Real.sin φ := by rw [hsin]
    · simp [articleAnnulusAzimuthRotation, annulusPosition, annulusCoordinates]
  unfold articleActualAnnulusChart
  simp only [articleAnnulusHalfCenterFrame_inverse_apply]
  rw [hrot]
  have hzero : articleAnnulusAzimuthRotation ((-(0 : ℝ) : ℝ) : Real.Angle)
      (annulusPosition c t φ) = annulusPosition c t φ := by
    ext i
    fin_cases i <;> simp [articleAnnulusAzimuthRotation]
  rw [hzero]

/-- The height-valued parametrization of the actual annulus has the same
azimuthal covariance as its ambient marked chart. -/
theorem articleAnnulusVerticalParam_azimuth_shift
    (c θ t φ : ℝ) :
    articleAnnulusVerticalParam c θ (t, φ + θ) =
      articleAnnulusVerticalParam c 0 (t, φ) := by
  simp [articleAnnulusVerticalParam, articleActualAnnulusChart_azimuth_shift]


end SteklovLean.Realization.Finite


