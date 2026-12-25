module

public import SteklovLean.Realization.Finite.AuxGraphRing
public import SteklovLean.Realization.Finite.InitialOuterNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The middle graph at a half centre as a base of auxiliary normal graphs

The frame of the mark, six derivatives of the middle graph, and the Neumann condition along the whole
edge of a disk of uniform size.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The inverse of the frame of a mark as a linear isometry. -/
def markInverse (c θ : ℝ) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm.trans
    (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)

theorem markInverse_apply (c θ : ℝ) (X : ExteriorAmbient) :
    markInverse c θ X = articleAnnulusInverseFrameLinear c θ 0 X := rfl

/-- The frame of a mark in the form used for auxiliary normal graphs. -/
def markFrameAt (c θ : ℝ) : AuxGraph.Frame :=
  ((markInverse c θ).symm sphereChartXAxis,
    ((markInverse c θ).symm.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient),
    ((markInverse c θ).toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient))

theorem markFrameAt_centre (c θ : ℝ) : AuxGraph.Centre true (markFrameAt c θ) where
  left Y := (markInverse c θ).apply_symm_apply Y
  right X := (markInverse c θ).symm_apply_apply X
  norm Y := (markInverse c θ).symm.norm_map Y
  outside := by
    change 1 ≤ ‖(markInverse c θ).symm sphereChartXAxis‖
    rw [LinearIsometryEquiv.norm_map]; simp [sphereChartXAxis]
  edge _ := rfl

/-- The projection to the coordinates of the chart. -/
def planeCoords : EPlane →L[ℝ] Plane := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

theorem planeCoords_norm (x : EPlane) : ‖planeCoords x‖ ≤ ‖x‖ :=
  max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)

/-- A middle graph has six bounded derivatives in the Euclidean plane. -/
theorem middle_base {half : Bool} {α K r₀ k t η : ℝ} {B : Plane → ℝ}
    (m : BridgeTail.MiddleGraph half α K r₀ k t η B) (hr : 0 < r₀) :
    AuxGraph.BaseJets 6 K r₀ fun x : EPlane => B (x 0,x 1) := by
  have hp (x : EPlane) (hx : x ∈ ball (0:EPlane) r₀) : planeCoords x ∈ ball (0:Plane) r₀ := by
    rw [mem_ball_zero_iff] at hx ⊢; exact (planeCoords_norm x).trans_lt hx
  have hn : ‖planeCoords‖ ≤ 1 := planeCoords.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact planeCoords_norm x
  have s (x : EPlane) (hx : x ∈ ball (0:EPlane) r₀) : ContDiffAt ℝ ∞ B (planeCoords x) :=
    m.smooth.contDiffAt (isOpen_ball.mem_nhds (hp x hx))
  refine ⟨fun x hx => (ContDiffAt.comp (g := B) (f := planeCoords) x (s x hx)
    planeCoords.contDiff.contDiffAt).contDiffWithinAt,fun j hj x hx => ?_,m.value,?_⟩
  · have hU : IsOpen (planeCoords ⁻¹' ball (0:Plane) r₀) := isOpen_ball.preimage planeCoords.continuous
    have e := planeCoords.iteratedFDerivWithin_comp_right (f := B) (s := ball (0:Plane) r₀) (n := ∞)
      m.smooth isOpen_ball.uniqueDiffOn hU.uniqueDiffOn (hp x hx) (i := j) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hU (hp x hx),
      iteratedFDerivWithin_of_isOpen j isOpen_ball (hp x hx)] at e
    change ‖iteratedFDeriv ℝ j (B ∘ planeCoords) x‖ ≤ K
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (m.jets hj (hp x hx)))
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hn
  · have d : HasFDerivAt B (0 : Plane →L[ℝ] ℝ) (planeCoords 0) := by
      rw [map_zero,← m.slope]
      exact ((m.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt
        (by simp)).hasFDerivAt
    have := (HasFDerivAt.comp (g := B) (f := planeCoords) 0 d planeCoords.hasFDerivAt).fderiv
    rw [ContinuousLinearMap.zero_comp] at this
    exact this

/-- On the edge the chart maps the first coordinate direction to the radial direction. -/
theorem chart_radial {Y : ExteriorAmbient} (h0 : Y.ofLp 0 = 0) (hd : 0 < sphereChartDenom Y) :
    fderiv ℝ sphereChart Y sphereChartXAxis = (sphereChartDenom Y)⁻¹ • sphereChart Y := by
  have i : inner ℝ Y sphereChartXAxis = (0:ℝ) := by
    simp [sphereChartXAxis,PiLp.inner_apply,Fin.sum_univ_three,h0]
  have n : sphereChartNumeratorDerivative Y sphereChartXAxis = sphereChartXAxis := by
    simp [sphereChartNumeratorDerivative,i]
  have v : sphereChartInverseDenomDerivative Y sphereChartXAxis =
      (sphereChartDenom Y)⁻¹*(sphereChartDenom Y)⁻¹ := by
    have f : sphereChartFirstCoordinateCLM sphereChartXAxis = 1 := by
      simp [sphereChartFirstCoordinateCLM,sphereChartXAxis]
    simp [sphereChartInverseDenomDerivative,sphereChartDenomDerivative,i,f]
    try field_simp
  rw [sphereChart_fderiv Y hd.ne']
  unfold sphereChartDerivative
  rw [add_apply,smul_apply,n,ContinuousLinearMap.smulRight_apply,v]
  unfold sphereChart
  rw [smul_add,smul_smul]

/-- The annulus meets the sphere orthogonally. -/
theorem position_normal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (φ : ℝ) :
    inner ℝ (annulusPosition c (Real.artanh c) φ) (annulusNormal (Real.artanh c) φ) = (0:ℝ) := by
  have mem : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hc1⟩
  have sc := Real.sin_sq_add_cos_sq φ
  simp only [annulusPosition,annulusCoordinates,annulusNormal,annulusRadius_boundary hc hc1,
    annulusHeight_boundary,Real.cosh_artanh mem,Real.tanh_artanh mem,PiLp.inner_apply,
    Fin.sum_univ_three]
  simp
  linear_combination (-c*Real.sqrt (1-c^2))*sc

/-- **The Neumann condition along the edge**, on a disk of uniform size. -/
theorem marked_edge {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      ∀ B : Plane → ℝ, ContDiffOn ℝ ∞ B (ball 0 r) → (∀ x ∈ ball (0:Plane) r, |B x| ≤ K*‖x‖) →
        (∀ x ∈ ball (0:Plane) r, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
          nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
        AuxGraph.EdgeFlat δ fun x : EPlane => B (x 0,x 1) := by
  obtain ⟨δ₁,h₁,hr₁,normal⟩ := marked_normal hK hr
  obtain ⟨ε,δ₂,hε,h₂,chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  let δ := min δ₁ (min δ₂ (ε/4))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,(min_le_left _ _).trans hr₁,?_⟩
  intro d hd hd1 φ c B sB bB hB x hx h0
  rw [mem_ball_zero_iff] at hx
  simp only [δ,lt_min_iff] at hx
  obtain ⟨x₁,x₂,x₃⟩ := hx
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have np : ‖((x 0,x 1) : Plane)‖ ≤ ‖x‖ := planeCoords_norm x
  obtain ⟨w,hw,hwx,_⟩ := hB (x 0,x 1) (by rw [mem_ball_zero_iff]; linarith)
  obtain ⟨inj,cover⟩ := chart d hd hd1 φ
  have w0 : w.1 = 0 := by
    obtain ⟨w',⟨m,e,s₁,s₂,_⟩,_⟩ := cover (x 0,x 1) (by rw [mem_closedBall_zero_iff]; linarith)
    have : w = w' := inj (by rw [mem_ball_zero_iff]; linarith) m (hwx.trans e.symm)
    rw [this]
    have z : ((x 0,x 1) : Plane).1 = 0 := h0
    refine le_antisymm (not_lt.mp fun h => ?_) (s₁.mpr z.ge)
    exact (s₂.mp h).ne' z
  obtain ⟨dY,e₁,e₂⟩ := normal d hd hd1 φ B sB bB hB x x₁ w hw hwx
  rw [w0,add_zero] at e₁ e₂
  set Y := AuxGraph.emb x (B (x 0,x 1))
  set g := AuxGraph.grad (fun x : EPlane => B (x 0,x 1)) x
  have Y0 : Y.ofLp 0 = 0 := by
    simp only [Y,AuxGraph.emb]
    simpa [sphereChartHorizontalInclusion,sphereChartVertical] using h0
  have z : inner ℝ (sphereChart Y)
      (sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical g) = (0:ℝ) := by
    rw [← e₁,← e₂,← markInverse_apply,← markInverse_apply,LinearIsometryEquiv.inner_map_map]
    exact position_normal hc.1 hc.2 _
  have rad := chart_radial Y0 dY
  have z' : inner ℝ (fderiv ℝ sphereChart Y sphereChartXAxis)
      (sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical g) = (0:ℝ) := by
    rw [rad,real_inner_smul_left,z,mul_zero]
  unfold sphereChartGraphNormal at z'
  rw [sphereChart_fderiv_inner _ _ _ dY.ne',real_inner_smul_right] at z'
  have ig : inner ℝ sphereChartXAxis (-(sphereChartHorizontalInclusion g)+sphereChartVertical) =
      -g.ofLp 0 := by
    simp [sphereChartXAxis,sphereChartHorizontalInclusion,sphereChartVertical,PiLp.inner_apply,
      Fin.sum_univ_three]
  rw [ig] at z'
  have p : 0 < sphereChartDenom Y/Real.sqrt (1+‖g‖^2) := by positivity
  have := (div_eq_zero_iff.mp z').resolve_right (by positivity)
  have := (mul_eq_zero.mp this).resolve_left p.ne'
  exact neg_eq_zero.mp this

end SteklovLean.Realization.Finite.InitialError
