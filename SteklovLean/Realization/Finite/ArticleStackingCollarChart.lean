module

public import SteklovLean.Realization.Finite.ArticleStackingEdgeMonotone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The horizontal collar chart in a moved cut frame. Its differential at a mark
is `4/5` times the identity, uniformly for small offset and slope of the frame. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph (normalPhase endpoint)

private abbrev Plane := ℝ × ℝ
private abbrev Box := Plane × ℝ
private abbrev Frame := ℝ × (ℝ × ℝ)

/-- The two horizontal coordinates of a chart point. -/
def horizontalCoord : ExteriorAmbient →L[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

def cutCollarPoint (c : ℝ) (z : Frame × Box) : ExteriorAmbient :=
  articleHalfRecenteringQTranspose z.1.2.1 z.1.2.2
    (articleAnnulusInverseFrameLinear c z.1.1 0
      (endpoint (collarPhase (edgeMark c z.1.1,z.2),z.2.2)))

def cutCollarChart (c : ℝ) (z : Frame × Box) : Box :=
  (horizontalCoord (sphereChartInverse (cutCollarPoint c z)),c*z.2.2)

theorem cutCollarChart_zero (c θ : ℝ) (w : Box) :
    cutCollarChart c ((θ,(0,0)),w) = collarChart (edgeMark c θ,w) := by
  unfold cutCollarChart collarChart cutCollarPoint
  dsimp only
  rw [articleHalfRecenteringQTranspose_zero_parameters]
  rfl

private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

theorem collarPhase_centre (c θ : ℝ) :
    collarPhase (edgeMark c θ,0) = normalPhase c (Real.artanh c,θ) := by
  simp [collarPhase,edgeMark]

theorem cutCollarPhase_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Box => collarPhase (edgeMark c z.1.1,z.2))
      ((θ,(0,0)),0) := by
  have h : ContDiffAt ℝ ∞ collarPhase
      ((fun z : Frame × Box => (edgeMark c z.1.1,z.2)) ((θ,(0,0)),0)) :=
    collarPhase_smooth hc hc1 θ
  have hm : ContDiffAt ℝ ∞ (fun z : Frame × Box => (edgeMark c z.1.1,z.2))
      ((θ,(0,0)),0) := by
    unfold edgeMark
    fun_prop
  exact ContDiffAt.comp (g := collarPhase) (f := fun z : Frame × Box => (edgeMark c z.1.1,z.2))
    _ h hm

theorem cutCollarEndpoint_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Box =>
      endpoint (collarPhase (edgeMark c z.1.1,z.2),z.2.2)) ((θ,(0,0)),0) := by
  have h : ContDiffAt ℝ ∞ endpoint
      ((fun z : Frame × Box => (collarPhase (edgeMark c z.1.1,z.2),z.2.2))
        ((θ,(0,0)),0)) := by
    change ContDiffAt ℝ ∞ endpoint (collarPhase (edgeMark c θ,0),0)
    rw [collarPhase_centre]
    exact (boundary_endpoint hc hc1 θ).1
  have hs : ContDiffAt ℝ ∞ (fun z : Frame × Box => z.2.2) ((θ,(0,0)),0) := by fun_prop
  exact ContDiffAt.comp (g := endpoint)
    (f := fun z : Frame × Box => (collarPhase (edgeMark c z.1.1,z.2),z.2.2))
    _ h ((cutCollarPhase_smooth hc hc1 θ).prodMk hs)

theorem cutCollarFrame_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Box => articleAnnulusInverseFrameLinear c z.1.1 0
      (endpoint (collarPhase (edgeMark c z.1.1,z.2),z.2.2))) ((θ,(0,0)),0) := by
  let x : Frame × Box := ((θ,(0,0)),0)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun z : Frame × Box => -z.1.1) x by fun_prop).prodMk
      (cutCollarEndpoint_smooth hc hc1 θ))
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun _ : Frame × Box =>
      ((articleAnnulusBoundaryChartDisplacement c,0) : ℝ × ℝ)) x by fun_prop).prodMk hR)
  simp only [articleAnnulusInverseFrameLinear_apply,articleAnnulusHalfCenterFrame_inverse_apply]
  exact hQ

theorem cutCollarPoint_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (cutCollarPoint c) ((θ,(0,0)),0) :=
  recentering_contDiffAt (g := fun z : Frame × Box => z.1.2) contDiffAt_fst.snd
    (cutCollarFrame_smooth hc hc1 θ)

theorem cutCollarPoint_centre {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    cutCollarPoint c ((θ,(0,0)),0) = sphereChartXAxis := by
  change articleHalfRecenteringQTranspose 0 0 (articleAnnulusInverseFrameLinear c θ 0
    (endpoint (collarPhase (edgeMark c θ,0),(0:ℝ)))) = _
  rw [articleHalfRecenteringQTranspose_zero_parameters,collarPhase_centre,
    (boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
  exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0

theorem cutCollarChart_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (cutCollarChart c) ((θ,(0,0)),0) := by
  have hV := cutCollarPoint_smooth hc hc1 θ
  have he := cutCollarPoint_centre hc hc1 θ
  let x : Frame × Box := ((θ,(0,0)),0)
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (cutCollarPoint c x) := by
    rw [he]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).of_le (by simp)
  have hh := horizontalCoord.contDiff.contDiffAt.comp x (hi.comp x hV)
  have hs : ContDiffAt ℝ ∞ (fun z : Frame × Box => c*z.2.2) x := by fun_prop
  exact hh.prodMk hs

theorem cutCollarChart_linear {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    horizontalPartialDerivative (cutCollarChart c) ((θ,(0,0)),0) =
      c • ContinuousLinearMap.id ℝ Box := by
  rw [← collarChart_linear hc hc1 θ]
  unfold horizontalPartialDerivative
  congr 1
  funext w
  exact cutCollarChart_zero c θ w

/-- Horizontal coordinates of an ambient point in the cut frame. -/
def stackCollarCoord (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) : Plane :=
  horizontalCoord (sphereChartInverse (stackCutFrame θ b p Z))


theorem stackCollarChart_graph (θ : Real.Angle) (b p : ℝ) (q : stackCylinder)
    (f : stackCylinder → ℝ) :
    (cutCollarChart (4/5) ((θ.toReal,(b,p)),(collarLift θ q,f q))).1 =
      stackCollarCoord θ b p (outerSheet (4/5) f q) := by
  let u := θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  have hu : (u : AddCircle (2*Real.pi)) = q.2 := by
    unfold u
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _,
      show ((Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))) : AddCircle (2*Real.pi)) =
        q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,add_sub_cancel]
  have h : (annulusCylinderPosition (4/5) q,articleAnnulusCylinderNormal (4/5) q) =
      collarPhase (edgeMark (4/5) θ.toReal,(collarLift θ q,f q)) := by
    change (_,_) = normalPhase (4/5) (Real.artanh (4/5)+((q.1 : ℝ)-Real.artanh (4/5)),u)
    rw [add_sub_cancel]
    have eq : q = (q.1,(u : AddCircle (2*Real.pi))) := Prod.ext rfl hu.symm
    conv_lhs => rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = stackCollarCoord θ b p (endpoint ((annulusCylinderPosition (4/5) q,
    articleAnnulusCylinderNormal (4/5) q),f q))
  rw [h]
  rfl

/-- Uniform linearization of the moved collar chart. -/
theorem stackCollarChart_error {m : ℝ} (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : Real.Angle) (b p : ℝ) (x y : Box), |b| < ε → |p| < ε →
      ‖x‖ < ε → ‖y‖ < ε →
      ‖(cutCollarChart (4/5) ((θ.toReal,(b,p)),y)).1 -
        (cutCollarChart (4/5) ((θ.toReal,(b,p)),x)).1 - (4/5:ℝ) • (y.1-x.1)‖ ≤ m*‖y-x‖ := by
  let K : Set (Frame × Box) := (fun t : ℝ => ((t,(0,0)),0)) '' Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨ε,hε,H⟩ := uniform_nearby_linearization (cutCollarChart (4/5)) (4/5) K hK hm
    (by rintro _ ⟨t,_,rfl⟩; exact cutCollarChart_smooth (by norm_num) (by norm_num) t)
    (by rintro _ ⟨t,_,rfl⟩; exact cutCollarChart_linear (by norm_num) (by norm_num) t)
  refine ⟨ε,hε,?_⟩
  intro θ b p x y hb hp hx hy
  have h := H ((θ.toReal,(0,0)),0) ⟨_,abs_le.mp (Real.Angle.abs_toReal_le_pi θ),rfl⟩
    (θ.toReal,(b,p)) (by simp [Prod.dist_eq,hb,hp])
    x (by simpa [mem_ball] using hx) y (by simpa [mem_ball] using hy)
  exact (norm_fst_le _).trans h

end SteklovLean.Realization.Finite.BridgeScale
