module

public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly
public import SteklovLean.Realization.Finite.GraphEquationDivergence
public import SteklovLean.Realization.Finite.InitialOuterHeight

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at a half centre: the data of the normal graph

The vertical half gap on the wide annulus corresponds, in the form used for auxiliary normal graphs, to
the doubling field itself on the retained sheet over the annulus.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The area density of a height function is the length factor of its gradient. -/
theorem density_grad {B : Plane → ℝ} {x : EPlane} (h : DifferentiableAt ℝ B (x 0,x 1)) :
    heightGraphAreaDensity (pull B) (complexPlaneIsometry.symm x) =
      Real.sqrt (1+‖AuxGraph.grad (fun x : EPlane => B (x 0,x 1)) x‖^2) := by
  let f : EPlane → ℝ := fun x => B (x 0,x 1)
  have hf : DifferentiableAt ℝ f x := DifferentiableAt.comp (g := B) (f := planeCoords) x h
    planeCoords.differentiableAt
  have e : pull B = f ∘ complexPlaneIsometry := by
    ext z
    simp [pull,f,complexPlaneIsometry]
  have d (z : ℂ) : fderiv ℝ (pull B) (complexPlaneIsometry.symm x) z =
      inner ℝ (AuxGraph.grad f x) (complexPlaneIsometry z) := by
    have hx : HasFDerivAt f (fderiv ℝ f x) (complexPlaneIsometry (complexPlaneIsometry.symm x)) := by
      rw [LinearIsometryEquiv.apply_symm_apply]; exact hf.hasFDerivAt
    have := hx.comp (complexPlaneIsometry.symm x)
      (complexPlaneIsometry.toContinuousLinearEquiv.hasFDerivAt)
    rw [e,this.fderiv,AuxGraph.grad_spec]
    rfl
  have e0 : inner ℝ (AuxGraph.grad f x) (complexPlaneIsometry 1) = (AuxGraph.grad f x) 0 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,complexPlaneIsometry]
  have e1 : inner ℝ (AuxGraph.grad f x) (complexPlaneIsometry Complex.I) = (AuxGraph.grad f x) 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,complexPlaneIsometry]
  unfold heightGraphAreaDensity
  rw [d,d,e0,e1,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
    sq_abs,add_assoc]

/-- **The normal graph over the marked chart is the normal graph over the annulus.** -/
theorem mark_endpoint {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      ∀ B : Plane → ℝ, ContDiffOn ℝ ∞ B (ball 0 r) → (∀ x ∈ ball (0:Plane) r, |B x| ≤ K*‖x‖) →
        (∀ x ∈ ball (0:Plane) r, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
          nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
        ∀ x : EPlane, ‖x‖ < δ → ∀ w : Plane, ‖w‖ ≤ 4*‖((x 0,x 1) : Plane)‖ →
          nativeBoundaryHorizontal c φ.toReal w = (x 0,x 1) → ∀ hw : 0 ≤ w.1,
          let Bt := fun x : EPlane => B (x 0,x 1)
          let Y := AuxGraph.emb x (Bt x)
          AuxGraph.chart true (markFrameAt c φ.toReal) Y =
              annulusPosition c (Real.artanh c+w.1) (φ.toReal+w.2) ∧
          AuxGraph.normal true (markFrameAt c φ.toReal) Y (AuxGraph.grad Bt x) =
              annulusNormal (Real.artanh c+w.1) (φ.toReal+w.2) ∧
          ∀ {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData c U V) (τ sign : ℝ),
            AuxGraph.scalar true Y (AuxGraph.grad Bt x)
              (sign*(heightGraphAreaDensity (pull B) (complexPlaneIsometry.symm x)*
                finiteDoublingVerticalHalfGapPullback φ.toReal τ d A w)) =
              sign*finiteDoublingField τ d A (collarSource c φ (c • w)) := by
  obtain ⟨δ,hδ,hr1,normal⟩ := marked_normal hK hr
  refine ⟨δ,hδ,hr1,?_⟩
  intro d hd hd1 φ c B sB bB hB x hx w hw hwx hw0 Bt Y
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  obtain ⟨dY,e₁,e₂⟩ := normal d hd hd1 φ B sB bB hB x hx w hw hwx
  have hxr : ((x 0,x 1) : Plane) ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff]; exact (planeCoords_norm x).trans_lt (hx.trans_le hr1)
  have e₁' : markInverse c φ.toReal (annulusPosition c (Real.artanh c+w.1) (φ.toReal+w.2)) =
      sphereChart Y := e₁
  have e₂' : markInverse c φ.toReal (annulusNormal (Real.artanh c+w.1) (φ.toReal+w.2)) =
      sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical
        (AuxGraph.grad Bt x) := e₂
  refine ⟨?_,?_,?_⟩
  · change (markInverse c φ.toReal).symm (sphereChart Y) = _
    rw [← e₁',LinearIsometryEquiv.symm_apply_apply]
  · have hchart : AuxGraph.chart true (markFrameAt c φ.toReal) =
        fun Y => (markInverse c φ.toReal).symm (sphereChart Y) := by
      ext1 Z; rfl
    have df : HasFDerivAt (AuxGraph.chart true (markFrameAt c φ.toReal))
        (((markInverse c φ.toReal).symm.toContinuousLinearEquiv :
          ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ sphereChart Y)) Y := by
      rw [hchart]
      refine ((markInverse c φ.toReal).symm.toContinuousLinearEquiv.hasFDerivAt).comp Y ?_
      have : DifferentiableAt ℝ sphereChart Y := (sphereChart_contDiffAt_of_denom_ne Y dY.ne').differentiableAt
        (by simp)
      exact this.hasFDerivAt
    unfold AuxGraph.normal
    rw [df.fderiv]
    change (markInverse c φ.toReal).symm (sphereChartGraphNormal Y sphereChartHorizontalInclusion
      sphereChartVertical (AuxGraph.grad Bt x)) = _
    rw [← e₂',LinearIsometryEquiv.symm_apply_apply]
  · intro U V _ _ A τ sign
    have hY : articleActualAnnulusChart c φ.toReal 0 (Real.artanh c+w.1) (φ.toReal+w.2) = Y := by
      change sphereChartInverse (markInverse c φ.toReal _) = _
      rw [e₁']
      exact sphereChartInverse_leftInverse_of_denom_pos _ dY
    have hfield : finiteDoublingVerticalHalfGapPullback φ.toReal τ d A w =
        sphereChartDenom Y*finiteDoublingField τ d A (collarSource c φ (c • w)) := by
      unfold finiteDoublingVerticalHalfGapPullback
      rw [dite_eq_left (le_add_of_nonneg_right hw0),hY,(collarSource_position hc.1 φ hw0).2.2]
      unfold finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph
      ring
    have hs := density_grad (((sB.contDiffAt (isOpen_ball.mem_nhds hxr)).differentiableAt (by simp)))
    unfold AuxGraph.scalar
    rw [hfield,hs]
    change _/(sphereChartDenom Y*Real.sqrt (1+‖AuxGraph.grad Bt x‖^2)) = _
    have hn : Real.sqrt (1+‖AuxGraph.grad Bt x‖^2) ≠ 0 := by positivity
    have hD := dY.ne'
    change sign*(Real.sqrt (1+‖AuxGraph.grad Bt x‖^2)*(sphereChartDenom Y*
      finiteDoublingField τ d A (collarSource c φ (c • w))))/_ = _
    generalize Real.sqrt (1+‖AuxGraph.grad Bt x‖^2) = N at hn ⊢
    generalize sphereChartDenom Y = D at hD ⊢
    field_simp

end SteklovLean.Realization.Finite.InitialError
