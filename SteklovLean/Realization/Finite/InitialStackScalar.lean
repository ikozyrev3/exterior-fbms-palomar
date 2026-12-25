module

public import SteklovLean.Realization.Finite.ArticleStackingGapEstimate
public import SteklovLean.Realization.Finite.InitialOuterHeight
public import SteklovLean.Realization.Finite.InitialStackFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The height over the recentered annulus is the field of the sheet

Over the critical annulus in the recentered frame the vertical height `m ± v`, moved by the factors of
the two frames, has the field of the adjacent sheet as its normal scalar.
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

theorem area_grad {B : Plane → ℝ} {y : EPlane} (hB : DifferentiableAt ℝ B (planeCoords y)) :
    Real.sqrt (1+‖AuxGraph.grad (fun y : EPlane => B (planeCoords y)) y‖^2) =
      stackGraphArea B (planeCoords y) := by
  have e : fderiv ℝ (fun y : EPlane => B (planeCoords y)) y =
      (fderiv ℝ B (planeCoords y)).comp planeCoords :=
    (HasFDerivAt.comp (g := B) (f := planeCoords) y hB.hasFDerivAt planeCoords.hasFDerivAt).fderiv
  have c (i : Fin 2) : (AuxGraph.grad (fun y : EPlane => B (planeCoords y)) y).ofLp i =
      fderiv ℝ B (planeCoords y) (planeCoords (EuclideanSpace.single i 1)) := by
    have h := congrArg (fun T : EPlane →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
      (AuxGraph.grad_spec (fun y : EPlane => B (planeCoords y)) y)
    rw [e] at h
    simpa [EuclideanSpace.inner_single_right] using h.symm
  have p0 : planeCoords (EuclideanSpace.single 0 1) = (1,0) := by
    change ((EuclideanSpace.single (0:Fin 2) (1:ℝ)) 0,(EuclideanSpace.single (0:Fin 2) (1:ℝ)) 1) = _
    simp
  have p1 : planeCoords (EuclideanSpace.single 1 1) = (0,1) := by
    change ((EuclideanSpace.single (1:Fin 2) (1:ℝ)) 0,(EuclideanSpace.single (1:Fin 2) (1:ℝ)) 1) = _
    simp
  unfold stackGraphArea
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,c,c,p0,p1,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,
    sq_abs,add_assoc]

theorem emb_lift (y : EPlane) (c : ℝ) : AuxGraph.emb y c = articleVerticalProductCLM (planeCoords y,c) := by
  ext i
  fin_cases i <;> simp [articleVerticalProductCLM,AuxGraph.emb,planeCoords,
    sphereChartHorizontalInclusion,sphereChartVertical]

/-- The vertical half gap is the native half gap times the vertical factor of the annulus. -/
theorem stackGap_factor {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (ell : ℕ) {n : ℕ → ℕ}
    (a : (i : ℕ) → Fin (n i) → Real.Angle) (s : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ) (i : ℕ)
    (j : Fin (n i)) {x : Plane} (hx : ‖x‖ ≤ δ) (h0 : 0 ≤ x.1)
    (hB : DifferentiableAt ℝ (markBase W) x) :
    stackGap W ell a s α i j (⟨x.1,x.2⟩ : ℂ) = verticalFactor (markBase W) x*
      stackingHalfGap ell n a s α i (collarSource (4/5) (a i j) ((4/5:ℝ) • W x)) := by
  obtain ⟨i₁,_,i₃,_⟩ := hW.inverse 0 x (mem_closedBall_zero_iff.mpr hx)
  have w0 : 0 ≤ (W x).1 := i₃.mpr h0
  have eB : boundaryBaseHeight (4/5) (a i j).toReal W = fun z : ℂ => markBase W (z.re,z.im) := by
    funext z
    unfold boundaryBaseHeight markBase
    rw [nativeBoundaryChartHeight_rotate]
  have eA : heightGraphAreaDensity (boundaryBaseHeight (4/5) (a i j).toReal W) (⟨x.1,x.2⟩ : ℂ) =
      stackGraphArea (markBase W) x := by
    rw [eB]
    have d : HasFDerivAt (fun z : ℂ => markBase W (z.re,z.im))
        ((fderiv ℝ (markBase W) x).comp (Complex.reCLM.prod Complex.imCLM)) (⟨x.1,x.2⟩ : ℂ) :=
      HasFDerivAt.comp (g := markBase W) (f := Complex.reCLM.prod Complex.imCLM) (⟨x.1,x.2⟩ : ℂ)
        hB.hasFDerivAt (Complex.reCLM.prod Complex.imCLM).hasFDerivAt
    unfold heightGraphAreaDensity stackGraphArea
    rw [d.fderiv]
    simp
  have eD : nativeBoundaryVerticalDenom (4/5) (a i j).toReal (W x) =
      stackGraphDenom (markBase W) x := by
    rw [nativeBoundaryVerticalDenom_rotate]
    unfold nativeBoundaryVerticalDenom stackGraphDenom
    congr 1
    have h0 := congrArg Prod.fst i₁
    have h1 := congrArg Prod.snd i₁
    ext k
    fin_cases k
    · refine Eq.trans h0 ?_
      simp [articleVerticalProductCLM]
    · refine Eq.trans h1 ?_
      simp [articleVerticalProductCLM]
    · refine Eq.trans (show _ = markBase W x from rfl) ?_
      simp [articleVerticalProductCLM]
  unfold stackGap stackingVerticalHalfGapPullback verticalFactor
  rw [eA,dite_eq_left w0]
  dsimp only
  have eq : collarSource (4/5) (a i j) ((4/5:ℝ) • W x) =
      ((⟨Real.artanh (4/5)+(W x).1,le_add_of_nonneg_right w0⟩,
        a i j+((W x).2 : Real.Angle)) : stackCylinder) := by
    rw [(collarSource_position (c := 4/5) (by norm_num) (a i j) w0).2.2]
    refine Prod.ext rfl ?_
    change (((a i j).toReal+(W x).2 : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
  rw [eD,eq]
  ring

/-- **The moved height is the field.** Over the recentered annulus the height `m + σ v`, moved by the
factors of the two frames, has normal scalar equal to the middle field plus `σ` times the half gap at
the source point. For `σ = 1` this is the field of the upper sheet, for `σ = -1` of the lower one. -/
theorem stack_scalar {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (ell : ℕ) {n : ℕ → ℕ}
    (a : (i : ℕ) → Fin (n i) → Real.Angle) (s : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ) (i : ℕ)
    (j : Fin (n i)) {ψ : middlePoles n i → ℝ}
    (hψ : middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ)
    (X₀ : Plane → Plane) (B₀ : Plane → ℝ) (y : EPlane) (hx : ‖X₀ (planeCoords y)‖ ≤ δ)
    (h0 : 0 ≤ (X₀ (planeCoords y)).1) (hB : DifferentiableAt ℝ (markBase W) (X₀ (planeCoords y)))
    (hB₀ : DifferentiableAt ℝ B₀ (planeCoords y))
    (hY : 0 < sphereChartDenom (AuxGraph.emb y (B₀ (planeCoords y))))
    (hF : 0 < verticalFactor (markBase W) (X₀ (planeCoords y)))
    (hr : ∀ l, ψ l+(W (X₀ (planeCoords y))).2 ∈ Ioo (0:ℝ) (2*Real.pi)) (σ : ℝ) :
    let q := collarSource (4/5) (a i j) ((4/5:ℝ) • W (X₀ (planeCoords y)))
    let u := stackingSheetField ell n a s α
    let S := AuxGraph.scalar true (AuxGraph.emb y (B₀ (planeCoords y)))
      (AuxGraph.grad (fun y : EPlane => B₀ (planeCoords y)) y)
      (movedScalar W X₀ B₀ (fun x => middleHeight W (((α i+α (i+1))/2,(middleWeight s i ell,ψ)),x)+
        σ*stackGap W ell a s α i j (⟨x.1,x.2⟩ : ℂ)) y)
    S = (u i q+u (i+1) q)/2+σ*((u (i+1) q-u i q)/2) := by
  intro q u S
  set x := X₀ (planeCoords y)
  obtain ⟨_,_,i₃,_⟩ := hW.inverse 0 x (mem_closedBall_zero_iff.mpr hx)
  have w0 : 0 ≤ (W x).1 := i₃.mpr h0
  have eq : q = ((⟨stackTime+(W x).1,le_add_of_nonneg_right w0⟩,
        (show AddCircle (2*Real.pi) from a i j)+((W x).2 : AddCircle (2*Real.pi))) : stackCylinder) := by
    refine (collarSource_position (c := 4/5) (by norm_num) (a i j) w0).2.2.trans ?_
    refine Prod.ext rfl ?_
    change (((a i j).toReal+(W x).2 : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
    rfl
  have eM := middleField_eq a s α i hψ (W x) w0 hr
  rw [← eq] at eM
  have eH : middleHeight W (((α i+α (i+1))/2,(middleWeight s i ell,ψ)),x) =
      verticalFactor (markBase W) x*((u i q+u (i+1) q)/2) := by
    unfold middleHeight verticalFactor
    exact congrArg (_*·) eM
  have eG := stackGap_factor hW ell a s α i j hx h0 hB
  have den : AuxGraph.den true (AuxGraph.emb y (B₀ (planeCoords y))) =
      stackGraphDenom B₀ (planeCoords y) := by
    unfold stackGraphDenom
    rw [← emb_lift]; rfl
  have pB : 0 < verticalFactor B₀ (planeCoords y) :=
    verticalFactor_pos B₀ (by unfold stackGraphDenom; rw [← emb_lift]; exact hY)
  change (verticalFactor B₀ (planeCoords y)/verticalFactor (markBase W) x*
    (middleHeight W (((α i+α (i+1))/2,(middleWeight s i ell,ψ)),x)+
      σ*stackGap W ell a s α i j (⟨x.1,x.2⟩ : ℂ)))/_ = _
  rw [eH,eG,den,area_grad hB₀]
  change _/verticalFactor B₀ (planeCoords y) = _
  have hg : stackingHalfGap ell n a s α i q = (u (i+1) q-u i q)/2 := rfl
  change verticalFactor B₀ (planeCoords y)/verticalFactor (markBase W) x*
    (verticalFactor (markBase W) x*((u i q+u (i+1) q)/2)+
      σ*(verticalFactor (markBase W) x*stackingHalfGap ell n a s α i q))/_ = _
  rw [hg]
  field_simp

end SteklovLean.Realization.Finite.InitialError
