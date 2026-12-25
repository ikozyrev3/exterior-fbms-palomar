module

public import SteklovLean.Realization.Finite.ArticleCollarFrontier
public import SteklovLean.Realization.Finite.ArticleForcedExtendedRectangle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Actual attaching arcs for the two ends of the extended half-bridge rectangle. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def collarRay (ρ : ℝ) (φ : coreAngles) := ray φ.val (4*ρ)

theorem collarRay_range {ρ : ℝ} (hr : 0 < ρ) :
    range (collarRay ρ) = collarArc ρ := by
  ext y
  constructor
  · rintro ⟨φ,rfl⟩
    refine ⟨mul_nonneg (by positivity : 0 ≤ 4*ρ) (Real.cos_nonneg_of_mem_Icc φ.property),?_⟩
    apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (by positivity)).mp
    rw [physicalRadiusFlatDisplacement_sq]
    exact ray_square _ _
  · intro hy
    have he : articlePregluingRadiusSq y = (4*ρ)^2 := by
      rw [← hy.2,physicalRadiusFlatDisplacement_sq]
      rfl
    obtain ⟨s,hs,φ,e⟩ := ray_surjective hr (x := y) ⟨hy.1,by rw [he]; constructor <;> nlinarith⟩
    have h : s = 4*ρ := by
      apply (sq_eq_sq₀ (hr.le.trans hs.1) (by positivity)).mp
      rw [← ray_square φ s,e,he]
    subst s
    exact ⟨φ,e⟩

theorem collarRay_injective {ρ : ℝ} (hr : 0 < ρ) : Function.Injective (collarRay ρ) := by
  intro φ ψ he
  apply Subtype.ext
  have h (α : coreAngles) : articlePregluingHalfAngle (collarRay ρ α) = α.val :=
    ray_half_angle (by positivity) (abs_le.mpr α.property)
  exact (h φ).symm.trans ((congrArg _ he).trans (h ψ))

theorem collarRay_mem {ρ : ℝ} (hr : 0 < ρ) (φ : coreAngles) :
    collarRay ρ φ ∈ halfAnnulus ρ := by
  apply collarArc_subset hr.le
  rw [← collarRay_range hr]
  exact mem_range_self _

def collarAtlas.arc (h : collarAtlas A τ d r) (i : Fin 2) (j : V) (φ : coreAngles) :=
  h.sheet i j (collarRay (Real.sqrt τ) φ)

theorem collarAtlas.arc_range (h : collarAtlas A τ d r) (ht : 0 < τ)
    (he : exactHalfFrontier A τ d r) (i : Fin 2) (j : V) :
    range (h.arc i j) = outerSheet c (doublingSheets τ d A i) ''
      frontier (removedRegion A τ d i (.inr j)) := by
  obtain ⟨h',H⟩ := he
  change range (outerSheet c (doublingSheets τ d A i) ∘
    (h.source i j ∘ collarRay (Real.sqrt τ))) = _
  rw [range_comp,range_comp,collarRay_range (Real.sqrt_pos.mpr ht),(H i j).1]

theorem collarAtlas.arc_embedding (h : collarAtlas A τ d r) (ht : 0 < τ)
    (i : Fin 2) (j : V) (hc : ContinuousOn (h.sheet i j) (halfAnnulus (Real.sqrt τ))) :
    IsClosedEmbedding (h.arc i j) := by
  have hr := Real.sqrt_pos.mpr ht
  have hh : Continuous (collarRay (Real.sqrt τ)) := by unfold collarRay ray; fun_prop
  have ha : Continuous (h.arc i j) := hc.comp_continuous hh (collarRay_mem hr)
  apply ha.isClosedEmbedding
  intro φ ψ he
  have heq (x : coreAngles) : collarCoord c (A.boundaryAngle j) (h.arc i j x) =
      collarRay (Real.sqrt τ) x := (h.source_spec i j (collarRay_mem hr x)).2.2
  exact collarRay_injective hr ((heq φ).symm.trans
    ((congrArg (collarCoord c (A.boundaryAngle j)) he).trans (heq ψ)))

def collarAtlas.outerData (h : collarAtlas A τ d r) (j : V) (s : ℝ) :=
  h.height (if s < 0 then 0 else 1) j

def collarAtlas.rectangle (h : collarAtlas A τ d r) (j : V)
    (χ : ℝ → ℝ) (a k b : ℝ) (B : ℝ → ℝ → ℝ) (gap : Plane → ℝ) : RectMap :=
  articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0 ∘
    extendedRectangle χ a k b (Real.sqrt τ) B gap (h.outerData j)

theorem collarAtlas.outerArc_eq (h : collarAtlas A τ d r) (ht : 0 < τ) (i : Fin 2) (j : V)
    (φ : coreAngles) :
    articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0
      (outerArc (Real.sqrt τ) (h.height i j) φ) = h.arc i j φ := by
  have he : outerArc (Real.sqrt τ) (h.height i j) φ =
      (articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0).symm
        (h.arc i j φ) := h.graph_eq i j ht (collarRay_mem (Real.sqrt_pos.mpr ht) φ)
  rw [he,AffineIsometryEquiv.apply_symm_apply]

theorem collarAtlas.rectangle_ends (h : collarAtlas A τ d r) (ht : 0 < τ) (j : V)
    (χ : ℝ → ℝ) (a k b : ℝ) (B : ℝ → ℝ → ℝ) (gap : Plane → ℝ) :
    startEdge (h.rectangle j χ a k b B gap) = h.arc 0 j ∧
    endEdge (h.rectangle j χ a k b B gap) = h.arc 1 j := by
  let R := articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0
  let F := extendedRectangle χ a k b (Real.sqrt τ) B gap (h.outerData j)
  have he := extendedRectangle_ends B gap (h.outerData j) χ a k b (Real.sqrt_pos.mpr ht)
  constructor <;> funext φ
  · change R (startEdge F φ) = _
    rw [show startEdge F = _ from he.1,show h.outerData j (-1) = h.height 0 j by
      norm_num [collarAtlas.outerData]]
    exact h.outerArc_eq ht 0 j φ
  · change R (endEdge F φ) = _
    rw [show endEdge F = _ from he.2,show h.outerData j 1 = h.height 1 j by
      norm_num [collarAtlas.outerData]]
    exact h.outerArc_eq ht 1 j φ

def attachedHalfEdges (A : FiniteDoublingData c U V) (τ d r η : ℝ) :=
  exactHalfFrontier A τ d r ∧ collarGraphs A τ d r η ∧
  ∃ h : collarAtlas A τ d r, ∀ j,
    (∀ i, IsClosedEmbedding (h.arc i j) ∧
      range (h.arc i j) = outerSheet c (doublingSheets τ d A i) ''
        frontier (removedRegion A τ d i (.inr j))) ∧
    ∀ (χ : ℝ → ℝ) (a k b : ℝ) (B : ℝ → ℝ → ℝ) (gap : Plane → ℝ),
      startEdge (h.rectangle j χ a k b B gap) = h.arc 0 j ∧
      endEdge (h.rectangle j χ a k b B gap) = h.arc 1 j

theorem attachedHalfEdges_of_graphs {η : ℝ} (ht : 0 < τ) (he : exactHalfFrontier A τ d r)
    (hg : collarGraphs A τ d r η) : attachedHalfEdges A τ d r η := by
  refine ⟨he,hg,?_⟩
  obtain ⟨h,H⟩ := hg
  exact ⟨h,fun j => ⟨fun i => ⟨h.arc_embedding ht i j (H i j).1,h.arc_range ht he i j⟩,
    h.rectangle_ends ht j⟩⟩

theorem matched_attachedHalfEdges (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        attachedHalfEdges A τ d r η := by
  obtain ⟨r,hr,H⟩ := matched_exactHalfFrontier γ b
  refine ⟨r,hr,fun η hη => ?_⟩
  obtain ⟨δ,κ,hδ,hκ,G⟩ := window_collarGraphs (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)) hη
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,W δ κ hδ hκ,G,P] with d h w g p F hF
  obtain ⟨z,hz,heq,hs,_,hw,hv,ha⟩ := w F hF
  obtain ⟨u,hu,_,hb⟩ := h F hF
  obtain ⟨v,hv',_,_,hp,_⟩ := p F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst u v
  exact ⟨z,hz,heq,attachedHalfEdges_of_graphs (finiteDoublingWaistScale_pos _ _) hb
    (g _ hv _ ha hs hw hp r hb.choose)⟩

theorem genusZero_attachedHalfEdges (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∀ᶠ d : ℝ in 𝓝[>] 0,
      attachedHalfEdges (genusZeroNativeData b d) (genusZeroWaist b d) d r η := by
  obtain ⟨r,hr,H⟩ := genusZero_exactHalfFrontier b
  refine ⟨r,hr,fun η hη => ?_⟩
  obtain ⟨δ,κ,hδ,hκ,G⟩ := window_collarGraphs (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hη
  filter_upwards [H,genusZero_window_height b hδ hκ,G,genusZero_proper_cuts b] with d h w g p
  exact attachedHalfEdges_of_graphs (genusZeroWaist_pos b d) h
    (g _ le_rfl _ (fun k => Fin.elim0 k) w.1 w.2.2 p.2 r h.choose)

end SteklovLean.Realization.Finite.BridgeScale
