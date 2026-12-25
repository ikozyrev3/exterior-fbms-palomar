module

public import SteklovLean.Realization.Finite.ArticleMatchedFullGraphs
public import SteklovLean.Realization.Finite.BridgeFullLinearVertical
public import SteklovLean.Realization.Finite.InitialFullEndpoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The actual outer graph at a full centre is the auxiliary normal graph
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
open AnnulusGraph (ExpEndpoint)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- If the endpoint of the auxiliary normal exponential map over `q` lies over the point `y` of the
matching annulus, its height is the value of the outer graph used in the full bridge. -/
theorem full_outer_height : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c →
    ∀ {U V : Type} [Fintype U] [Fintype V] {τ d : ℝ} {A : FiniteDoublingData c U V}, 0 < τ →
    Real.sqrt τ ≤ δ → fullShellControl A τ d 1 → fullShellDifference A τ d →
    ∀ (h : fullGraphs A τ d) (i : Fin 2) (j : U) (y : EPlane), ((y 0,y 1) : Plane) ∈ fullAnnulus (Real.sqrt τ) →
    let p := (A.fullPole j).val
    ∀ q ∈ fullShell p (Real.sqrt τ), ∀ H : ℝ,
      ExpEndpoint (annulusCylinderPosition c q) (articleAnnulusCylinderNormal c q)
        (doublingSheets τ d A i q) (AuxGraph.chart false (fullFrameAt hc hc1 p) (AuxGraph.emb y H)) →
      h.graph hc hc1 i j (y 0,y 1) = H := by
  obtain ⟨δ,hδ,sep⟩ := fullSheetPlane_separation
  refine ⟨δ/360,by positivity,?_⟩
  intro c hc hc1 hn U V _ _ τ d A ht hτ ctrl diff h i j y hy p q hq H hE
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨_,_,c₁,c₂,_⟩ := ctrl i j
  let f := doublingSheets τ d A i
  obtain ⟨_,_,hm,he,_⟩ := (h hc hc1 i j).choose_spec.choose_spec
  let g := (h hc hc1 i j).choose
  let v := h.graph hc hc1 i j
  have hg : g (y 0,y 1) ∈ fullShell p (Real.sqrt τ) := hm hy
  have eg : fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v (y 0,y 1)) =
    outerSheet c f (g (y 0,y 1)) := he _ hy
  have small (q) (hq : q ∈ fullShell p (Real.sqrt τ)) : ‖cylinderPoleCoordinates p q‖ ≤ δ := by
    obtain ⟨_,_,a⟩ := fullShell_coordinates hn hρ p q hq
    exact ((physicalRadiusFlatDisplacement_norm_bounds _).1.trans a).trans (by linarith)
  have hn1 : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have flat := AnnulusGraph.relative_flat (p := annulusCylinderPosition c q)
    (v := articleAnnulusCylinderNormal c q) (h := f q) (by rw [hn1,mul_one]; exact c₁ q hq)
  have eq₀ : outerSheet c f q = AuxGraph.chart false (fullFrameAt hc hc1 p) (AuxGraph.emb y H) :=
    flat.1.trans ((flat.2.1 _).mp hE)
  have ec : AuxGraph.chart false (fullFrameAt hc hc1 p) (AuxGraph.emb y H) =
      fullPlace hc hc1 p (articlePregluingVerticalGraphPoint (fun _ => H) (y 0,y 1)) := by
    have : AuxGraph.emb y H = articlePregluingVerticalGraphPoint (fun _ => H) (y 0,y 1) := by
      ext k
      fin_cases k <;> simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical,
        articlePregluingVerticalGraphPoint]
    rw [this]; rfl
  have proj (F : Plane → ℝ) : articlePregluingVerticalGraphProjection
      (articlePregluingVerticalGraphPoint F (y 0,y 1)) = (y 0,y 1) := by
    simp [articlePregluingVerticalGraphProjection,articlePregluingVerticalGraphPoint]
  have e₁ : fullSheetPlane hc hc1 p f q = (y 0,y 1) := by
    unfold fullSheetPlane
    rw [eq₀,ec,Homeomorph.symm_apply_apply,proj]
  have e₂ : fullSheetPlane hc hc1 p f (g (y 0,y 1)) = (y 0,y 1) := by
    unfold fullSheetPlane
    rw [← eg,Homeomorph.symm_apply_apply,proj]
  have hL : 1/4 ≤ annulusRadius c p.1 := hn.trans
    (le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _))
  have s := sep hc hc1 p q (g (y 0,y 1)) f (small q hq) (small _ hg) (c₁ q hq) (c₁ _ hg)
    ((c₂ q hq).trans (by linarith)) (diff i j q hq _ hg)
  rw [e₁,e₂,sub_self,norm_zero] at s
  have eqq : q = g (y 0,y 1) := by
    apply cylinderPoleCoordinates_injective p
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    exact nonpos_of_mul_nonpos_right s (by linarith)
  have last := (fullPlace hc hc1 p).injective (eg.trans ((congrArg (outerSheet c f) eqq.symm).trans (eq₀.trans ec)))
  have := congrArg (fun X : ExteriorAmbient => X.ofLp 2) last
  simpa [articlePregluingVerticalGraphPoint] using this

end SteklovLean.Realization.Finite.InitialError
