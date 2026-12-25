module

public import SteklovLean.Realization.Finite.ArticleFullLocalization
public import SteklovLean.Realization.Finite.ArticleFullShellDifference
public import SteklovLean.Realization.Finite.ArticleMatchedPositive

@[expose] public section

/-! Full attachment circles on the two actual matched sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ}
variable {A : FiniteDoublingData c U V}

def fullGraphs (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ (hc : 0 < c) (hc1 : c < 1) (i : Fin 2) (j : U),
    let p := (A.fullPole j).val
    let ρ := Real.sqrt τ
    let f := doublingSheets τ d A i
    ∃ (g : ℝ × ℝ → HalfCylinder (Real.artanh c)) (v : ℝ × ℝ → ℝ),
      ContinuousOn g (fullAnnulus ρ) ∧ ContinuousOn v (fullAnnulus ρ) ∧
      MapsTo g (fullAnnulus ρ) (fullShell p ρ) ∧
      (∀ x ∈ fullAnnulus ρ, fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v x) =
        outerSheet c f (g x)) ∧
      g '' range (fullRay (4*ρ)) = frontier (removedRegion A τ d i (.inl j)) ∧
      MapsTo g (fullCircle ρ) (verticalSheets A τ d i)

theorem matched_fullGraphs (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ fullGraphs A τ d ∧ separateShells A τ ∧
          IsClosedEmbedding (verticalFamily A τ d) := by
  obtain ⟨δ,hδ,H⟩ := fullSheet_graph_frontier (U := ZMod γ) (V := ZMod b)
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [P,matched_fullShellControl γ b one_pos,matched_fullShellDifference γ b,
    matched_rimIncidence γ b,matched_sheet_bands γ b,matched_horizontalFrontier γ b,
    matched_vertical_embedding γ b,waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) hδ,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d h s m r b' f e t hd hd1 F hF
  obtain ⟨z,hz,heq,_,_,hv,_⟩ := h F hF
  obtain ⟨z₁,h₁,_,hs⟩ := s F hF
  obtain ⟨z₂,h₂,_,hm⟩ := m F hF
  obtain ⟨z₃,h₃,_,hr⟩ := r F hF
  obtain ⟨z₄,h₄,_,hb⟩ := b' F hF
  obtain ⟨z₅,h₅,_,hf⟩ := f F hF
  obtain ⟨z₆,h₆,_,he,_⟩ := e F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  have e₅ : z₅ = z := Subtype.ext (h₅.trans hz.symm)
  have e₆ : z₆ = z := Subtype.ext (h₆.trans hz.symm)
  subst z₁ z₂ z₃ z₄ z₅ z₆
  refine ⟨z,hz,heq,hd,hd1,?_,hr.1,he⟩
  intro hc hc1 i j
  obtain ⟨h₀,hc',hflat,hsize,_⟩ := hs i j
  exact H hc hc1 (critical_neck_lower hd hd1) (finiteDoublingWaistScale_pos _ _) (t _ hv)
    _ hb hr.1 hf i j h₀ hc' hflat hsize (hm i j)

variable (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d)

def fullGraphs.graph (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1)
    (i : Fin 2) (j : U) := (h hc hc1 i j).choose_spec.choose

def fullGraphs.circle (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1)
    (i : Fin 2) (j : U) (φ : Real.Angle) :=
  fullPlace hc hc1 (A.fullPole j).val (articlePregluingVerticalGraphPoint (h.graph hc hc1 i j)
    (fullRay (4*Real.sqrt τ) φ))

theorem fullGraphs.circle_range (ht : 0 < τ) (i : Fin 2) (j : U) :
    range (h.circle hc hc1 i j) = outerSheet c (doublingSheets τ d A i) ''
      frontier (removedRegion A τ d i (.inl j)) := by
  obtain ⟨_,_,_,he,hr,_⟩ := (h hc hc1 i j).choose_spec.choose_spec
  rw [← hr,← image_comp,← range_comp]
  apply congrArg range
  funext φ
  exact he _ (fullCircle_subset (Real.sqrt_pos.mpr ht) (by
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _))

theorem fullGraphs.circle_source (ht : 0 < τ) (i : Fin 2) (j : U) (φ : Real.Angle) :
    ∃ q ∈ verticalSheets A τ d i,
      centreDistance (A.fullPole j).val q ≤ 15*Real.sqrt τ ∧
      outerSheet c (doublingSheets τ d A i) q = h.circle hc hc1 i j φ := by
  have hr := Real.sqrt_pos.mpr ht
  have hy : fullRay (4*Real.sqrt τ) φ ∈ fullCircle (Real.sqrt τ) := by
    rw [← fullCircle_range hr]
    exact mem_range_self _
  obtain ⟨_,_,hg,he,_,hm⟩ := (h hc hc1 i j).choose_spec.choose_spec
  have hx := fullCircle_subset hr hy
  exact ⟨_,hm hy,(hg hx).2,(he _ hx).symm⟩

theorem fullGraphs.circle_embedding (ht : 0 < τ) (i : Fin 2) (j : U) :
    IsClosedEmbedding (h.circle hc hc1 i j) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have hr := Real.sqrt_pos.mpr ht
  have hy (φ : Real.Angle) : fullRay (4*Real.sqrt τ) φ ∈ fullAnnulus (Real.sqrt τ) := by
    apply fullCircle_subset hr
    rw [← fullCircle_range hr]
    exact mem_range_self _
  have hR : Continuous (fullRay (4*Real.sqrt τ)) :=
    (continuous_const.mul Real.Angle.continuous_cos).prodMk
      (continuous_const.mul Real.Angle.continuous_sin)
  have hv : Continuous (h.graph hc hc1 i j ∘ fullRay (4*Real.sqrt τ)) :=
    (h hc hc1 i j).choose_spec.choose_spec.2.1.comp_continuous hR hy
  have H : Continuous (h.circle hc hc1 i j) := by
    apply (fullPlace hc hc1 (A.fullPole j).val).continuous.comp
      (f := articlePregluingVerticalGraphPoint (h.graph hc hc1 i j) ∘ fullRay (4*Real.sqrt τ))
    exact ((hR.fst.smul continuous_const).add (hR.snd.smul continuous_const)).add
      (hv.smul continuous_const)
  apply H.isClosedEmbedding
  intro φ ψ e
  have eq := congrArg articlePregluingVerticalGraphProjection
    ((fullPlace hc hc1 (A.fullPole j).val).injective e)
  simp only [articlePregluingVerticalGraphProjection_point] at eq
  simpa only [fullAngle_ray (show 0 < 4*Real.sqrt τ by positivity)] using congrArg fullAngle eq

theorem fullGraphs.circle_disjoint (ht : 0 < τ) (hs : separateShells A τ)
    (he : IsClosedEmbedding (verticalFamily A τ d)) (i i' : Fin 2) (j j' : U)
    (hne : (i,j) ≠ (i',j')) :
    Disjoint (range (h.circle hc hc1 i j)) (range (h.circle hc hc1 i' j')) := by
  apply disjoint_left.mpr
  rintro Z ⟨φ,rfl⟩ ⟨ψ,e⟩
  obtain ⟨q,hq,hu,h₁⟩ := h.circle_source hc hc1 ht i j φ
  obtain ⟨z,hz,hv,h₂⟩ := h.circle_source hc hc1 ht i' j' ψ
  have eq : (⟨i,⟨q,hq⟩⟩ : Σ k, ↥(verticalSheets A τ d k)) = ⟨i',⟨z,hz⟩⟩ :=
    he.injective (h₁.trans (h₂.trans e).symm)
  have hi : i = i' := congrArg Sigma.fst eq
  have hqz : q = z := congrArg (fun x : Σ k, ↥(verticalSheets A τ d k) => x.2.val) eq
  subst z
  have hne' : (Sum.inl j : U ⊕ V) ≠ .inl j' := by
    intro h'
    exact hne (Prod.ext hi (Sum.inl.inj h'))
  have hr := Real.sqrt_pos.mpr ht
  exact disjoint_left.mp (hs hne')
    (show centreDistance (A.fullPole j).val q ≤ 16*Real.sqrt τ by linarith)
    (show centreDistance (A.fullPole j').val q ≤ 16*Real.sqrt τ by linarith)

theorem fullGraphs.family_embedding [TopologicalSpace U] [DiscreteTopology U] (ht : 0 < τ) (hs : separateShells A τ)
    (he : IsClosedEmbedding (verticalFamily A τ d)) :
    IsClosedEmbedding (fun x : (Fin 2 × U) × Real.Angle =>
      h.circle hc hc1 x.1.1 x.1.2 x.2) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have H : Continuous (fun x : (Fin 2 × U) × Real.Angle =>
      h.circle hc hc1 x.1.1 x.1.2 x.2) := by
    rw [continuous_prod_of_discrete_left]
    intro ij
    exact (h.circle_embedding hc hc1 ht ij.1 ij.2).continuous
  apply H.isClosedEmbedding
  rintro ⟨⟨i,j⟩,φ⟩ ⟨⟨i',j'⟩,ψ⟩ e
  have eq : (i,j) = (i',j') := by
    by_contra hn
    exact disjoint_left.mp (h.circle_disjoint hc hc1 ht hs he i i' j j' hn)
      ⟨φ,e⟩ (mem_range_self ψ)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact Prod.ext rfl ((h.circle_embedding hc hc1 ht i j).injective e)

end SteklovLean.Realization.Finite.BridgeScale
