module

public import SteklovLean.Realization.Finite.ArticleDoublingCaps
public import SteklovLean.Realization.Finite.ArticleSeparateClosures
public import SteklovLean.Realization.Finite.ArticleVerticalPeriods

@[expose] public section

/-! Period detection on the sheet closures inside the capped surface. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

variable {N X : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X] [Nonempty X]
    {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ} {A : FiniteDoublingData c U V}
    {P : Set ExteriorAmbient} {k : ↥(retainedSheets A τ d ∪ P) → N} {l : N → X}

theorem closure_periods (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hk : IsEmbedding k) (hf : (range k)ᶜ.Finite) (hl : IsEmbedding l)
    (i : Fin 2) (hS : IsClosed (verticalSheets A τ d i))
    (hp : letI := cylinderFilledTopology (Real.artanh c)
          cutSheet (filledCut (verticalSheets A τ d i))
            (fun j : U => ofOriginal '' frontier (removedRegion A τ d i (.inl j))))
    (W : U → Set X) (hw : ∀ j, ∀ x : verticalSheets A τ d i,
      x.val ∈ frontier (removedRegion A τ d i (.inl j)) →
      l (k (sheetInUnion A τ d P i x)) ∈ W j) :
    let L := l '' closure (range (k ∘ sheetInUnion A τ d P i))
    LocallyPathConnectedSpace ↥L ∧ detectedByRims L W := by
  intro L
  let j := sheetInUnion A τ d P i
  have hj : IsClosedEmbedding j := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun a => ↥(verticalSheets A τ d a)) (i := i)))
  let := cylinderFilledTopology (Real.artanh c)
  obtain ⟨e,he⟩ := filledCut_closure hS (verticalDomain_cocompact hc hc1 A
    (Real.sqrt_pos.mpr ht) _) hj hk hf
  let v := l ∘ Subtype.val ∘ e
  have ev : IsEmbedding v := hl.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have eq : range v = L := by
    unfold v L j
    rw [range_comp,e.surjective.range_comp,Subtype.range_val]
  rw [← eq]
  have hp' := hp.1
  refine ⟨ev.toHomeomorph.locallyPathConnectedSpace,?_⟩
  have h (a) (x : filledCut (verticalSheets A τ d i))
      (hx : x.val ∈ ofOriginal '' frontier (removedRegion A τ d i (.inl a))) : v x ∈ W a := by
    obtain ⟨y,hy,ey⟩ := hx
    have ys : y ∈ verticalSheets A τ d i := by
      by_contra hn
      exact x.property ⟨y,hn,ey⟩
    let z : verticalSheets A τ d i := ⟨y,ys⟩
    have ex : x = filledCutInclusion _ z := Subtype.ext ey.symm
    rw [ex]
    change l (e (filledCutInclusion _ z)).val ∈ W a
    rw [he]
    exact hw a z hy
  intro G _ B add hom rim
  exact hp.2 v ev W h B add hom rim

def cylinderInMixed (A : FiniteDoublingData c U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) (j : U) (p : fullCylinder) :
    ↥(mixedSurface A τ d G F) :=
  ⟨G j p,.inr (mem_iUnion.mpr ⟨.inl j,p,rfl⟩)⟩

open ForceBallField
def mixedSheetPeriods (A : FiniteDoublingData c U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) :=
  ∀ (Y Z : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [ChartedSpace (ℝ × ℝ) Z] [Nonempty Z]
    (u : ↥(mixedSurface A τ d G F) → Y) (w : Y → Z),
    IsEmbedding u → (range u)ᶜ.Finite → IsEmbedding w →
    let P := ⋃ j, range (mixedBridge G F j)
    ∀ i : Fin 2, let L := w '' closure (range (u ∘ sheetInUnion A τ d P i))
                 LocallyPathConnectedSpace ↥L ∧ detectedByRims L (fun j =>
                   range fun z => w (u (cylinderInMixed A τ d G F j (if i = 0 then 0 else 1,z))))

theorem mixedSheetPeriods.of_attached (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (hS : ∀ i, IsClosed (verticalSheets A τ d i))
    (hp : letI := cylinderFilledTopology (Real.artanh c)
          ∀ i, cutSheet (filledCut (verticalSheets A τ d i))
            (fun j : U => ofOriginal '' frontier (removedRegion A τ d i (.inl j))))
    {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
    {h : fullGraphs A τ d} (hg : ∀ j, h.attached hc hc1 j (G j)) :
    mixedSheetPeriods A τ d G F := by
  intro Y Z _ _ _ _ _ _ u w hu hf hw P i
  refine closure_periods (P := P) hc hc1 ht hv hu hf hw i (hS i) (hp i) _ ?_
  intro j x hx
  have m : verticalFamily A τ d ⟨i,x⟩ ∈
      range (fun z => G j (if i = 0 then 0 else 1,z)) := by
    fin_cases i
    · change _ ∈ range (startEdge (G j))
      rw [(hg j).2.2.2.1]
      exact ⟨_,hx,rfl⟩
    change _ ∈ range (endEdge (G j))
    rw [(hg j).2.2.2.2.1]
    exact ⟨_,hx,rfl⟩
  obtain ⟨z,hz⟩ := m
  exact ⟨z,congrArg w (congrArg u (Subtype.ext hz))⟩

open scoped ContDiff
open CompactComplementEnds
set_option maxHeartbeats 1800000
theorem matched_doubling_periods (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K L : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ ambientSeparation A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) ∧
            let M := mixedSurface A τ d G (D.patch a)
            IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
              mixedExterior A τ d G (D.patch a) ∧
              let T := M ∩ {X | ‖X‖ = 1}
              Nat.card (ConnectedComponents ↥T) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥T) ∧
              surfaceWithRim M b ∧ sheetCaps M (Fin 2) b ∧ mixedSheetPeriods A τ d G (D.patch a) := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_caps γ b hα hα1
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,matched_vertical_periods γ b,P,baseAway_separated (U := ZMod γ)
    (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b))] with d H' W P' sep F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,hglue⟩ := H' F hF
  obtain ⟨z₁,h₁,_,hw⟩ := W F hF
  obtain ⟨z₂,h₂,_,_,hproper,hvar,_,_,_,hpoles⟩ := P' F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  subst z₁ z₂
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G I
  obtain ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc,ha,hcap⟩ :=
    hglue hu hu1 χ hc he' ht hn hm
  let A := ForceBallField.referenceData γ b d z
  let τ := ForceBallField.referenceWaist γ b d
  have hD (i) : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hu hu1 A _ _ (hproper i _ (baseAway_closed hu hu1 A _)
      (sep _ hvar A hpoles)).1
  exact ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc,ha,hcap,
    mixedSheetPeriods.of_attached hu hu1 (finiteDoublingWaistScale_pos _ _) hemb hD hw hg⟩

end SteklovLean.Realization.Finite.BridgeScale
