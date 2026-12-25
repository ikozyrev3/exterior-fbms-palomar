module

public import SteklovLean.Realization.Finite.ArticleMatchedOriented
public import SteklovLean.Realization.Finite.ArticleMeridianTraces
public import SteklovLean.Realization.Finite.ArticleMixedFaces

@[expose] public section

/-! Exact intrinsic capped Betti number of the matched doubling. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open ForceBallField

set_option maxHeartbeats 1800000
theorem mixedAttachment.exact_rank {U : Type} [Fintype U] {b : ℕ} [NeZero b]
    {c τ d r : ℝ} {A : FiniteDoublingData c U (ZMod b)}
    {G : U → fullCylinder → ExteriorAmbient} {F : ZMod b → RectMap}
    (hm : mixedAttachment A τ d G F)
    (hv : IsClosedEmbedding (verticalFamily A τ d))
    (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hr : ∀ i, shiftedRim a i) (hx : mixedExterior A τ d G F)
    (path : ∀ i, IsPathConnected (verticalSheets A τ d i))
    (periods : mixedSheetPeriods A τ d G F)
    (ctrl : fullShellControl A τ d 1) (hn : 1/4 ≤ neckScale c)
    (closed : ∀ i, IsClosed (verticalSheets A τ d i))
    (lifts : seamLifts A τ d) (small : smallRimPhase A τ)
    (caps : sheetCaps (mixedSurface A τ d G F) (Fin 2) b) :
    markedCapRank {x : ↥(mixedSurface A τ d G F) | ‖x.val‖ = 1} (2 * Nat.card U) := by
  let M := mixedSurface A τ d G F
  obtain ⟨p,r',hr',ht',dis,co,t,cn,o,dense,atlas,_⟩ := caps
  let _ := fillingTopology p (fun _ => r')
  let Y := Filling (M := ↥M) (J := Fin 2)
  let f : ↥M → Y := ofOriginal
  have hp : punctureCharts f := filling_punctureCharts p _ (fun _ => hr') ht' dis
  obtain ⟨Q,σ,faces,cp⟩ := hm.face_parametrization hf hv hr hx o.isEmbedding
  have pieces := hm.pieces o.isEmbedding hp dense hv h a hc hc1 ht hs hg hf
  obtain ⟨charts⟩ := finiteCap_plane_atlas Q atlas
  let u := finiteCapOriginal Q
  have hu := (finiteCapOriginal_isClosedEmbedding Q).isEmbedding
  have x : Nonempty (FiniteBoundaryCap Q) := Nonempty.map u (inferInstance : Nonempty Y)
  have per := periods Y (FiniteBoundaryCap Q) f u o.isEmbedding hp.1 hu
  let P := ⋃ l, range (mixedBridge G F l)
  let L := fun i => closure (range (f ∘ sheetInUnion A τ d P i))
  have lp (i) : IsPathConnected (L i) := by
    have pc := isPathConnected_iff_pathConnectedSpace.mp (path i)
    have hj : IsClosedEmbedding (sheetInUnion A τ d P i) :=
      IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
        (hv.comp (IsClosedEmbedding.sigmaMk (σ := fun l => ↥(verticalSheets A τ d l)) (i := i)))
    have con : IsConnected (L i) := (isConnected_range (o.continuous.comp hj.continuous)).closure
    have cs := isConnected_iff_connectedSpace.mp con
    have loc : LocallyPathConnectedSpace ↥(u '' L i) := (per i).1
    have ll := (hu.homeomorphImage (L i)).symm.locallyPathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedSpace_iff_connectedSpace.mpr cs)
  let C := fun i => f ∘ cylinderInMixed A τ d G F i
  have edge (i p) : (C i p ∈ L 0 ↔ p.1 = 0) ∧ (C i p ∈ L 1 ↔ p.1 = 1) := by
    have e := hm.patch_contact o.isEmbedding hv h a hc hc1 ht hs hg hf (.inl i) p
    exact ⟨e 0,e 1⟩
  have miss (i p) : C i p ∉ f '' {x | ‖x.val‖ = 1} := by
    rintro ⟨y,hy,ey⟩
    have eq : y = cylinderInMixed A τ d G F i p := o.injective ey
    subst y
    exact (hx.1 i p).ne' hy
  have traces := hm.meridian_traces lifts h a hc hc1 ht hs hv o.isEmbedding hp dense hg hf hn
    ctrl closed small hr hx Q
  have lower := pieces.rank_of_lifts Q miss edge (fun i =>
    pieces.return_path (lp 0) (lp 1) _ ((edge i _).1.mpr rfl) _ ((edge i _).2.mpr rfl)) traces
  have upper := pieces.rank_le Q atlas faces cp σ (fun _ => rfl) ⟨per 0,per 1⟩
  apply (markedCapRank_iff _ o.isEmbedding dense hp Q _).mpr
  exact le_antisymm upper (by rw [Nat.card_eq_fintype_card]; exact lower)

open scoped ContDiff
open CompactComplementEnds
set_option maxHeartbeats 1800000
theorem matched_doubling_exact_rank (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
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
              surfaceWithRim M b ∧ sheetCaps M (Fin 2) b ∧ mixedSheetPeriods A τ d G (D.patch a) ∧
              markedCapRank {x : ↥M | ‖x.val‖ = 1} (2 * γ) ∧ sheetOriented A τ d M := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_periods γ b hα hα1
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,matched_shiftedRim γ b hr,matched_rimIncidence γ b,
    matched_vertical_connected γ b,matched_fullShellControl γ b one_pos,
    matched_seamLifts γ b,matched_smallRimPhase γ b,P,matched_oriented γ b (α := α) hK hL,baseAway_separated (U := ZMod γ)
    (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b))]
    with d E R J Z ctrl lifts small P' ori sep F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,hglue⟩ := E F hF
  obtain ⟨y,hy,_,hrim⟩ := R F hF
  obtain ⟨w,hw,_,hsep,_⟩ := J F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  obtain ⟨z₁,h₁,_,_,path⟩ := Z F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  obtain ⟨z₂,h₂,_,hshell⟩ := ctrl F hF
  obtain ⟨z₃,h₃,_,_,hproper,hvar,_,_,_,hpoles⟩ := P' F hF
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  subst y w z₁ z₂ z₃
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G D
  obtain ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc,ha,caps,per⟩ :=
    hglue hu hu1 χ hc he' ht hn hm
  refine ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc,ha,caps,per,?_,
    ori F hF z hz hemb h a B gap Q v ho hdata hfields hu hu1 χ hc he' ht hn hm hv hg hf hatt⟩
  let A := ForceBallField.referenceData γ b d z
  let τ := ForceBallField.referenceWaist γ b d
  have hD (i) : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hu hu1 A _ _ (hproper i _ (baseAway_closed hu hu1 A _)
      (sep _ hvar A hpoles)).1
  have bound := hatt.exact_rank hemb h a hu hu1 (finiteDoublingWaistScale_pos _ _)
    hsep hg hf (hrim a) hx (fun i => (path i).1) per hshell (critical_neck_lower hd hd1)
    hD (lifts F hF z hz) (small F hF z hz) caps
  rw [Nat.card_eq_fintype_card,ZMod.card] at bound
  exact bound

end SteklovLean.Realization.Finite.BridgeScale
