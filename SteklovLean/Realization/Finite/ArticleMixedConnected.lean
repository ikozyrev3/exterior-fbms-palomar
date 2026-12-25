module

public import SteklovLean.Realization.Finite.ArticleMatchedHalfInputs
public import SteklovLean.Realization.Finite.ArticleVerticalConnected

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}

theorem fullGraphs.frontier_connected (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < τ) (i : Fin 2) (j : U) :
    IsPathConnected (frontier (removedRegion A τ d i (.inl j))) := by
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  obtain ⟨hg,_,_,_,he,_⟩ := (h hc hc1 i j).choose_spec.choose_spec
  rw [← he,← range_comp]
  have hR : Continuous (fullRay (4*Real.sqrt τ)) :=
    (continuous_const.mul Real.Angle.continuous_cos).prodMk
      (continuous_const.mul Real.Angle.continuous_sin)
  apply isPathConnected_range (hg.comp_continuous hR ?_)
  intro φ
  apply fullCircle_subset (Real.sqrt_pos.mpr ht)
  rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
  exact mem_range_self _

theorem matched_vertical_connected (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        separateShells A τ ∧ ∀ i, IsPathConnected (verticalSheets A τ d i) ∧
        IsPathConnected (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) ''
          verticalSheets A τ d i) := by
  obtain ⟨_,_,H⟩ := matched_exactHalfFrontier γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,P,matched_sheet_bands γ b,matched_fullGraphs γ b,
    baseAway_separated (U := ZMod γ) (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b))]
    with d h p bands graphs sep F hF
  obtain ⟨z,hz,he,hd,hd1,g,hs,_⟩ := graphs F hF
  obtain ⟨w,hw,_,_,hp,hv,_,_,_,hpol⟩ := p F hF
  obtain ⟨y,hy,_,hb⟩ := bands F hF
  obtain ⟨v,hv',_,hh⟩ := h F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w y v
  refine ⟨z,hz,he,hs,?_⟩
  intro i
  let A := ForceBallField.referenceData γ b d z
  let τ := ForceBallField.referenceWaist γ b d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hsep := sep _ hv A hpol
  have hS : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc.1 hc.2 A _ _
      (hp i _ (baseAway_closed hc.1 hc.2 A _) hsep).1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hc' := verticalSheets_connected hc.1 hc.2 ht hb hs i hS
    (Sum.rec (g.frontier_connected hc.1 hc.2 ht i) (halfFrontier_connected ht hh i))
  exact ⟨hc',hc'.image' (hp i _ hS (fun q hq => hsep q hq.1)).1⟩

def mixedSurface (A : FiniteDoublingData c U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) :=
  retainedSheets A τ d ∪ ⋃ j, range (mixedBridge G F j)

theorem mixedAttachment.connected [Nonempty U] (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < τ) (hs : separateShells A τ)
    (hcS : ∀ i, IsPathConnected (outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i))
    (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
    {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
    (hg : ∀ i, h.attached hc hc1 i (G i))
    (hf : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hm : mixedAttachment A τ d G F) : IsPathConnected (mixedSurface A τ d G F) := by
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  let _ : PathConnectedSpace coreAngles := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by constructor <;> linarith [Real.pi_pos]⟩)
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  let S (i : Fin 2) := outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i
  let M := mixedBridge G F
  have pc (j : U ⊕ V) : IsPathConnected (range (M j)) := by
    let _ : PathConnectedSpace (bridgeAngles j) := by
      cases j with
      | inl _ => exact inferInstanceAs (PathConnectedSpace Real.Angle)
      | inr _ => exact inferInstanceAs (PathConnectedSpace ↥coreAngles)
    let g : Icc (0:ℝ) 1 × bridgeAngles j → Icc (0:ℝ) 1 × (Σ i : U ⊕ V, bridgeAngles i) :=
      fun p => (p.1,⟨j,p.2⟩)
    have hg' : Continuous g := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    exact isPathConnected_range (hm.1.continuous.comp hg')
  have circle (i : Fin 2) (j : U) : h.circle hc hc1 i j 0 ∈ S i := by
    obtain ⟨q,hq,_,e⟩ := h.circle_source hc hc1 ht i j 0
    exact ⟨q,hq,e⟩
  have left (j : U) : (S 0 ∩ range (G j)).Nonempty :=
    ⟨_,circle 0 j,_,congrFun (hg j).2.1 0⟩
  have right (j : U) : (S 1 ∩ range (G j)).Nonempty :=
    ⟨_,circle 1 j,_,congrFun (hg j).2.2.1 0⟩
  refine assembly_pathConnected M (n := 1) S hcS pc ?_ ?_
  · rintro (j|j)
    · exact ⟨0,left j⟩
    let φ : coreAngles := ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
    have hr := Real.sqrt_pos.mpr ht
    have hy : collarRay (Real.sqrt τ) φ ∈ collarArc (Real.sqrt τ) := by
      rw [← collarRay_range hr]
      exact mem_range_self _
    have mem : a.arc 0 j φ ∈ S 0 :=
      ⟨_,(a.source_retained ht hs 0 j (collarRay_mem hr φ)).mpr hy.2,rfl⟩
    exact ⟨0,_,mem,_,congrFun (hf j).1 φ⟩
  · intro i
    fin_cases i
    let j := Classical.arbitrary U
    exact ⟨.inl j,left j,right j⟩

theorem mixedAttachment.compact_patches
    {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
    (hm : mixedAttachment A τ d G F) (j : U ⊕ V) : IsCompact (range (mixedBridge G F j)) := by
  let g : Icc (0:ℝ) 1 × bridgeAngles j → Icc (0:ℝ) 1 × (Σ i : U ⊕ V, bridgeAngles i) :=
    fun p => (p.1,⟨j,p.2⟩)
  have hg : Continuous g := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
  exact isCompact_range (hm.1.continuous.comp hg)

theorem matched_doubling_surface (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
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
            IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_attachment γ b hα hα1
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,matched_vertical_connected γ b,matched_vertical_union γ b]
    with d H' C E F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,P,v,ho,hdata,hfields,hglue⟩ := H' F hF
  obtain ⟨y,hy,_,hsep,hconn⟩ := C F hF
  obtain ⟨w,hw,_,hends⟩ := E F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  subst y w
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,P,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G D
  obtain ⟨hv,hg,hf,hatt⟩ := hglue hu hu1 χ hc he' ht hn hm
  have top := hends _ (mixedAttachment.compact_patches hatt)
  exact ⟨hv,hg,hf,hatt,top.1,hatt.connected hu hu1 (finiteDoublingWaistScale_pos _ _)
    hsep (fun i => (hconn i).2) h a hg hf,top.2⟩

end SteklovLean.Realization.Finite.BridgeScale
