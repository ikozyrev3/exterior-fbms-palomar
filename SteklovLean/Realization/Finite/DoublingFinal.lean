module

public import SteklovLean.Realization.Finite.DoublingCurvatureExists
public import SteklovLean.Realization.Finite.DoublingSheetExists

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The initial error of the exact doublings

The pregluing, the existence of the mean curvature and the estimate `‖Ω R² H‖ ≤ C τ² |log τ|²³` in one statement:
`doubling_initial_error` for `γ ≥ 1`, uniformly on the force ball, and `genusZero_initial_error` for the surfaces
without full bridges.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord ForceBallField

/-- The curvature exists on the surfaces with full and half bridges. -/
theorem matched_curvature_exists (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            let Q := fun e => range (mixedBridge G (D.patch a) e)
            D.valid a L → (∀ i, h.attached hu hu1 i (G i)) →
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) →
            mixedAttachment A τ d G (D.patch a) → centresApart A δ →
            bridgesCharted A Q a D hu hu1 h B gap χ α ∧ ∀ ν : ExteriorAmbient → ExteriorAmbient,
              ∃ H : ExteriorAmbient → ℝ,
                ∀ X ∈ doublingSurface A τ d Q, curvatureAt (doublingSurface A τ d Q) (ν X) X (H X) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨M,hM,bound⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_,_,set⟩ := matched_sheet_setting γ b
  obtain ⟨ε₁,_,_,seam⟩ := matched_seam_gap γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,_,⟨hε',hε1'⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨ε₀,κ,hε₀,hκ,cur⟩ := window_curvature (U := ZMod γ) (V := ZMod b) (S' := S') gp hL hM hδ hS.le hε hε1 hε' hε1'
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε₀ hκ
  filter_upwards [bound,set,seam,half,full,cur,win] with d bound set seam half full cur win F hF z hz A τ h a B gap
    P v ho hB hP hu hu1 G D Q hD hg hq hatt apart
  obtain ⟨_,hbg,hbw,hfw,_⟩ := bound F hF z hz
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,sm',cut,cb,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨_,_,N,set⟩ := set F hF z hz
  have fl (i : ZMod γ) := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
  exact cur _ hv A hbg hbw hfw hp hh hsq sm sm' cut cb hsep (seam F hF z hz).1 ctrl diff
    (P := Q) (set h a hu hu1 hg hq hatt) N apart (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a D hD (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.2)
    (fun j => ⟨rfl,half F hF z hz a P v hP hD j⟩) hu hu1 h B gap χ
    (α' := α) (E' := C₂*(τ^2*|Real.log τ|^2)) (fun i => ⟨hB i,(fl i).2,(fl i).1⟩)

/-- The curvature exists on the surfaces with half bridges only. -/
theorem genusZero_curvature_exists (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) → centresApart A δ →
        (∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d),
          bridgesCharted A Q a D hu hu1 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ α) ∧
        ∀ ν : ExteriorAmbient → ExteriorAmbient, ∃ H : ExteriorAmbient → ℝ,
          ∀ X ∈ doublingSurface A τ d Q, curvatureAt (doublingSurface A τ d Q) (ν X) X (H X) := by
  have gp := genusZeroGamma_pos b
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨_,_,set⟩ := genusZero_sheet_setting b
  obtain ⟨ε₁,_,_,seam⟩ := genusZero_seam_gap b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨ε₀,κ,hε₀,hκ,cur⟩ := window_curvature (U := Fin 0) (V := ZMod b) (S' := 1) gp hK hl hδ hS.le hε hε1 hε hε1
  filter_upwards [set,seam,half,cur,hlim,genusZero_window_height b hε₀ hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set seam half cur hbg w w1 p cb rim hd hd1 A τ a B v hf hk D F Q hD emb hq hatt apart
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨_,N,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have res (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
      (h : fullGraphs A τ d) := cur _ le_rfl A hbg.le
    (by
      simp [A,genusZeroNativeData,ZMod.card]
      unfold L
      linarith [abs_nonneg (-genusZeroGamma b)])
    (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    w.1 w.2.2 w1.2.2 p.2 cb rim.1 seam.1 (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)
    (P := Q) (set a emb hq hatt) N apart (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a D hD (fun j => hf.2 j) (fun j => ⟨rfl,half a B v hf hk hD j⟩)
    hu hu1 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ (α' := α) (K' := K) (E' := 0)
    (fun k => Fin.elim0 k)
  exact ⟨fun hu hu1 h => (res hu hu1 h).1,(res hu.1 hu.2 h).2⟩


end SteklovLean.Realization.Finite.StackOuter
