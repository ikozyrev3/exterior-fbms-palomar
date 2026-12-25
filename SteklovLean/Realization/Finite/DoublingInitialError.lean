module

public import SteklovLean.Realization.Finite.DoublingNorm
public import SteklovLean.Realization.Finite.DoublingSheetExists

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The initial error of the constructed doublings

The surfaces of `matched_doubling_pregluing` and `genusZero_pregluing` satisfy the bound of the initial error in the norm
of the source space, the first one uniformly on the force ball.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The estimate for the surfaces with full and half bridges**, uniformly on the force ball. -/
theorem matched_doubling_error (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α δ' r K L δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) (hδ' : δ' < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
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
            mixedAttachment A τ d G (D.patch a) →
            ∀ (s : ZMod γ ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
              (∀ i, fullBridgeScale h hu hu1 i (B i) (gap i) χ (range (G i)) (s (.inl i))) →
              (∀ j, halfBridgeScale D a j (s (.inr j))) → doublingScale A τ d δ Q s R →
              doublingScaleEnds A τ δ C₀ R → centresApart A δ →
            ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ),
              unitNormalOn (doublingSurface A τ d Q) ν →
              (∀ X ∈ doublingSurface A τ d Q, curvatureAt (doublingSurface A τ d Q) (ν X) X (H X)) →
              doublingNormLE A τ d Q R α κ δ' (C*(τ^2*|Real.log τ|^23)) (fun X => Ω X*R X^2*H X) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨r',_,loc⟩ := window_half_local (U := ZMod γ) (V := ZMod b) gp
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,hC₁,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,_,⟨hε',hε1'⟩,hC₂,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨κ,C,hκ,hC,norm⟩ := doubling_norm (U := ZMod γ) (V := ZMod b) (C₀ := C₀) (S' := S') (r := r) (r' := r')
    gp hL₁ hδ hδ1 ha ha1 hδ' hS hε hε1 hε' hε1'
  obtain ⟨_,_,win⟩ := matched_normal_window γ b (show (0:ℝ) < 1/10 by norm_num) one_pos
  refine ⟨κ,C*(C₁+C₂+1),hκ,by positivity,?_⟩
  filter_upwards [set,loc,half,full,norm,win] with d set loc half full norm win F hF z hz A τ h a B gap P v ho hB hP
    hu hu1 G D Q hD hg hq hatt s R hs₁ hs₂ hR hRe apart ν H hν hH
  have ht : 0 < τ := referenceWaist_pos γ b d
  obtain ⟨hv,_,_,_,_,hh,hsq,sm,_,_,cb,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨hmass,hp,N,set⟩ := set F hF z hz
  have st : doublingSetting A τ d Q := set h a hu hu1 hg hq hatt
  obtain ⟨w,loc⟩ := loc _ hv A hh sm cb hsep
  have l1 : 1 ≤ |Real.log τ| := one_le_abs_log ht hsq
  have fl (i : ZMod γ) := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
  have res := norm _ hv A hmass hp hsep apart (P := Q) (s := s) (R := R) (E₁ := C₁*(τ^2*|Real.log τ|^2))
    (E₂ := C₂*(τ^2*|Real.log τ|^2)) (by positivity) (by positivity) st N hR hRe w a D (fun j i => loc i j)
    (fun j => ⟨rfl,hs₂ j,half F hF z hz a P v hP hD j⟩) hu hu1 h B gap χ
    (fun i => ⟨fun k => fullSheetBounds_of ctrl diff k i,(fl i).2,hs₁ i,(fl i).1⟩) hν hH
  refine res.mono (fun X hX => (hR.1 X hX).2) ?_
  change C*(C₁*(τ^2*|Real.log τ|^2)+C₂*(τ^2*|Real.log τ|^2)+|Real.log τ|^23*τ^2) ≤ _
  have le : τ^2*|Real.log τ|^2 ≤ τ^2*|Real.log τ|^23 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left le (show 0 ≤ C₁+C₂ by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-- **The estimate for the surfaces with half bridges only.** -/
theorem genusZero_doubling_error (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α δ' r K δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) (hδ' : δ' < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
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
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        ∀ (s : Fin 0 ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
          (∀ j, halfBridgeScale D a j (s (.inr j))) → doublingScale A τ d δ Q s R →
          doublingScaleEnds A τ δ C₀ R → centresApart A δ →
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ),
          unitNormalOn (doublingSurface A τ d Q) ν →
          (∀ X ∈ doublingSurface A τ d Q, curvatureAt (doublingSurface A τ d Q) (ν X) X (H X)) →
          doublingNormLE A τ d Q R α κ δ' (C*(τ^2*|Real.log τ|^23)) (fun X => Ω X*R X^2*H X) := by
  have gp := genusZeroGamma_pos b
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  obtain ⟨r',_,loc⟩ := window_half_local (U := Fin 0) (V := ZMod b) gp
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,hC₁,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨κ,C,hκ,hC,norm⟩ := doubling_norm (U := Fin 0) (V := ZMod b) (C₀ := C₀) (S' := 1) (r := r) (r' := r')
    gp hL₁ hδ hδ1 ha ha1 hδ' hS hε hε1 hε hε1
  refine ⟨κ,C*(C₁+1),hκ,by positivity,?_⟩
  filter_upwards [set,loc,half,norm,genusZero_window_height b (show (0:ℝ) < 1/10 by norm_num) one_pos,
    genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set loc half norm win cb rim hd hd1 A τ a B v hf hk D F Q hD emb hq hatt s R hs₂ hR hRe apart ν H hν hH
  change 0 < d at hd
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hmass,N,set⟩ := set
  have st : doublingSetting A τ d Q := set a emb hq hatt
  obtain ⟨w,loc⟩ := loc _ le_rfl A (fun k => Fin.elim0 k) win.2.2 cb rim.1
  have l1 : 1 ≤ |Real.log τ| := one_le_abs_log ht win.1
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have res := norm _ le_rfl A hmass (fun k => Fin.elim0 k) rim.1 apart (P := Q) (s := s) (R := R)
    (E₁ := C₁*(τ^2*|Real.log τ|^2)) (E₂ := 0) (by positivity) le_rfl st N hR hRe w a D (fun j i => loc i j)
    (fun j => ⟨rfl,hs₂ j,half a B v hf hk hD j⟩) hu.1 hu.2 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ
    (fun k => Fin.elim0 k) hν hH
  refine res.mono (fun X hX => (hR.1 X hX).2) ?_
  change C*(C₁*(τ^2*|Real.log τ|^2)+0+|Real.log τ|^23*τ^2) ≤ _
  have le : τ^2*|Real.log τ|^2 ≤ τ^2*|Real.log τ|^23 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left le hC₁.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

end SteklovLean.Realization.Finite.StackOuter
