module

public import SteklovLean.Realization.Finite.DoublingEndScaled
public import SteklovLean.Realization.Finite.DoublingFinal
public import SteklovLean.Realization.Finite.DoublingFullScaled
public import SteklovLean.Realization.Finite.DoublingHalfScaled
public import SteklovLean.Realization.Finite.DoublingScaledCharts
public import SteklovLean.Realization.Finite.DoublingSheetScaled

@[expose] public section

/-!
# The constructed doublings have bounded geometry at the scale `R`

`matched_doubling_charts` for `γ ≥ 1`, uniformly on the force ball, and `genusZero_doubling_charts`: at every point `X` of the
doubling there is a chart with a constant `C` at the scale `R X`. The constant is chosen before `d`. Moreover `τ/4 ≤ R`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord ForceBallField FreeBoundary
variable {U V : Type} [Fintype U] [Fintype V]

/-- **Charts of bounded geometry at all points of a doubling**, in the window of the parameters. -/
theorem window_charts {G L δ C₀ S ε S' ε' : ℝ} (hg : 0 < G) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (hε' : 0 < ε') (hε1' : ε' ≤ 1/16) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R → doublingScaleEnds A τ δ C₀ R →
      ∀ {r α E α' E' : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V)
        (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d)
        (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfBridgeScale D a j (s (.inr j)) ∧
        halfRings (D.chartBridge a j) τ α S ε E) →
      (∀ k, P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
          (fullModel h hc hc1 k (B k) (gap k) χ).patch (Real.sqrt τ) ∧
        fullBridgeScale h hc hc1 k (B k) (gap k) χ (P (.inl k)) (s (.inl k)) ∧
        fullRings (fullModel h hc hc1 k (B k) (gap k) χ) τ α' S' ε' E') →
      bridgesCharted A P a D hc hc1 h B gap χ α' → (∀ k, 1/4 ≤ A.fullWeight k) → (∀ j, τ/4 ≤ D.a j) →
      scaledCharts (doublingSurface A τ d P) R C ∧ ∀ X ∈ doublingSurface A τ d P, τ/4 ≤ R X := by
  obtain ⟨C₁,hC₁,half⟩ := half_scaled_chart (U := U) (V := V)
  obtain ⟨C₂,hC₂,ends⟩ := doubling_end_scaled (U := U) (V := V)
  obtain ⟨ε₂,hε₂,ends⟩ := ends (δ₁ := δ) (C₀ := C₀) hL
  obtain ⟨C₃,ε₃,hC₃,hε₃,sheet⟩ := doubling_sheet_scaled (U := U) (V := V) hδ hδ1 hL.le
  refine ⟨C₁+C₂+C₃+64,by positivity,?_⟩
  filter_upwards [ends,sheet,waist_power hg (show 0 < ε₃/(C₃+1) by positivity) 1 10,waist_power hg hε₂ 0 1,
    waist_eventually_small hg hε₃,waist_eventually_small hg hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d ends sheet pw pw' sm smδ hd hd1 u hu τ A hm hp P s R set N hR hRe r α E α' E' a D hc hc1 h B gap χ hV hU br w₁ w₂
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hn : 1/4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd hd1
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have small := br.small
  have up {C : ℝ} (hC : 0 < C) (le : C ≤ C₁+C₂+C₃+64) {X : ExteriorAmbient} (hX : X ∈ doublingSurface A τ d P)
      (g : ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X ∧ chartScale Φ y (R X) C) :
      ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X ∧ chartScale Φ y (R X) (C₁+C₂+C₃+64) := by
    obtain ⟨Φ,D,y,ch,e,sc⟩ := g
    have R0 : 0 < R X := (hR.1 X hX).2
    have := mul_le_mul_of_nonneg_right le R0.le
    exact ⟨Φ,D,y,ch,e,sc.mono R0 hC R0 (by linarith) this this⟩
  have onSheet (i) (q) (hq : q ∈ verticalSheets A τ d i) :
      outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q ∈ doublingSurface A τ d P :=
    .inl (mem_iUnion.mpr ⟨i,q,hq,rfl⟩)
  have onBridge (e) (X) (hX : X ∈ P e) : X ∈ doublingSurface A τ d P := .inr (mem_iUnion.mpr ⟨e,hX⟩)
  have scaled (k : U) (X) (hX : X ∈ P (.inl k)) := full_scaled_chart set hc hc1 hρ hε' hε1' h k (B k) (gap k) χ (hU k).1
    (hU k).2.2 (br.full_heights k) (br.full_seam k) (hU k).2.1 hX
  have scaled' (j : V) (X) (hX : X ∈ P (.inr j)) := half set hρ (small.trans (by norm_num)) hS hε hε1 a D j (hV j).1
    (hV j).2.2 (br.half_heights j) (br.half_seam j) (hV j).2.1 hX
  refine ⟨?_,?_⟩
  swap
  · rintro X (hX | hX)
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
      have h₁ := (doublingScale_bounds hc hc1 (realizationCriticalParameter_ge_half hd1.le) hn hδ hδ1 ht
        (smδ u hu) N set.top hR i hq).1
      refine le_trans ?_ h₁
      change τ/4 ≤ Real.sqrt τ/16
      nlinarith [Real.sq_sqrt ht.le]
    · obtain ⟨e,he⟩ := mem_iUnion.mp hX
      rw [hR.2.1 _ X he]
      rcases e with k | j
      · refine le_trans ?_ (scaled k X he).1
        nlinarith [w₁ k]
      · exact (w₂ j).trans (scaled' j X he).1
  refine doubling_cases set hc hc1 hn hρ small
    (fun e => e.casesOn (fun k => (br.full_seam k).charted) fun j => (br.half_seam j).charted)
    (fun i q hq top => ?_) (fun i q hq top far => ?_) ?_
  · refine up hC₂ (by linarith) (onSheet i q hq) (ends A hm hp ht (small.trans (by norm_num)) ?_ set N hRe i q hq top)
    have h₁ : Real.sqrt τ*d⁻¹ ≤ ε₂ := by simpa using pw' u hu
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hd.le)) h₁
    nth_rewrite 1 [← Real.mul_self_sqrt ht.le]
    exact mul_le_of_le_one_left hρ.le (by linarith)
  · have l0 : 0 ≤ |Real.log τ| := abs_nonneg _
    have W : 0 ≤ C₃*(d⁻¹+|Real.log τ|) := by positivity
    refine up hC₃ (by linarith) (onSheet i q hq) (sheet A hp hm (M := C₃*(d⁻¹+|Real.log τ|)+1) ht (sm u hu)
      (by linarith) (by linarith) ?_ set N hR i q hq top far)
    have h₁ : Real.sqrt τ*((d⁻¹+|Real.log τ|)^1*d⁻¹^10) ≤ ε₃/(C₃+1) := pw u hu
    rw [pow_one,le_div_iff₀ (by positivity)] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ d^10)
    have h₃ : Real.sqrt τ*((d⁻¹+|Real.log τ|)*d⁻¹^10)*(C₃+1)*d^10 =
        Real.sqrt τ*((C₃+1)*(d⁻¹+|Real.log τ|)) := by field_simp
    rw [h₃] at h₂
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ.le) h₂
    linarith
  · rintro (k | j) X hX
    · refine up (C := 64) (by norm_num) (by linarith) (onBridge _ X hX) ?_
      rw [hR.2.1 _ X hX]
      exact (scaled k X hX).2
    · refine up hC₁ (by linarith) (onBridge _ X hX) ?_
      rw [hR.2.1 _ X hX]
      exact (scaled' j X hX).2

/-- **The doublings with `γ ≥ 1` have bounded geometry at the scale `R`**, uniformly on the force ball. -/
theorem matched_doubling_charts (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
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
              scaledCharts (doublingSurface A τ d Q) R C ∧ ∀ X ∈ doublingSurface A τ d Q, τ/4 ≤ R X := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,_,⟨hε',hε1'⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨C,hC,main⟩ := window_charts (U := ZMod γ) (V := ZMod b) (C₀ := C₀) (S' := S') gp hL₁ hδ hδ1 hS.le hε hε1
    hε' hε1'
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,full,main,win,reference_weights γ b,matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1]
    with d set half full main win wt cur F hF z hz A τ h a B gap P v ho hB hP hu hu1 G D Q hD hg hq hatt s R hs₁ hs₂ hR hRe
      apart
  obtain ⟨hv,_⟩ := win F hF z hz
  obtain ⟨hmass,hp,N,set⟩ := set F hF z hz
  have fl (i : ZMod γ) := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
  exact main _ hv A hmass hp (P := Q) (s := s) (R := R) (α := α)
    (E := C₁*(τ^2*|Real.log τ|^2)) (α' := α) (E' := C₂*(τ^2*|Real.log τ|^2)) (set h a hu hu1 hg hq hatt) N hR hRe a D hu hu1 h B gap χ
    (fun j => ⟨rfl,hs₂ j,half F hF z hz a P v hP hD j⟩) (fun i => ⟨(fl i).2,hs₁ i,(fl i).1⟩)
    (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1 (fun k => by linarith [((wt F hF z hz).1 k).1])
    (fun j => by
      have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
      change τ/4 ≤ τ*A.boundaryWeight j
      nlinarith [((wt F hF z hz).2 j).1])

/-- **The doublings of genus zero have bounded geometry at the scale `R`.** -/
theorem genusZero_doubling_charts (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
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
          scaledCharts (doublingSurface A τ d Q) R C ∧ ∀ X ∈ doublingSurface A τ d Q, τ/4 ≤ R X := by
  have gp := genusZeroGamma_pos b
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨C,hC,main⟩ := window_charts (U := Fin 0) (V := ZMod b) (C₀ := C₀) (S' := 1) gp hL₁ hδ hδ1 hS.le hε hε1
    hε hε1
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,main,genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half main cur hd hd1 A τ a B v hf hk D F Q hD emb hq hatt s R hs₂ hR hRe apart
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hmass,N,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  exact main _ le_rfl A hmass (fun k => Fin.elim0 k) (P := Q) (s := s) (R := R) (α := α)
    (E := C₁*(τ^2*|Real.log τ|^2)) (α' := α) (E' := 0) (set a emb hq hatt) N hR hRe a D
    hu.1 hu.2 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ (fun j => ⟨rfl,hs₂ j,half a B v hf hk hD j⟩)
    (fun k => Fin.elim0 k) ((cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h)
    (fun k => Fin.elim0 k) (fun j => by
      have t0 : 0 < τ := genusZeroWaist_pos b d
      change τ/4 ≤ τ
      linarith)

end SteklovLean.Realization.Finite.StackOuter
