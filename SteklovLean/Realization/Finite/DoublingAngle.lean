module

public import SteklovLean.Realization.Finite.DoublingCharts
public import SteklovLean.Realization.Finite.DoublingSlopeFamilies
public import SteklovLean.Realization.Finite.SphereCurves

@[expose] public section

/-!
# Auxiliary normal graphs over the doublings

`auxiliaryGraphs M τ c`: the auxiliary normal graph over `M` of a function `u` with `|u| ≤ cτ`, `|du| ≤ c` is immersed, lies
on the correct side of the unit sphere and, if `du(ν) = 0` for the conormal `ν`, meets the sphere orthogonally. This holds for
the doublings with `γ ≥ 1`, uniformly on the force ball (`matched_auxiliary`), and for the doublings of genus zero
(`genusZero_auxiliary`), with `c` chosen before `d`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder FreeBoundary StackHalfBridge FieldChord ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- **The auxiliary normal graphs of height at most `cτ` and slope at most `c` over `M`** are immersed, are strictly outside
the ball over the points outside the sphere, and stay on the sphere over the points of the sphere. There, for the tangent vector
`ν` with `dΦ(ν) = -X`, the condition `du(ν) = 0` gives `dΓ(ν) = -(1-l)Γ` with `|l| ≤ 1/2`. -/
def auxiliaryGraphs (M : Set ExteriorAmbient) (τ c : ℝ) : Prop :=
  ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧
      ∀ {s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, |s| = 1 → HasFDerivWithinAt u u' D y →
        (X,(Ω X)⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η →
        |u y| ≤ c*τ →
        let Γ := auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u
        ∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D y ∧ Injective G' ∧
          (∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖) ∧
          (1 < ‖X‖ → 1 < ‖Γ y‖) ∧
          (‖X‖ = 1 → ‖Γ y‖ = 1 ∧ ∃ ν : Plane, fderiv ℝ Φ y ν = -X ∧
            (u' ν = 0 → ∃ l : ℝ, |l| ≤ 1/2 ∧ G' ν = (1-l) • -Γ y))

/-- **The edge of a doubling**, in the window of the doubling parameters. -/
theorem window_curve {G L S ε : ℝ} (hg : 0 < G) (hL : 0 < L) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) → sheetExterior A τ d →
      ∀ {P : U ⊕ V → Set ExteriorAmbient}, doublingSetting A τ d P → nearCentres A τ d →
      ∀ {r α E α' : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V)
        (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d)
        (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfRings (D.chartBridge a j) τ α S ε E) →
      bridgesCharted A P a D hc hc1 h B gap χ α' → (∀ k, ∀ X ∈ P (.inl k), 2 ≤ ‖X‖) →
      ∀ X ∈ doublingSurface A τ d P, ‖X‖ = 1 → sphereCurve (doublingSurface A τ d P) X := by
  filter_upwards [doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d imm away hd hd1 u hu τ A hm hp hh ext P set N r α E α' a D hc hc1 h B gap χ hV br full
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have small := br.small
  obtain ⟨hbg,hbw,hfw⟩ : |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
    have m₁ := abs_nonneg A.background
    have m₂ : 0 ≤ ∑ j, |A.boundaryWeight j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have m₃ : 0 ≤ ∑ i, |A.fullWeight i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold mass at hm
    exact ⟨by linarith,by linarith,by linarith⟩
  have im := imm u hu A hbg hbw hfw hp
  have sheet (i) (q) (hq : q ∈ verticalSheets A τ d i)
      (nb : verticalSheets A τ d i ∈ 𝓝 q ∧ outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
        𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q))
      (n : ‖outerSheet c (doublingSheets τ d A i) q‖ = 1) :
      sphereCurve (doublingSurface A τ d P) (outerSheet c (doublingSheets τ d A i) q) := by
    obtain ⟨Φ,hΦ,inj⟩ := im q (away u hu A hh q hq.1) i
    obtain ⟨ch,eΦ⟩ := set.sheet_chart hΦ inj nb
    rw [← eΦ]
    exact sheet_sphere_curve ch hΦ nb.1 (fun q hq r => (ext i q hq).2.mpr r) ((ext i q hq).2.mp n)
  refine doubling_cases set hc hc1 hn hρ small
    (fun e => e.casesOn (fun k => (br.full_seam k).charted) fun j => (br.half_seam j).charted)
    (p := fun X => ‖X‖ = 1 → sphereCurve (doublingSurface A τ d P) X)
    (fun i q hq top => ?_) (fun i q hq top far => ?_) ?_
  · exact sheet i q hq (set.end_nhds N hc hc1 hn (by linarith) i top)
  · refine sheet i q hq (set.nhds_of_gt hc hc1 hρ (by linarith) (fun e => ⟨?_,far e⟩) (by linarith))
    by_contra! h
    have h₁ := far e (by linarith)
    have h₂ := (abs_le.mp (set.distance i hq.1 (by linarith) e)).2
    have h₃ := centreRadius_upper hc hc1 A e (X := outerSheet c (doublingSheets τ d A i) q) (by linarith)
    linarith
  · rintro (k | j) X hX n
    · linarith [full k X hX]
    · obtain ⟨eP,rings⟩ := hV j
      have eP' := eP.trans (D.patch_range a j)
      have hX' := hX
      rw [eP'] at hX'
      obtain ⟨Y,hY,rfl⟩ := hX'
      refine bridge_sphere_curve rings hρ (by linarith) hS hε hε1 (br.half_heights j) (halfFrame c (A.boundaryAngle j))
        (by rw [← eP']; exact fun Z hZ => .inr (mem_iUnion.mpr ⟨.inr j,hZ⟩)) (fun i y hy h => ?_) hY
        (((halfFrame c (A.boundaryAngle j)).norm_map Y).symm.trans n)
      obtain ⟨_,_,_,seam⟩ := br.half_seam j i
      exact seam y hy h

/-- **Auxiliary normal graphs over the doublings with `γ ≥ 1`**, uniformly on the force ball. -/
theorem matched_auxiliary (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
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
              auxiliaryGraphs (doublingSurface A τ d Q) τ c := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
  obtain ⟨C,hC,charts⟩ := matched_doubling_charts γ b (C₀ := C₀) hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨C',hC',slope⟩ := matched_slope γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨c,hc',main⟩ := scaled_auxiliary_angle hC hC'
  refine ⟨c,hc',?_⟩
  filter_upwards [set,half,win,charts,slope,matched_free_boundary γ b hc he hs hn hm hr hK hL hδ ha ha1,
    matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    window_curve (U := ZMod γ) (V := ZMod b) (S := S) gp hL₁ hS.le hε hε1,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),pole,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (full_cylinders_far (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half win charts slope free cur curve ext ctl pole hhi cyl hd hd1 F hF z hz A τ h a B gap P v ho hB hP
      hu hu1 G D Q hD hg hq hatt s R hs₁ hs₂ hR hRe apart
  obtain ⟨hv,_,_,_,hp,hh,_⟩ := win F hF z hz
  obtain ⟨hmass,_,N,set⟩ := set F hF z hz
  obtain ⟨z₂,h₂,_,ext⟩ := ext F hF
  obtain ⟨z₃,h₃,_,ctl⟩ := ctl F hF
  obtain ⟨z₄,h₄,_,_,_,hhigh,_⟩ := pole F hF
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  subst z₂ z₃ z₄
  obtain ⟨ch,low⟩ := charts F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt s R hs₁ hs₂ hR hRe apart
  obtain ⟨out,sl⟩ := slope F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart s R hR
  have fr := free F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have t1 : τ ≤ 1 := by
    have h₁ := br.small
    have h₂ := Real.mul_self_sqrt t0.le
    nlinarith [Real.sqrt_nonneg τ]
  intro η V' β fl smooth
  refine main fl smooth t0 t1 out ch low sl fr ?_
  refine curve _ hv A hmass hp hh ext (P := Q) (set h a hu hu1 hg hq hatt) N (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a D
    hu hu1 h B gap χ (fun j => ⟨rfl,half F hF z hz a P v hP hD j⟩) br ?_
  rintro k _ ⟨q,rfl⟩
  exact cyl _ hv hd hd1 hhi ctl hu hu1 h ho k α (B k) (gap k) (hB k) (hhigh k) χ hc he hs hn hm q

/-- **Auxiliary normal graphs over the doublings of genus zero.** -/
theorem genusZero_auxiliary (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ C₀ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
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
          auxiliaryGraphs (doublingSurface A τ d Q) τ c := by
  have gp := genusZeroGamma_pos b
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨C,hC,charts⟩ := genusZero_doubling_charts b (C₀ := C₀) hc he hs hn hm hr hK hδ hδ1 ha ha1
  obtain ⟨C',hC',slope⟩ := genusZero_slope b hc he hs hn hm hr hK hδ hδ1 ha ha1
  obtain ⟨c,hc',main⟩ := scaled_auxiliary_angle hC hC'
  refine ⟨c,hc',?_⟩
  filter_upwards [set,half,charts,slope,genusZero_free_boundary b hc he hs hn hm hr hK hδ ha ha1,
    genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,
    window_curve (U := Fin 0) (V := ZMod b) (S := S) gp hL₁ hS.le hε hε1,genusZero_sheet_exterior b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half charts slope free cur curve ext hd hd1 A τ a B v hf hk D F Q hD emb hq hatt s R hs₂ hR hRe apart
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hmass,N,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  obtain ⟨ch,low⟩ := charts a B v hf hk hD emb hq hatt s R hs₂ hR hRe apart
  obtain ⟨out,sl⟩ := slope a B v hf hk hD emb hq hatt apart s R hR
  have fr := free a B v hf hk hD emb hq hatt apart
  have br := (cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h
  have t0 : 0 < τ := genusZeroWaist_pos b d
  have t1 : τ ≤ 1 := by
    have h₁ := br.small
    have h₂ := Real.mul_self_sqrt t0.le
    nlinarith [Real.sqrt_nonneg τ]
  intro η V' β fl smooth
  refine main fl smooth t0 t1 out ch low sl fr ?_
  exact curve _ le_rfl A hmass (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) ext (P := Q) (set a emb hq hatt) N (α := α)
    (E := C₁*(τ^2*|Real.log τ|^2)) a D hu.1 hu.2 h _ _ χ (fun j => ⟨rfl,half a B v hf hk hD j⟩) br (fun k => Fin.elim0 k)

end SteklovLean.Realization.Finite.StackOuter
