module

public import SteklovLean.Realization.Embedding.DoublingBridges
public import SteklovLean.Realization.Embedding.DoublingSeparation
public import SteklovLean.Realization.Embedding.OuterHalf
public import SteklovLean.Realization.Finite.DoublingFinal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on the doublings of the article: the matched family with `γ ≥ 1` full bridges, uniformly on the
force ball, and the family of genus zero. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.FieldChord

private abbrev E := ExteriorAmbient

theorem bridgeTube.mono {c c' K K' Λ Λ' τ : ℝ} {ν : E → E} {P : Set E} {X₀ : E} {R : E → ℝ}
    (h : bridgeTube c K Λ τ ν P X₀ R) (ht : 0 < τ) (hc : c' ≤ c) (hK : K ≤ K') (hΛ : Λ ≤ Λ') :
    bridgeTube c' K' Λ' τ ν P X₀ R := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨h₁,fun X hX Y hY near => ?_,fun X hX Y near far => ?_⟩
  · exact (h₂ X hX Y hY (near.trans (mul_le_mul_of_nonneg_right hc ht.le))).mono (div_le_div_of_nonneg_right hK ht.le)
  · obtain ⟨Z,hZ,rZ,dZ⟩ := h₃ X hX Y (near.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))) far
    exact ⟨Z,hZ,rZ,dZ.trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))⟩

theorem halfFrame_axis {U V : Type} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (A : FiniteDoublingData c U V) (j : V) :
    halfFrame c (A.boundaryAngle j) sphereChartXAxis = centrePoint A (.inr j) := by
  have h := (halfFrame_height hc hc1 (A.boundaryAngle j) (halfFrame c (A.boundaryAngle j) sphereChartXAxis)).2
  rw [LinearIsometryEquiv.symm_apply_apply,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

/-- The data of the half bridges of the doublings contain what the tube estimate uses. -/
theorem forced_tubeData {α K : ℝ} (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε r N : ℝ, 0 < ε ∧ 0 < r ∧ 0 < N ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
      ∀ {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
      halfTubeData N r τ (τ*A.boundaryWeight j)
        (τ*A.boundaryWeight j*finiteDoublingBoundaryForce d A j/realizationCriticalParameter d) α B v := by
  obtain ⟨ε,r,K',hε,hr,hK',data⟩ := doubling_half_data ha ha1
  refine ⟨ε,r,K+K',hε,hr,by positivity,?_⟩
  intro d hd hd1 τ ht hs U V _ _ A hp j B v hB
  obtain ⟨B',k,eB,mid,smooth,_⟩ := data d hd hd1 τ ht hs A hp K j B v hB
  obtain ⟨h₁,h₂,h₃,h₄,_,_,_,_,_,h₅,_⟩ := hB
  have KN : K ≤ K+K' := by linarith
  exact ⟨⟨B',k,0,eB,middleGraph_weaken (by linarith) (by positivity) mid⟩,h₁,
    h₂.trans (mul_le_mul_of_nonneg_right KN h₁.le),h₃.trans (mul_le_mul_of_nonneg_right KN ht.le),
    h₄.trans (mul_le_mul_of_nonneg_right KN h₁.le),halfGapEstimate_mono KN h₁ h₅,smooth⟩

/-- The seams of the charted bridges have the ray property, and their points on the seams lie on the sheets. -/
theorem charted_rays {U V : Type} [Fintype U] [Fintype V] {c τ d r α' : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set E} {a : collarAtlas A τ d r} {D : HalfInputs V} {hc : 0 < c} {hc1 : c < 1} {h : fullGraphs A τ d}
    {B gap : U → ℝ × ℝ → ℝ} {χ : ℝ → ℝ} (br : bridgesCharted A P a D hc hc1 h B gap χ α') : raySeams A τ d P := by
  rintro (k | j) i
  · obtain ⟨κ,g,T,_⟩ := br.full_seam k i
    exact ⟨univ,κ,g,_,T,fun _ _ _ _ => mem_univ _⟩
  · obtain ⟨κ,g,T,_⟩ := br.half_seam j i
    exact ⟨halfPlane,κ,g,_,T,fun y hy t ht => mul_nonneg (zero_le_one.trans ht) hy⟩

/-- **The tube condition on the matched doublings.** For small `d`, uniformly on the force ball, two points of the
surface at distance at most `τ/K` satisfy the tube condition with the constant `K/τ`, for every continuous unit
normal. -/
theorem matched_doubling_tube (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (ha : 0 < α) (ha1 : α < 1) :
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
            mixedAttachment A τ d G (D.patch a) → centresApart A δ →
            ∀ ν : E → E, unitNormalOn (doublingSurface A τ d Q) ν →
              surfaceTube (C/τ) (doublingSurface A τ d Q) ν := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,_,⟨hε',hε1'⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨δ₁,hδ₁,sep⟩ := matched_separation γ b hK hL
  obtain ⟨c₁,K₁,Λ₁,hc₁,hK₁,hΛ₁,fullT⟩ := matched_full_tube γ b hc he hs hn hm hK ha ha1
  obtain ⟨ε₂,r₂,N,hε₂,hr₂,hN,forced⟩ := forced_tubeData hL ha ha1
  obtain ⟨C₃,hC₃,outer⟩ := doubling_half_outer_size γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨c₂,K₂,Λ₂,hc₂,hK₂,hΛ₂,halfT⟩ := half_bridge_tube hc he hs hn hm (A := N) hr₂ hC₃ ha ha1
  obtain ⟨C,hC,tube⟩ := doubling_tube (U := ZMod γ) (V := ZMod b) (δ := min δ₁ δ) gp hL₁ (show (0:ℝ) < 1/150 by norm_num)
    (by positivity) (show 0 < min c₁ c₂ by positivity) (show 0 < max K₁ K₂ by positivity)
    (show 0 ≤ max Λ₁ Λ₂ by positivity)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε₂ one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,full,sep,fullT,outer,waist_eventually gp halfT,tube,win,
    matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    waist_eventually gp (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half full sep fullT outer halfT tube win cur lg hd hd1 F hF z hz A τ h a B gap P v ho hB hP hu hu1 G D Q
      hD hg hq hatt apart ν hν
  change 0 < d at hd
  obtain ⟨hv,_,_,_,hp,_,sm,_⟩ := win F hF z hz
  obtain ⟨hmass,hts,near,set⟩ := set F hF z hz
  obtain ⟨gapS,_,sepS⟩ := sep F hF z hz
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have s1 : 1 ≤ |Real.log τ| := by
    have : Real.log τ ≤ -1 := lg _ hv
    linarith [neg_le_abs (Real.log τ)]
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  have fl (k : ZMod γ) := full F hF z hz hu hu1 h ho k (B k) (gap k) (hB k)
  have hl (j : ZMod b) := half F hF z hz a P v hP hD j
  have subQ (e) : Q e ⊆ doublingSurface A τ d Q := fun X hX => .inr (mem_iUnion.mpr ⟨e,hX⟩)
  refine tube _ hv A hts hmass (P := Q) (set h a hu hu1 hg hq hatt) near (fun q hq => ?_) (fun e f hne X hX Y hY => ?_)
    (fun e f hne => ?_) (charted_rays br) ?_ ν hν ?_
  · refine le_trans ?_ (gapS q hq)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le s1) (by norm_num)
  · rw [← dist_eq_norm]
    exact (min_le_left _ _).trans (sepS h a B gap ho hB hu hu1 D hD e f hne X hX Y hY)
  · have h₁ := apart e f hne
    have h₂ : min δ₁ δ ≤ δ := min_le_right _ _
    linarith
  · rintro (k | j) X hX hR
    · have hX' : X ∈ range (h.cylinder hu hu1 k (B k) (gap k) χ) := hX
      rw [(fl k).2] at hX'
      obtain ⟨i,y,hy,rfl⟩ := full_rim_point hu hu1 hρ hε' hε1' h k (B k) (gap k) χ (fl k).1 hX' hR
      obtain ⟨κ,g,T,_⟩ := br.full_seam k i
      exact T.rim_sheet hρ (mem_univ y) hy
    · obtain ⟨i,y,hy,hy',rfl⟩ := half_rim_point hρ (by have := br.small; linarith) hS.le hε hε1 a D j (hl j) hX hR
      obtain ⟨κ,g,T,_⟩ := br.half_seam j i
      exact T.rim_sheet hρ hy hy'
  · rintro (k | j)
    · exact (fullT F hF z hz hu hu1 h ho k (B k) (gap k) (hB k) hν (subQ (.inl k))).mono ht (min_le_left _ _)
        (le_max_left _ _) (le_max_left _ _)
    · have dat := forced d hd hd1.le τ ht sm A hp j (P j) (v j) (hP j)
      have eP : Q (.inr j) = halfFrame _ (A.boundaryAngle j) '' range ((D.chartBridge a j).rectangle (Real.sqrt τ)) :=
        D.patch_range a j
      have res := halfT _ hv _ _ (P j) (v j) (a.outerData j) dat (outer F hF z hz a j (P j) (v j) (hP j)) (hl j).1
        (halfFrame _ (A.boundaryAngle j)) hν (eP ▸ subQ (.inr j))
      rw [halfFrame_axis hu hu1 A j] at res
      rw [eP]
      exact res.mono ht (min_le_right _ _) (le_max_right _ _) (le_max_right _ _)

/-- **The tube condition on the doublings of genus zero.** -/
theorem genusZero_doubling_tube (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set E := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) → centresApart A δ →
        ∀ ν : E → E, unitNormalOn (doublingSurface A τ d Q) ν →
          surfaceTube (C/τ) (doublingSurface A τ d Q) ν := by
  have gp := genusZeroGamma_pos b
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨δ₁,hδ₁,sep⟩ := genusZero_separation b hK
  obtain ⟨ε₂,r₂,N,hε₂,hr₂,hN,forced⟩ := forced_tubeData hK ha ha1
  obtain ⟨C₃,hC₃,outer⟩ := genusZero_half_outer_size b hc he hs hn hm hK ha ha1 hr
  obtain ⟨c₂,K₂,Λ₂,hc₂,hK₂,hΛ₂,halfT⟩ := half_bridge_tube hc he hs hn hm (A := N) hr₂ hC₃ ha ha1
  obtain ⟨C,hC,tube⟩ := doubling_tube (U := Fin 0) (V := ZMod b) (δ := min δ₁ δ) gp hL₁ (show (0:ℝ) < 1/6 by norm_num)
    (by positivity) hc₂ hK₂ hΛ₂.le
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,sep,outer,waist_eventually gp halfT,tube,waist_eventually_small gp hε₂,
    genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,
    waist_eventually gp (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half sep outer halfT tube sm cur lg hd hd1 A τ a B v hf hk D F Q hD emb hq hatt apart ν hν
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hmass,near,set⟩ := set
  obtain ⟨gapS,_,sepS⟩ := sep
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have s1 : 1 ≤ |Real.log τ| := by
    have : Real.log τ ≤ -1 := lg _ le_rfl
    linarith [neg_le_abs (Real.log τ)]
  have br := (cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h
  have hl (j : ZMod b) := half a B v hf hk hD j
  have eD : forcedHalfInputs A τ d α B v χ = D := genusZero_forcedInputs b ⟨hd,hd1⟩ α B v χ
  have hP (j : ZMod b) : forcedHalfData A τ d α K j (B j) (v j) := by
    have hD' : (forcedHalfInputs A τ d α B v χ).valid a K := eD ▸ hD
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,_,_,p11⟩ := hD'.2.2.2.2.2 j
    exact ⟨p1,p2,p3,p4,p11,(hk j).1,p7,p5,p6,p8,⟨⟨hf.1 j,(hk j).2.1⟩,(hk j).2.2⟩,hf.2 j⟩
  have subQ (e) : Q e ⊆ doublingSurface A τ d Q := fun X hX => .inr (mem_iUnion.mpr ⟨e,hX⟩)
  refine tube _ le_rfl A (fun k => Fin.elim0 k) hmass (P := Q) (set a emb hq hatt) near (fun q hq => ?_)
    (fun e f hne X hX Y hY => ?_) (fun e f hne => ?_) (charted_rays br) ?_ ν hν ?_
  · refine le_trans ?_ (gapS q hq)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le s1) (by norm_num)
  · rcases e with k | i
    · exact Fin.elim0 k
    rcases f with k | j
    · exact Fin.elim0 k
    rw [← dist_eq_norm]
    exact (min_le_left _ _).trans (sepS a D hD i j (fun h => hne (congrArg Sum.inr h)) X hX Y hY)
  · have h₁ := apart e f hne
    have h₂ : min δ₁ δ ≤ δ := min_le_right _ _
    linarith
  · rintro (k | j) X hX hR
    · exact Fin.elim0 k
    · obtain ⟨i,y,hy,hy',rfl⟩ := half_rim_point hρ (by have := br.small; linarith) hS.le hε hε1 a D j (hl j) hX hR
      obtain ⟨κ,g,T,_⟩ := br.half_seam j i
      exact T.rim_sheet hρ hy hy'
  · rintro (k | j)
    · exact Fin.elim0 k
    · have dat := forced d hd hd1.le τ ht (sm _ le_rfl) A (fun k => Fin.elim0 k) j (B j) (v j) (hP j)
      have eP : Q (.inr j) = halfFrame _ (A.boundaryAngle j) '' range ((D.chartBridge a j).rectangle (Real.sqrt τ)) :=
        D.patch_range a j
      have e₁ : τ*A.boundaryWeight j = τ := congrFun (congrArg HalfInputs.a eD) j
      have e₂ : τ*A.boundaryWeight j*finiteDoublingBoundaryForce d A j/realizationCriticalParameter d = 0 :=
        congrFun (congrArg HalfInputs.b eD) j
      rw [e₂,e₁] at dat
      have res := halfT _ le_rfl _ _ (B j) (v j) (a.outerData j) dat (outer a j (B j) (v j) (hP j)) (hl j).1
        (halfFrame _ (A.boundaryAngle j)) hν (eP ▸ subQ (.inr j))
      rw [halfFrame_axis hu.1 hu.2 A j] at res
      rw [eP]
      exact res

end SteklovLean.Realization.Embedding
