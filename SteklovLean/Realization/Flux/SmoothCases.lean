module

public import SteklovLean.Realization.Finite.DoublingFinal
public import SteklovLean.Realization.Finite.StackScaledCharts
public import SteklovLean.Realization.Flux.HalfForce
public import SteklovLean.Realization.Flux.Pairing
public import SteklovLean.Realization.Flux.SmoothBridges
public import SteklovLean.Realization.Flux.StackForce

@[expose] public section

/-!
# Charts of class `C³` on the constructed surfaces

`doubling_smooth_all`, `genusZero_smooth_all`, `stacking_smooth_all`: every point of a constructed surface, also on the seams and on
the rims, has a chart of class `C³` of the surface.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

section doubling
variable {U V : Type} [Fintype U] [Fintype V]

theorem seamSmoothBy.charted {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set E3} {e : U ⊕ V} {dom : Set Plane}
    {F : Fin 2 → Plane → E3} (h : seamSmoothBy A τ d P e dom F) : seamCharted A τ d P e := fun i => by
  obtain ⟨κ,g,T,ch⟩ := h i
  exact ⟨dom,κ,g,F i,T,fun y hy r => (ch y hy r).imp fun _ k => ⟨k.2.1,k.2.2.1⟩⟩

/-- **The points of a doubling**, from the seams and the bridges. -/
theorem doubling_points {d τ r α α' S ε E S' ε' E' : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set E3} (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (a : collarAtlas A τ d r) (D : HalfInputs V) (h : fullGraphs A τ d) (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ)
    (sm : sheetsRegular A τ d ∧ bridgesSmooth A P a D hc hc1 h B gap χ)
    (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (hε' : 0 < ε') (hε1' : ε' ≤ 1/16)
    (half : ∀ j, P (.inr j) = range (D.patch a j) ∧ halfRings (D.chartBridge a j) τ α S ε E ∧
      heightsRegular (D.chartBridge a j) (Real.sqrt τ) ∧
      ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 → ContDiffAt ℝ 3 (coreChart (D.chartBridge a j)) x)
    (full : ∀ k, P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
        (fullModel h hc hc1 k (B k) (gap k) χ).patch (Real.sqrt τ) ∧
      fullRings (fullModel h hc hc1 k (B k) (gap k) χ) τ α S' ε' E' ∧ fullHeights h hc hc1 k (B k) (gap k) α' ∧
      ∀ x : Plane, |x.1| ≤ S' → |x.2| ≤ 4 → ContDiffAt ℝ 3 (fullModel h hc hc1 k (B k) (gap k) χ).core x) :
    ∀ X ∈ doublingSurface A τ d P, smoothAt (doublingSurface A τ d P) X := by
  obtain ⟨reg,s₁,s₂⟩ := sm
  refine doubling_cases H hc hc1 hn hρ hρ1 ?_ ?_ ?_ ?_
  · rintro (k | j)
    · exact (s₁ k).charted
    · exact (s₂ j).charted
  · intro i q hq top
    obtain ⟨Φ,hΦ,inj⟩ := reg i q hq
    have ch := H.sheet_chart hΦ inj (H.end_nhds N hc hc1 hn (by linarith) i top)
    exact ⟨Φ,_,_,ch.1,ch.2,hΦ.smooth_top.of_le (by simp)⟩
  · intro i q hq low far
    obtain ⟨Φ,hΦ,inj⟩ := reg i q hq
    have low' : (q.1 : ℝ) ≤ realizationCriticalHeight d+3 := by linarith
    have ch := H.sheet_chart hΦ inj (H.nhds_of_gt hc hc1 hρ (by linarith) (fun e => ⟨by
      by_contra! h
      have h₁ := far e (by linarith)
      have h₂ := (abs_le.mp (H.distance i hq.1 low' e)).2
      have h₃ := centreRadius_upper hc hc1 A e
        (X := outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q) (by linarith)
      linarith,far e⟩) (by linarith))
    exact ⟨Φ,_,_,ch.1,ch.2,hΦ.smooth_top.of_le (by simp)⟩
  · rintro (k | j) X hX
    · obtain ⟨eP,rings,fr,c₃⟩ := full k
      by_cases hr : centreRadius A (.inl k) X = 4*Real.sqrt τ
      · have hX' := hX
        rw [eP] at hX'
        obtain ⟨i,y,r,eX⟩ := full_rim_point hc hc1 hρ hε' hε1' h k (B k) (gap k) χ rings hX' hr
        obtain ⟨κ,g,-,ch⟩ := s₁ k i
        obtain ⟨Ψ,c,ch,e,-⟩ := ch y (mem_univ _) r
        exact ⟨Ψ,univ,y,ch,e.trans eX.symm,c⟩
      · exact full_inner_smooth H hc hc1 hρ hε' hε1' h k (B k) (gap k) χ eP rings fr c₃ hX hr
    · obtain ⟨eP,rings,hr,c₃⟩ := half j
      rw [eP,D.patch_range] at hX
      obtain ⟨Y,hY,rfl⟩ := hX
      refine half_patch_smooth rings hρ (by linarith) hS hε hε1 hr (doubling_half_placed H a D j eP).1 c₃ ?_ hY
      intro i y hy r
      obtain ⟨κ,g,-,ch⟩ := s₂ j i
      exact (ch y hy r).imp fun _ k => ⟨k.1,k.2.1,k.2.2.1⟩

end doubling

/-- **Every point of a constructed doubling with `γ ≥ 1`** has a chart of class `C³`. -/
theorem doubling_smooth_all (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      ∀ X ∈ M, smoothAt M X := by
  obtain ⟨_,_,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,hS',⟨hε',hε1'⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨_,_,near₁⟩ := doubling_core_near γ b hc (K := K) (L := L) (S := S') ha ha1 hS'.le
  obtain ⟨_,_,near₂⟩ := doubling_core_near γ b hc (K := K) (L := L) (S := S) ha ha1 hS.le
  filter_upwards [set,half,full,near₁,near₂,matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    matched_smooth γ b hc he hs hn hm hr hK hL hδ ha ha1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half full near₁ near₂ cur smooth hd hd1 F hF z h a B gap P v hu hu1 s R hcase A τ D M
  change 0 < d at hd
  obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,-,-,-,apart⟩ := hcase
  obtain ⟨-,-,Nc,set⟩ := set F hF z hz
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  refine doubling_points (α := α) (α' := α) (E := C₁*(τ^2*|Real.log τ|^2)) (S' := S') (E' := C₂*(τ^2*|Real.log τ|^2)) (set h a hu hu1 hg hq hatt) Nc
    hu hu1 (critical_neck_lower hd hd1) (Real.sqrt_pos.mpr t0) br.small a D h B gap χ
    (smooth F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart) hS.le hε hε1 hε' hε1' (fun j => ?_) (fun k => ?_)
  · exact ⟨rfl,half F hF z hz a P v hP hD j,br.half_heights j,fun x h₁ h₂ => ((near₂ F hF z hz).2 j (P j) (v j) (hP j) x h₁ h₂).1⟩
  · obtain ⟨r₁,r₂⟩ := full F hF z hz hu hu1 h ho k (B k) (gap k) (hB k)
    refine ⟨r₂,r₁,br.full_heights k,fun x h₁ h₂ => ?_⟩
    rw [FullBridge.core_eq]
    exact ((near₁ F hF z hz).1 k (B k) (gap k) (hB k) x h₁ h₂).1

/-- **Every point of a constructed doubling of genus zero** has a chart of class `C³`. -/
theorem genusZero_smooth_all (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a B v s R, genusZeroCase b χ α r K δ d a B v s R →
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
      let Q : Fin 0 ⊕ ZMod b → Set E3 := Sum.elim (fun k => Fin.elim0 k) fun j => range (D.patch a j)
      let M := doublingSurface A τ d Q
      ∀ X ∈ M, smoothAt M X := by
  obtain ⟨_,_,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨D₀,near⟩ := window_half_near hc ha ha1 hK hS.le
  filter_upwards [set,half,waist_eventually (genusZeroGamma_pos b) near,genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,
    genusZero_smooth b hc he hs hn hm hr hK hδ ha ha1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half near cur smooth hd hd1 a B v s R hcase A τ D Q M
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hf,hk,hD,emb,hq,hatt,-,-,apart⟩ := hcase
  obtain ⟨-,Nc,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have br := (cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h
  have t0 : 0 < τ := genusZeroWaist_pos b d
  refine doubling_points (α := α) (α' := α) (E := C₁*(τ^2*|Real.log τ|^2)) (S' := 1) (E' := 0) (set a emb hq hatt) Nc
    hu.1 hu.2 (critical_neck_lower hd hd1) (Real.sqrt_pos.mpr t0) br.small a D h _ _ χ
    (smooth a B v hf hk hD emb hq hatt apart hu.1 hu.2 h) hS.le hε hε1 hε hε1 (fun j => ?_) (fun k => Fin.elim0 k)
  have hF : finiteDoublingBoundaryForce d A j = 0 := genusZeroNativeData_boundary_force_zero b ⟨hd,hd1⟩ j
  have hwt : A.boundaryWeight j = 1 := rfl
  have hdata : forcedHalfData A τ d α K j (B j) (v j) := by
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,_,_,p11⟩ := hD.2.2.2.2.2 j
    unfold forcedHalfData
    simp only [hF,hwt,mul_zero,zero_div,mul_one]
    exact ⟨p1,p2,p3,p4,p11,(hk j).1,p7,p5,p6,p8,⟨⟨hf.1 j,(hk j).2.1⟩,(hk j).2.2⟩,hf.2 j⟩
  have nr := near _ le_rfl d hd hd1.le A (fun k => Fin.elim0 k) j (B j) (v j) hdata
  dsimp only at nr
  simp only [hF,hwt,mul_zero,zero_div,mul_one] at nr
  exact ⟨rfl,half a B v hf hk hD j,br.half_heights j,fun x h₁ h₂ => (nr.1 x h₁ h₂).1⟩

/-- **Every point of a constructed stacking** has a chart of class `C³`. -/
theorem stacking_smooth_all (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (W : Plane → Plane) {q C d A : ℝ} (A₁ : ℝ) {r₀ β : ℝ} (δ K : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) :
    let n := stackingPhaseCountExcess gamma B
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let D := stackBridge n m v q τ y W χ E O
      let M := stackSurface a o p (m+2) (Real.sqrt τ) u D
      ∀ X ∈ M, smoothAt M X := by
  intro n
  obtain ⟨S,ε,K',hS,⟨hε,hε1⟩,_,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  obtain ⟨D₀,_,near⟩ := stacking_core_near hc (A := A) hr₀ hβ hβ1 hS
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [rings,near,stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint n m hq hq1 hC hd hA,stacking_sheet_extends n m (C := C) (d := d) hq hq1,
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),self_mem_nhdsWithin]
    with τ rings near set disj ext hρ1 ht y E O sc R hcase α a s u o p D M X hX
  have t0 : 0 < τ := ht
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
  obtain ⟨⟨hY,sep,data⟩,V,T,-⟩ := hcase
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid (Real.sqrt τ) := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights (Real.sqrt τ) (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have G := fun i hi j => (T i hi j).2
  have sets := set v y hY sep data D V₁ V₂ G
  have pd := disj v y hY sep data D V₂
  have ex := ext v y hY sep data o p
  have hρ2 : 21*Real.sqrt τ ≤ 1/8192 := by linarith
  rcases stack_cases ρ0 hρ2 sets pd V₁ G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hX⟩
  · obtain ⟨Φ,hΦ,inj⟩ := ex k hk x hx
    have ch := StackOuter.sheet_chart (sets k hk) hΦ inj n₁ n₂
    exact ⟨Φ,_,_,ch.1,ch.2,hΦ.smooth_top.of_le (by simp)⟩
  obtain ⟨Y,hY',rfl⟩ := hX
  obtain ⟨⟨-,inner,outer⟩,-⟩ := T i hi j
  obtain ⟨reg,rg,-⟩ := rings _ _ _ _ _ inner outer (V i hi j).1 (V i hi j).2.2
  refine half_patch_smooth rg ρ0 (by linarith) hS hε hε1 reg (stack_half_placed ρ0 (by linarith) sets pd hi j).1
    (fun x h₁ h₂ => (near _ _ _ _ inner (O i j) x h₁ h₂).1) (fun l z hz r => ?_) hY'
  have he : sheetSign l = 1 ∨ sheetSign l = -1 := by fin_cases l <;> simp [sheetSign]
  have hi' := Finset.mem_Ioo.mp hi
  have regs (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : heightsRegular (D i j) (Real.sqrt τ) := by
    obtain ⟨⟨-,inner,outer⟩,-⟩ := T i hi j
    exact (rings _ _ _ _ _ inner outer (V i hi j).1 (V i hi j).2.2).1
  have seam (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) (j : stackMarks (m+2) (stackingHeightSourceCount n) k)
      (he : (sheetSign l = 1 ∧ k = j.1.val.val+1) ∨ (sheetSign l = -1 ∧ k = j.1.val.val)) :
      ∃ Ψ, ContDiffAt ℝ 3 Ψ z ∧ surfaceChart M Ψ halfPlane z ∧
        Ψ z = stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
          (collarGraph (D j.1.val.val j.2) (Real.sqrt τ) (sheetSign l) z) := by
    obtain ⟨g,T⟩ := stack_seam_data ρ0 hρ2 sets pd V₁ G k hk j _ he
    obtain ⟨Ψ,c,ch,e₀,-⟩ := seam_smooth T (regs _ (mark_mem j) j.2) hz r fun x hx => (ex k hk x hx).imp fun _ h => h.1
    exact ⟨Ψ,c,ch,e₀.trans (seamMap_collar r.le)⟩
  obtain ⟨k,hk⟩ : ∃ k, (sheetSign l = 1 ∧ k = i+1) ∨ (sheetSign l = -1 ∧ k = i) := by
    rcases he with h | h
    · exact ⟨i+1,.inl ⟨h,rfl⟩⟩
    · exact ⟨i,.inr ⟨h,rfl⟩⟩
  have mk : k ∈ Finset.Icc 1 (m+2) := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hik : i = k-1 ∨ i = k := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inl (by simp)
    · exact .inr rfl
  exact seam k mk ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩ hk

end SteklovLean.Realization.Flux
