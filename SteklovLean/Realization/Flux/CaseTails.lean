module

public import SteklovLean.Realization.Finite.DoublingAngle
public import SteklovLean.Realization.Flux.DoublingForce
public import SteklovLean.Realization.Flux.Pairing
public import SteklovLean.Realization.Flux.StackForce

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The tails of the bridges of the constructed surfaces

`doubling_tails`, `genusZero_tails`, `stacking_tails`: on every constructed surface the hypotheses of `full_actual` and
`half_actual` hold at all bridges, with one constant chosen before the parameter.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The tails of a half bridge are charted between the radii `ρ` and `4ρ`, with their edges on the sphere. -/
structure halfTail (M : Set E3) (r : E3 → ℝ) (T : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (N : ℝ) : Prop where
  valid : T.valid ρ
  low : T.a*(Real.cosh 1+1) ≤ ρ
  side : sideCharted M r (fun d y => 0+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring ρ (4*ρ)) N
  edge : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring ρ (4*ρ), x.1 = 0 → ‖0+L (collarGraph T ρ d x)‖ = 1

/-- What the surface needs for the force map. -/
structure outerFree (M : Set E3) (ρ : ℝ) : Prop where
  small : ρ ≤ 1/400
  out : ∀ X ∈ M, 1 ≤ ‖X‖
  free : freeBoundary M
  curve : ∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X

theorem doubling_tails (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let l := realizationCriticalParameter d
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      outerFree M (Real.sqrt τ) ∧
      (∀ i, sideCharted M R (fun e y => centrePoint A (.inl i)+fullAxesAt A hu hu1 i
        (flatGraph ((fullModel h hu hu1 i (B i) (gap i) χ).f e) y)) univ (univ ∩ ring (Real.sqrt τ) (4*Real.sqrt τ)) N) ∧
      ∀ j, halfTail M R (D.chartBridge a j) (Real.sqrt τ) (halfFrame l (A.boundaryAngle j)) N := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S₂,ε₂,C₂,hS₂,⟨hε₂,hε₂1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S₁,ε₁,C₁,hS₁,⟨hε₁,hε₁1⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨Ct,hCt,tails⟩ := half_tails
  obtain ⟨_,_,slope⟩ := matched_slope γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
  refine ⟨max 32 Ct,(by norm_num : (1:ℝ) ≤ 32).trans (le_max_left _ _),?_⟩
  filter_upwards [set,half,full,win,slope,matched_free_boundary γ b hc he hs hn hm hr hK hL hδ ha ha1,
    matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    window_curve (U := ZMod γ) (V := ZMod b) (S := S₂) gp hL₁ hS₂.le hε₂ hε₂1,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),pole,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (full_cylinders_far (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half full win slope free cur curve ext ctl pole hhi cyl hd hd1 F hF z h a B gap P v hu hu1 s R hcase l A τ D M
  change 0 < d at hd
  obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,hs₁,hs₂,hR,apart⟩ := hcase
  obtain ⟨hv,_,_,_,hp,hh,_⟩ := win F hF z hz
  obtain ⟨hmass,_,Nc,set⟩ := set F hF z hz
  obtain ⟨z₂,h₂,_,ext⟩ := ext F hF
  obtain ⟨z₃,h₃,_,ctl⟩ := ctl F hF
  obtain ⟨z₄,h₄,_,_,_,hhigh,_⟩ := pole F hF
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  subst z₂ z₃ z₄
  let Q := fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
  have out := (slope F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart s R hR).1
  have fr := free F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr t0
  have setting : doublingSetting A τ d Q := set h a hu hu1 hg hq hatt
  have rings (j : ZMod b) := half F hF z hz a P v hP hD j
  have crv : ∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X := by
    refine curve _ hv A hmass hp hh ext (P := Q) setting Nc (α := α) (E := C₂*(τ^2*|Real.log τ|^2)) a D
      hu hu1 h B gap χ (fun j => ⟨rfl,rings j⟩) br ?_
    rintro k _ ⟨q,rfl⟩
    exact cyl _ hv hd hd1 hhi ctl hu hu1 h ho k α (B k) (gap k) (hB k) (hhigh k) χ hc he hs hn hm q
  have ρ1 : Real.sqrt τ ≤ 1/400 := br.small.trans (by norm_num)
  have scale {X : E3} (e : ZMod γ ⊕ ZMod b) (hX : X ∈ Q e) : R X = s e X := hR.2.1 e X hX
  refine ⟨⟨ρ1,out,fr,crv⟩,fun i => ?_,fun j => ?_⟩
  · obtain ⟨rg,eP⟩ := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
    have fs := fullScaled_of h hu hu1 i (B i) (gap i) χ (hs₁ i) (r := R) fun X hX => scale (.inl i) hX
    exact (full_tails setting hu hu1 ρ0 hε₁ h i (B i) (gap i) χ eP rg (br.full_heights i) out fs rg.2.2.1 le_rfl).mono
      (by norm_num) (le_max_left _ _)
  · have rg := rings j
    obtain ⟨pl,hsc⟩ := doubling_half_placed setting a D j rfl
    have fs := hsc (hs₂ j) (R := R) fun X hX => scale (.inr j) hX
    obtain ⟨side,sph⟩ := tails rg ρ0 ρ1 hε₂ (br.half_heights j) pl out fs rg.2.2.1 le_rfl
    have p : 0 < (D.chartBridge a j).a/ε₂ := div_pos (hP j).1 hε₂
    exact ⟨rg.1,by linarith [rg.2.2.2.1,rg.2.2.1],side.mono hCt (le_max_right _ _),sph⟩


theorem stacking_tails (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle)
    {q C d A r₀ δ₀ β A₁ δ C₀ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ N : ℝ, 1 ≤ N ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ C₀ τ y E O sc R →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let D := stackBridge n m v q τ y W χ E O
      let M := stackSurface a o p (m+2) ρ u D
      outerFree M ρ ∧ ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfTail M R (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) N := by
  intro n
  obtain ⟨S₂,ε,K,hS₂,⟨hε,hε1⟩,hK,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  obtain ⟨Ct,hCt,tails⟩ := half_tails
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨max 1 Ct,le_max_left _ _,?_⟩
  filter_upwards [rings,self_mem_nhdsWithin,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint n m hq hq1 hC hd hA,
    stacking_data_free n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm,
    stacking_data_curve n m (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hc he hs hn hm,
    hrt.eventually_lt_const (show (0:ℝ) < 1/400 by norm_num)]
    with τ rings ht set disj free curve small y E O sc R hcase α a s u o p ρ D M
  have τ0 : 0 < τ := ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr τ0
  obtain ⟨⟨hY,sep,data⟩,V,T,P,hsc,hR⟩ := hcase
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have sets := set v y hY sep data D V₁ V₂ fun i hi j => (T i hi j).2
  have pd := disj v y hY sep data D V₂
  have out : ∀ X ∈ M, 1 ≤ ‖X‖ := P.2.2.2.1
  refine ⟨⟨small.le,out,free v y hY sep data E O V T,curve v y hY sep data E O V T⟩,fun i hi j => ?_⟩
  obtain ⟨⟨_,inner,outer⟩,-⟩ := T i hi j
  obtain ⟨reg,rg,-⟩ := rings _ _ _ _ _ inner outer (V i hi j).1 (V i hi j).2.2
  obtain ⟨pl,hsc'⟩ := stack_half_placed ρ0 (by linarith : ρ ≤ 1/120) sets pd hi j
  obtain ⟨side,sph⟩ := tails rg ρ0 small.le hε reg pl out (hsc' (hsc i hi j) fun X hX => hR.2.1 i hi j X hX) rg.2.2.1 le_rfl
  have p : 0 < s i j/ε := div_pos inner.2.1 hε
  have l₁ : s i j*(Real.cosh 1+1) < s i j/ε := rg.2.2.2.1
  have l₂ : 2*(s i j/ε) ≤ ρ := rg.2.2.1
  have low : s i j*(Real.cosh 1+1) ≤ ρ := by linarith
  exact ⟨rg.1,low,side.mono hCt (le_max_right _ _),sph⟩

end SteklovLean.Realization.Flux
