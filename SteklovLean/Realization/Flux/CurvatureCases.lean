module

public import SteklovLean.Realization.Finite.DoublingCharts
public import SteklovLean.Realization.Finite.DoublingSlopeFamilies
public import SteklovLean.Realization.Flux.EndCurvature
public import SteklovLean.Realization.Flux.SmoothCases

@[expose] public section

/-!
# Finite total curvature of the constructed surfaces

`doubling_total_curvature`, `genusZero_total_curvature`, `stacking_total_curvature`: the graph of every small global height over a
constructed surface has finite total curvature, if the height has limits on the ends in the sense of the paper.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.FieldChord CylinderEnd
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

theorem height_le {C₀ c Λ τ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) (ht : 0 < τ) (h : Λ^N*τ ≤ c/C₀) : C₀*Λ^N*τ^2 ≤ c*τ := by
  have h₁ := (le_div_iff₀ hC₀).mp h
  calc C₀*Λ^N*τ^2 = Λ^N*τ*C₀*τ := by ring
    _ ≤ c*τ := mul_le_mul_of_nonneg_right h₁ ht.le

/-- **lem:ends for the doublings with `γ ≥ 1`**: finite total curvature. -/
theorem doubling_total_curvature (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ₀ : 0 < δ) (hδ₁ : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let l := realizationCriticalParameter d
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      let Λ := d⁻¹+|Real.log τ|
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
        (∀ i : Fin 2, ∃ w₀ B' T, endHeight α' δ' B' T w₀
          (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x)))) →
        finiteCurvature M (graphOver β ν w) := by
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨C₁,_,sce⟩ := window_scale_ends (U := ZMod γ) (V := ZMod b) gp hδ₀ hδ₁
  obtain ⟨C₂,hC₂,charts⟩ := matched_doubling_charts γ b hc he hs hn hm (C₀ := C₁) hr hK hL hδ₀ hδ₁ ha ha1
  obtain ⟨_,_,slope⟩ := matched_slope γ b hc he hs hn hm hr hK hL hδ₀ hδ₁ ha ha1
  obtain ⟨c,hc',near⟩ := curvature_near hC₂
  filter_upwards [doubling_ends_graph γ b χ α r K L δ hα hα1 hδ hδ1 N hC₀,set,win,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),
    doubling_endSheet (U := ZMod γ) (V := ZMod b) hL₁,sce,charts,slope,doubling_smooth_all γ b hc he hs hn hm hr hK hL hδ₀ ha ha1,
    doubling_small gp (show 0 < c/C₀ by positivity) N]
    with d ends set win sq sheet sce charts slope smooth sm F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ ν hν η W β hW fl hβ hη w hw dw
  have g (i : Fin 2) : graphicalEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
    obtain ⟨w₀,B',T,dw⟩ := dw i
    exact (ends F hF z h a B gap P v hu hu1 s R hcase).2 hν hW fl hη hw i dw
  have smX := smooth F hF z h a B gap P v hu hu1 s R hcase
  obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,s₁,s₂,sc,apart⟩ := hcase
  obtain ⟨hv,-⟩ := win F hF z hz
  obtain ⟨hmass,hp,Nc,set⟩ := set F hF z hz
  have H := set h a hu hu1 hg hq hatt
  have small := sq _ hv
  have es := sheet A hmass hp small H Nc
  obtain ⟨sch,low⟩ := charts F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt s R s₁ s₂ sc
    (sce _ hv A H.top Nc _ s R sc) apart
  have out := (slope F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart s R sc).1
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have t1 : τ ≤ 1 := by
    have h₁ : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt t0.le
    have h₂ : Real.sqrt τ ≤ 1/200000 := small
    nlinarith [Real.sqrt_nonneg τ]
  refine finiteCurvature_sheets (P := fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)) rfl
    (fun i => verticalDomain_closed hu hu1 A _ _ (H.cont i)) (fun i => (H.cont i).mono inter_subset_left) (fun e => ?_) (fun X hX =>
      near fl hβ t0 t1 out sch low hν hW hw hη (height_le N hC₀ t0 (sm _ hv).2) X hX (smX X hX))
    fun i => end_piece hα hδ hu hu1 (es i) (g i)
  exact isCompact_range (hatt.1.continuous.comp (f := fun p : Icc (0:ℝ) 1 × bridgeAngles e =>
    (p.1,(⟨e,p.2⟩ : Σ i : ZMod γ ⊕ ZMod b, bridgeAngles i))) (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)))

/-- **lem:ends for the doublings of genus zero**: finite total curvature. -/
theorem genusZero_total_curvature (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ₀ : 0 < δ) (hδ₁ : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a B v s R, genusZeroCase b χ α r K δ d a B v s R →
      let l := realizationCriticalParameter d
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
      let Q : Fin 0 ⊕ ZMod b → Set E3 := Sum.elim (fun k => Fin.elim0 k) fun j => range (D.patch a j)
      let M := doublingSurface A τ d Q
      let Λ := d⁻¹+|Real.log τ|
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
        (∀ i : Fin 2, ∃ w₀ B' T, endHeight α' δ' B' T w₀
          (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x)))) →
        finiteCurvature M (graphOver β ν w) := by
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  have gp := genusZeroGamma_pos b
  obtain ⟨C₁,_,sce⟩ := window_scale_ends (U := Fin 0) (V := ZMod b) gp hδ₀ hδ₁
  obtain ⟨C₂,hC₂,charts⟩ := genusZero_doubling_charts b hc he hs hn hm (C₀ := C₁) hr hK hδ₀ hδ₁ ha ha1
  obtain ⟨_,_,slope⟩ := genusZero_slope b hc he hs hn hm hr hK hδ₀ hδ₁ ha ha1
  obtain ⟨c,hc',near⟩ := curvature_near hC₂
  filter_upwards [genusZero_ends_graph b χ α r K δ hα hα1 hδ hδ1 N hC₀,set,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),
    doubling_endSheet (U := Fin 0) (V := ZMod b) hL₁,sce,charts,slope,genusZero_smooth_all b hc he hs hn hm hr hK hδ₀ ha ha1,
    doubling_small gp (show 0 < c/C₀ by positivity) N,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d ends set sq sheet sce charts slope smooth sm hd hd1 a B v s R hcase l A τ D Q M Λ ν hν η W β hW fl hβ hη w hw dw
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have g (i : Fin 2) : graphicalEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
    obtain ⟨w₀,B',T,dw⟩ := dw i
    exact (ends a B v s R hcase).2 hν hW fl hη hw i dw
  have smX := smooth a B v s R hcase
  obtain ⟨hf,hk,hD,emb,hq,hatt,s₂,sc,apart⟩ := hcase
  obtain ⟨hmass,Nc,set⟩ := set
  have H := set a emb hq hatt
  have small := sq _ le_rfl
  have es := sheet A hmass (fun k => Fin.elim0 k) small H Nc
  obtain ⟨sch,low⟩ := charts a B v hf hk hD emb hq hatt s R s₂ sc (sce _ le_rfl A H.top Nc _ s R sc) apart
  have out := (slope a B v hf hk hD emb hq hatt apart s R sc).1
  have t0 : 0 < τ := genusZeroWaist_pos b d
  have t1 : τ ≤ 1 := by
    have h₁ : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt t0.le
    have h₂ : Real.sqrt τ ≤ 1/200000 := small
    nlinarith [Real.sqrt_nonneg τ]
  refine finiteCurvature_sheets (P := Q) rfl
    (fun i => verticalDomain_closed hu.1 hu.2 A _ _ (H.cont i)) (fun i => (H.cont i).mono inter_subset_left) (fun e => ?_) (fun X hX =>
      near fl hβ t0 t1 out sch low hν hW hw hη (height_le N hC₀ t0 (sm _ le_rfl).2) X hX (smX X hX))
    fun i => end_piece hα hδ hu.1 hu.2 (es i) (g i)
  rcases e with k | j
  · exact Fin.elim0 k
  · exact isCompact_range (emb.continuous.comp (f := fun p : Icc (0:ℝ) 1 × ↥coreAngles => (p.1,(⟨j,p.2⟩ : Σ _ : ZMod b, ↥coreAngles)))
      (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)))

/-- **lem:ends for the stackings**: finite total curvature. -/
theorem stacking_total_curvature (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (W : Plane → Plane) {q C d A : ℝ} (A₁ : ℝ) {r₀ β δ : ℝ} (K : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/8)
    {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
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
      let Λ := |Real.log τ|
      stackingScaleEnds a o p (m+2) (Real.sqrt τ) δ K u R →
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
        auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
        (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀
          (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) →
        finiteCurvature M (graphOver b ν w) := by
  intro n
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C₂,c₁,hC₂,hc₁,charts⟩ := stacking_data_charts n m (δ₁ := δ) (C₀ := K) (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hδ₀ hδ₁
    hc he hs hn hm
  obtain ⟨c,hc',near⟩ := curvature_near hC₂
  filter_upwards [stacking_ends_graph gamma B m v χ W A₁ r₀ β δ K hq hq1 hC hd hA hα hα1 hδ hδ1 N hC₀,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),charts,
    stacking_smooth_all gamma B m v hc he hs hn hm W A₁ δ K hq hq1 hC hd hA hr₀ hβ hβ1,
    stack_small (show 0 < c*(4*c₁)/C₀ by positivity) N,hrt.eventually_le_const (show (0:ℝ) < 1/400 by norm_num),
    (eventually_lt_nhds (show (0:ℝ) < 1/(4*c₁) by positivity)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with τ ends set charts smooth sm hρ hτ ht y E O sc R hcase α a s u o p D M Λ hRe ν hν η Z b hZ fl hb hη w hw dw
  have t0 : 0 < τ := ht
  have g (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) : graphicalEnd α' δ' (stackGrowth α k) (4/5) (u k) b ν w := by
    obtain ⟨w₀,B',T,dw⟩ := dw k hk
    exact (ends y E O sc R hcase).2 hν hZ fl hη hw k hk dw
  have smX := smooth y E O sc R hcase
  obtain ⟨⟨hY,sep,data⟩,V,T,P,s₁,s₂⟩ := hcase
  have sets := set v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1) (fun i hi j => (T i hi j).2)
  obtain ⟨sch,low⟩ := charts v y hY sep data E O V T sc R s₁ s₂ hRe
  have out : ∀ X ∈ M, 1 ≤ ‖X‖ := P.2.2.2.1
  have t1 : 4*c₁*τ ≤ 1 := by
    have := (lt_div_iff₀ (by positivity)).mp hτ
    linarith
  have hμ : C₀*Λ^N*τ^2 ≤ c*(4*c₁*τ) := (height_le N hC₀ t0 sm.2).trans (by linarith)
  refine finiteCurvature_sheets (ι := Finset.Icc 1 (m+2)) (κ := Σ i : Finset.Ioo 0 (m+2), Fin (stackingHeightSourceCount n i))
    (u := fun k => u k) (D := fun k => stackCut a o p (m+2) (Real.sqrt τ) k (u k))
    (P := fun x => (D x.1 x.2).patch (Real.sqrt τ) (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)) ?_
    (fun k => stackCut_closed a o p _ _ (sets k k.2).loc.cont) (fun k => (sets k k.2).loc.cont.mono inter_subset_left) (fun x => ?_)
    (fun X hX => near fl hb (show 0 < 4*c₁*τ by positivity) t1 out sch (fun X hX => by linarith [low X hX]) hν hZ hw hη hμ X hX (smX X hX))
    fun k => end_piece hα hδ (by norm_num) (by norm_num) (stack_endSheet (sets k k.2) le_rfl (Real.sqrt_pos.mpr t0) hρ) (g k k.2)
  · change _ ∪ _ = _ ∪ _
    rw [iUnion_sigma]
  · exact (isCompact_range (V x.1 x.1.2 x.2).1.2.2.2.continuous).image (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)).continuous

end SteklovLean.Realization.Flux.EndDecay
