module

public import SteklovLean.Realization.Flux.EndCases
public import SteklovLean.Realization.Flux.EndRegular

@[expose] public section

/-!
# lem:ends, the minimal case, on the constructed surfaces

`doubling_ends_regular`, `genusZero_ends_regular`, `stacking_ends_regular`: if the graph of the height is minimal, all its ends are
regular ends of multiplicity one over one horizontal plane, with the growths of the pregluing. These are positive (`doubling_ends_graph`,
`stacking_ends_graph`), so the ends are catenoidal; the limiting planes are all horizontal, so the ends are parallel.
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

/-- The surface near its end and the field of the sheet there. -/
def endSheet (M : Set E3) (c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) : Prop :=
  ∃ (f : Plane → ℝ) (T₁ : ℝ), Real.artanh c ≤ T₁ ∧ 0 ≤ T₁ ∧ (∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x) ∧
    endClass 4 T₁ f ∧ ∀ x : Plane, T₁ ≤ x.1 → sheetIn M c u x

theorem endSheet.regular {α δ μ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c < 1) {M : Set E3}
    {u : HalfCylinder (Real.artanh c) → ℝ} (h : endSheet M c u) {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}
    (hν : unitNormalOn M ν) (hR : ∀ X ∈ M, 0 < R X) (src : sourceEq M β ν R w fun _ => 0) (g : graphicalEnd α δ μ c u β ν w) :
    regularEnd α δ μ c u β ν w := by
  obtain ⟨f,T₁,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact g.minimal hα hδ (flatEnd_of_source hc hc1 h₁ h₂ h₃ h₄ h₅ hν hR src)

theorem doubling_endSheet {U V : Type} [Fintype U] [Fintype V] {L : ℝ} (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → ∀ {τ : ℝ} {P : U ⊕ V → Set E3}, Real.sqrt τ ≤ 1/200000 →
      doublingSetting A τ d P → nearCentres A τ d →
      ∀ i, endSheet (doublingSurface A τ d P) (realizationCriticalParameter d) (doublingSheets τ d A i) := by
  filter_upwards [doubling_endClass (U := U) (V := V) 4 hL,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d cl hd hd1 A hm hp τ P hρ set N i
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn : 1/4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd hd1
  obtain ⟨h0,cl⟩ := cl A hp hm set.top
  have hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  refine ⟨fun x => sheetFactor τ i*StripJacobi.translated d A x,realizationCriticalHeight d+2+1+1,by linarith,by linarith,
    fun x hx => ?_,cl.const_mul _,fun x hx => ?_⟩
  · have h : Real.artanh (realizationCriticalParameter d) < x.1 := by linarith
    rw [doublingSheets_factor,cylinderPoint_eq h.le]
    exact congrArg _ (UpperStrip.native hd hd1 A hp x.1 x.2 h).symm
  · obtain ⟨n₁,n₂⟩ := set.end_nhds N hc.1 hc.2 hn hρ i (q := cylinderPoint (Real.artanh (realizationCriticalParameter d)) x) (by
      rw [cylinderPoint_eq (show Real.artanh (realizationCriticalParameter d) ≤ x.1 by linarith)]
      change _ ≤ x.1
      linarith)
    exact ⟨_,(sheet_closedEmbedding set.family i).isEmbedding,n₁,fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩),n₂⟩

theorem stack_endSheet {N : ℕ → ℕ} {ell k : ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p s : (i : ℕ) → Fin (N i) → ℝ} {g : ℕ → ℝ}
    {ρ ζ : ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (H : sheetSetting a o p ell ρ ζ (stackingSheetField ell N a s g) D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) :
    endSheet (stackSurface a o p ell ρ (stackingSheetField ell N a s g) D) (4/5) (stackingSheetField ell N a s g k) := by
  have a0 : 0 ≤ Real.artanh (4/5 : ℝ) := Real.artanh_nonneg (by norm_num)
  refine ⟨_,Real.artanh (4/5 : ℝ)+1+1,by linarith,by linarith,fun x hx => ?_,
    wall_endClass 4 (g k) (markAngle (ell := ell) (k := k) a) (markWeight s),fun x hx => ?_⟩
  · have h : Real.artanh (4/5 : ℝ) ≤ x.1 := by linarith
    have r : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) 1 := by
      refine ⟨h,fun j => ?_⟩
      have : 0 ≤ angleChord ((-markAngle a j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
      change 1 ≤ x.1-Real.artanh (4/5)+_
      linarith
    rw [cylinderPoint_eq h]
    exact sheet_wallField a s g one_pos r
  · obtain ⟨n₁,n₂⟩ := H.end_nhds hζ hρ hρ1 (q := cylinderPoint (Real.artanh (4/5)) x) (by
      rw [cylinderPoint_eq (show Real.artanh (4/5 : ℝ) ≤ x.1 by linarith)]
      change Real.artanh (4/5 : ℝ)+1 ≤ x.1
      linarith)
    exact ⟨_,H.embedding,n₁,fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,H.mem⟩,hY⟩),n₂⟩

/-- **lem:ends for the doublings with `γ ≥ 1`**, the minimal case: regular ends. -/
theorem doubling_ends_regular (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ℝ → ℝ) (α r K L δ : ℝ) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1)
    (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let l := realizationCriticalParameter d
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      let Λ := d⁻¹+|Real.log τ|
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → sourceEq M β ν R w (fun _ => 0) → ∀ (i : Fin 2) {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x))) →
        regularEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [doubling_ends_graph γ b χ α r K L δ hα hα1 hδ hδ1 N hC₀,set,win,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),
    doubling_endSheet (U := ZMod γ) (V := ZMod b) hL₁]
    with d ends set win sq sheet F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ ν hν η W β hW fl hη w hw src i w₀ B' T dw
  have g := (ends F hF z h a B gap P v hu hu1 s R hcase).2 hν hW fl hη hw i dw
  obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,-,-,sc,-⟩ := hcase
  obtain ⟨hv,-⟩ := win F hF z hz
  obtain ⟨hmass,hp,Nc,set⟩ := set F hF z hz
  exact (sheet A hmass hp (sq _ hv) (set h a hu hu1 hg hq hatt) Nc i).regular hα hδ hu hu1 hν (fun X hX => (sc.1 X hX).2) src g

/-- **lem:ends for the doublings of genus zero**, the minimal case: regular ends. -/
theorem genusZero_ends_regular (b : ℕ) [NeZero b] (χ : ℝ → ℝ) (α r K δ : ℝ) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1)
    (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a B v s R, genusZeroCase b χ α r K δ d a B v s R →
      let l := realizationCriticalParameter d
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
      let Q : Fin 0 ⊕ ZMod b → Set E3 := Sum.elim (fun k => Fin.elim0 k) fun j => range (D.patch a j)
      let M := doublingSurface A τ d Q
      let Λ := d⁻¹+|Real.log τ|
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → sourceEq M β ν R w (fun _ => 0) → ∀ (i : Fin 2) {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x))) →
        regularEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  filter_upwards [genusZero_ends_graph b χ α r K δ hα hα1 hδ hδ1 N hC₀,set,
    waist_eventually_small (genusZeroGamma_pos b) (by norm_num : (0:ℝ) < 1/200000),doubling_endSheet (U := Fin 0) (V := ZMod b) hL₁,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d ends set sq sheet hd hd1 a B v s R hcase l A τ D Q M Λ ν hν η W β hW fl hη w hw src i w₀ B' T dw
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have g := (ends a B v s R hcase).2 hν hW fl hη hw i dw
  obtain ⟨hf,hk,hD,emb,hq,hatt,-,sc,-⟩ := hcase
  obtain ⟨hmass,Nc,set⟩ := set
  exact (sheet A hmass (fun k => Fin.elim0 k) (sq _ le_rfl) (set a emb hq hatt) Nc i).regular hα hδ hc.1 hc.2 hν
    (fun X hX => (sc.1 X hX).2) src g

/-- **lem:ends for the stackings**, the minimal case: regular ends. -/
theorem stacking_ends_regular (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) {q C d A : ℝ} (A₁ r₀ β δ K : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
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
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
        auxiliaryFlow η Z b → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → sourceEq M b ν R w (fun _ => 0) → ∀ k ∈ Finset.Icc 1 (m+2), ∀ {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x))) →
        regularEnd α' δ' (stackGrowth α k) (4/5) (u k) b ν w := by
  intro n
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [stacking_ends_graph gamma B m v χ W A₁ r₀ β δ K hq hq1 hC hd hA hα hα1 hδ hδ1 N hC₀,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    hrt.eventually_le_const (show (0:ℝ) < 1/400 by norm_num),self_mem_nhdsWithin]
    with τ ends set hρ ht y E O sc R hcase α a s u o p D M Λ ν hν η Z b hZ fl hη w hw src k hk w₀ B' T' dw
  have t0 : 0 < τ := ht
  have g := (ends y E O sc R hcase).2 hν hZ fl hη hw k hk dw
  obtain ⟨⟨hY,sep,data⟩,V,T,-,-,sR⟩ := hcase
  exact (stack_endSheet (set v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1)
    (fun i hi j => (T i hi j).2) k hk) le_rfl (Real.sqrt_pos.mpr t0) hρ).regular hα hδ (by norm_num) (by norm_num) hν
    (fun X hX => (sR.1 X hX).2) src g

end SteklovLean.Realization.Flux.EndDecay
