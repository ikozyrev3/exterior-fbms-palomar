module

public import SteklovLean.Realization.Assembly.StackSource
public import SteklovLean.Realization.Embedding.EmbeddedTube
public import SteklovLean.Realization.Embedding.StackTube
public import SteklovLean.Realization.Flux.Pairing

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Properties of a constructed stacking, for arbitrary data

`stackCase` collects the data of one constructed stacking: the solution `y` of the finite problem, the middle graphs
`E`, the outer graphs `O`, the scale functions of the bridges and the scale function `R` of the surface. The theorems of this
file hold for all such data and all small `τ`, with constants chosen before `τ`:
* `stacking_case_geometry`: free boundary, lower bound of `R`, auxiliary normal graphs and the tube of `thm:tube`;
* `stacking_case_error`: the mean curvature exists and satisfies `prop:initialerror`.
They are used on one common surface, so no existence theorem is applied twice. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ScaledHolder
open SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Embedding SteklovLean.Realization.Flux
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {χ : ℝ → ℝ} {W : Plane → Plane}
  {q C d A A₁ r₀ β δ K : ℝ}

/-- The surface of the stacking with the data `y`, `E`, `O`. -/
def caseSurface (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) : Set E3 :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) α
  stackSurface a (stackMiddle a u) (stackMiddleSlope a u) (m+2) (Real.sqrt τ) u (stackBridge n m v q τ y W χ E O)

/-- The bound of the outer collars of all bridges, `halfOuterSize`. -/
def caseOuterSize (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle)
    (W : Plane → Plane) (q C₁ τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfOuterSize C₁ τ (E i j)
    (stackGap W (m+2) a (stackingPhysicalWaist n m v q τ y) α i j) (O i j)

/-- The middle graphs of all bridges have base points smaller than `κ` (`smallStackGraph`). -/
def caseSmall (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle)
    (W : Plane → Plane) (q d r₀ κ τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
  ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
    smallStackGraph κ d W (m+2) r₀ a s α (stackMiddle a u i j) (stackMiddleSlope a u i j) i j (E i j)

/-- The bound of `R` at the ends, `stackingScaleEnds`. -/
def caseScaleEnds (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle)
    (q δ K τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m) (R : E3 → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) α
  stackingScaleEnds a (stackMiddle a u) (stackMiddleSlope a u) (m+2) (Real.sqrt τ) δ K u R

/-- **The geometry of a constructed stacking**: free boundary, `R ≥ c₁ τ`, auxiliary normal graphs of height `c₀ τ`, and the
tube of radius `c τ` with all clauses of `thm:tube`. The constants do not depend on `τ` and on the data. -/
theorem stacking_case_geometry {δ₀ C₁ : ℝ} (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hC₁ : 0 < C₁) :
    ∃ c c₀ c₁ : ℝ, 0 < c ∧ 0 < c₀ ∧ 0 < c₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R,
      stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R → caseScaleEnds gamma B m v q δ K τ y R →
      caseOuterSize gamma B m v W q C₁ τ y E O →
      let S := caseSurface gamma B m v χ W q τ y E O
      freeBoundary S ∧ (∀ X ∈ S, c₁*τ ≤ R X) ∧ auxiliaryGraphs S τ c₀ ∧ embeddedTube S τ c := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨C₂,c₁,hC₂,hc₁,charts⟩ := stacking_data_charts n m (A₁ := A₁) (W := W) (δ₁ := δ) (C₀ := K) hq hq1 hC hd hA hr₀ hβ hβ1
    hδ hδ1 hc he hs hn hm
  obtain ⟨K₁,_,slope⟩ := stacking_data_slope n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hδ hδ1 hW hc he hs hn hm
  obtain ⟨c₀,hc₀,aux⟩ := stacking_data_auxiliary n m (A₁ := A₁) (δ₁ := δ) (C₀ := K) hq hq1
    hC hd hA hr₀ hβ hβ1 hδ hδ1 hW hc he hs hn hm
  obtain ⟨K₂,hK₂,tube⟩ := stacking_tube n m hc he hs hn hm hq hq1 hC hd hA hr₀ hβ hβ1 hC₁
  obtain ⟨c,hc',main⟩ := embedded_tube (K₁ := K₁) hC₂ hK₂ hc₀ hc₁
  refine ⟨c,c₀,c₁,hc',hc₀,hc₁,?_⟩
  filter_upwards [charts,slope,aux,tube,stacking_data_free n m (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm,
    self_mem_nhdsWithin,(eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds]
    with τ charts slope aux tube free ht ht1 y E O sc R hcase hends hsize S
  obtain ⟨⟨hY,sep,data⟩,V,T,P,h₁,h₂⟩ := hcase
  have low := charts v y hY sep data E O V T sc R h₁ h₂ hends
  have fr := free v y hY sep data E O V T
  obtain ⟨cl,_,_,ext,_,⟨ν,hν,_⟩,_⟩ := id P
  have ax : auxiliaryGraphs S τ c₀ := by
    intro η V' b fl sm
    exact aux v y hY sep data E O V T sc R h₁ h₂ hends (fun X hX => ext hX) fl sm
  exact ⟨fr,low.2,ax,main ht ht1.le cl ext low.1 low.2 (slope v y hY sep data E O V T sc R h₂ fun X hX => ext hX) fr ⟨ν,hν⟩
    (tube v y hY sep data _ E _ O (fun i hi j => ⟨(T i hi j).1.2.1,(V i hi j).1,(V i hi j).2.1,(T i hi j).2⟩) hsize) ax⟩

/-- The norm `stackNormLE` on the surface of the data `y`, `E`, `O`. -/
def caseNormLE (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ)
    (R : E3 → ℝ) (β κ δ' D : ℝ) (Q : E3 → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ y) α
  stackNormLE a (stackMiddle a u) (stackMiddleSlope a u) (m+2) (Real.sqrt τ) u (stackBridge n m v q τ y W χ E O) R β κ δ' D Q

/-- **prop:initialerror for a constructed stacking.** The mean curvature exists, and `Ω R² H` has norm at most
`C₁ τ²|log τ|⁶`. The proof is that of `stacking_initial_error` of the full development, for given data. -/
theorem stacking_case_error {δ' : ℝ} (hδ' : δ' < 1)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R,
      stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R → caseScaleEnds gamma B m v q δ K τ y R →
      let S := caseSurface gamma B m v χ W q τ y E O
      (∀ ν : E3 → E3, ∃ H : E3 → ℝ, ∀ X ∈ S, curvatureAt S (ν X) X (H X)) ∧
      ∀ (ν : E3 → E3) (H : E3 → ℝ), unitNormalOn S ν → (∀ X ∈ S, curvatureAt S (ν X) X (H X)) →
        caseNormLE gamma B m v χ W q τ y E O R β κ δ' (C₁*(τ^2*|Real.log τ|^6)) fun X => Ω X*R X^2*H X := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨S,ε,C₂,hS,⟨hε,hε1⟩,hC₂,bridges⟩ := stacking_bridges hc he hs hn hm (A := A) hr₀ hβ hβ1
  obtain ⟨C₃,hC₃,inner⟩ := stacking_inner hc he hs hn hm (A := A) hr₀ hβ hβ1
  obtain ⟨κ,C₁,hκ,hC₁,norm⟩ := stacking_norm n m (δ := δ') (C₀ := K) hq hq1 hC hd hA hβ hβ1 hδ' hδ hδ1 hS.le hε hε1
  refine ⟨κ,C₁*(C₂+C₃+|A₁|+1),hκ,by positivity,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [bridges,inner,norm,self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    stacking_curvature_exists n m (α := β) (S := S) (ε := ε) hq hq1 hC hd hA hS.le hε hε1,
    hrt.eventually_lt_const (show 0 < 2/5*r₀ by positivity)]
    with τ bridges inner norm ht hlog cur hρ4 y E O sc R hcase hRe
  change 0 < τ at ht
  obtain ⟨⟨hY,sep,data⟩,V,T,P,hsc,hR⟩ := hcase
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  let ρ := Real.sqrt τ
  refine ⟨?_,fun ν H hν hH => ?_⟩
  · refine cur v y hY sep data (fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
      (stackGap W (m+2) a s α i j) (O i j)) (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1)
      (fun i hi j => (T i hi j).2) (C₂*(τ^2*|Real.log τ|^2)) fun i hi j => ?_
    have in₁ := (T i hi j).1.2.1
    refine ⟨?_,in₁.2.2.2.1,bridges _ _ _ _ in₁ (O i j)⟩
    obtain ⟨⟨k,t,mg⟩,_⟩ := in₁
    exact heightsRegular_of (Real.sqrt_pos.mpr ht) (by linarith) (mg β hβ hβ1) (V i hi j).2.2
  have l1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have le : τ^2*|Real.log τ|^2 ≤ τ^2*|Real.log τ|^6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by norm_num)) (sq_nonneg _)
  have B0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
    (stackGap W (m+2) a s α i j) (O i j)
  have c₁ : C₂*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A₁]) B0
  have c₂ : C₃*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A₁]) B0
  have c₃ : A₁*(τ^2*|Real.log τ|^2) ≤ (C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A₁]) B0
  have res := norm v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1)
    (fun i hi j => (T i hi j).2) sc R hsc hR hRe ((C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2)) (by positivity)
    (fun i hi j => by
      obtain ⟨⟨_,in₁,out₁⟩,_⟩ := T i hi j
      have hv := (V i hi j).1
      have ap : 0 < s i j := in₁.2.1
      have er := bridgeError_mono ap hε (bridges _ _ _ _ in₁ (O i j)) c₁
      refine ⟨in₁.2.2.2.1,er,fun e he' => ?_⟩
      obtain ⟨g₁,s₁,b₁,e₁⟩ := inner _ _ _ _ in₁ (O i j) e he'
      obtain ⟨g₂,s₂,b₂,e₂⟩ := out₁ e he'
      exact (collar_rings hv he' rfl hε hε1 er ⟨g₁,s₁,ringBound_mono b₁ hρ0 c₂,e₁⟩
        ⟨g₂,s₂,ringBound_mono b₂ hρ0 c₃,fun x hx h => e₂ x hx h _ _ _ _⟩).2) ν H hν hH
  have fin : C₁*((C₂+C₃+|A₁|)*(τ^2*|Real.log τ|^2)+τ^2*|Real.log τ|^6) ≤
      C₁*(C₂+C₃+|A₁|+1)*(τ^2*|Real.log τ|^6) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have := mul_le_mul_of_nonneg_left le (show 0 ≤ C₂+C₃+|A₁| by positivity)
    linarith
  refine ⟨fun X hX => ?_,fun k hk x hx => ?_⟩
  · have hX' : X ∈ stackSurface a o p (m+2) ρ u D := by
      rcases hX with hX | hX
      · obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp hX
        exact .inl (mem_iUnion.mpr ⟨k,mem_image_of_mem _ hx.1⟩)
      · exact .inr hX
    exact (res.1 X hX).mono (hR.1 X hX').2 le_rfl fin
  · obtain ⟨m₁,m₂⟩ := res.2 k hk x hx
    exact ⟨m₁.trans fin,fun y hy h => (m₂ y hy h).trans (mul_le_mul_of_nonneg_right fin (by positivity))⟩


end SteklovLean.Realization.Assembly
