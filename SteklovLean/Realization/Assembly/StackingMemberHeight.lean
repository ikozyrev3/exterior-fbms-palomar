module

public import SteklovLean.Realization.Analytic.HeightReadsGraph
public import SteklovLean.Realization.Analytic.SolvedHeight
public import SteklovLean.Realization.Assembly.FamilyEnds
public import SteklovLean.Realization.Assembly.FamilySurface
public import SteklovLean.Realization.Assembly.StackingBalance
public import SteklovLean.Realization.Assembly.StackingConvergence
public import SteklovLean.Realization.Assembly.StackingCores
public import SteklovLean.Realization.Assembly.StackingHeights
public import SteklovLean.Realization.Assembly.StackingSharpHeight
public import SteklovLean.Realization.Assembly.StackingSourceRead

@[expose] public section

/-! # The height of one stacking

Let `(u, z)` be a small solution of the projected equation without jumps on a stacking of the family. Then there is a height `w` on the surface with the bounds of thm:existence whose source has the amplitudes `z` at the half bridges (`HasStackAmplitudes`), and if `z = 0`, the graph of `w` is minimal and `w` satisfies all
conditions of thm:existence (`minimalHeight`). -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_d441daa0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The two conclusions for one stacking and one solution with the coefficients `z`. -/
def SolvedStack (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (χ : ℝ → ℝ) (W : Pl → Pl) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Pl → ℝ) (R : E3 → ℝ)
    (flow : Phase × ℝ → Phase) (α' δ' S ε μ : ℝ) (K₀ : ℝ → ℝ) (z : StackBridge (stackingPhaseCountExcess gamma B) m → ℝ) : Prop :=
  HasStackAmplitudes gamma B m v χ W q τ y E O R α' δ' S ε μ z ∧
    (z = 0 → let n := stackingPhaseCountExcess gamma B
      let g := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) g
      ∃ (ν : E3 → E3) (w : E3 → ℝ), minimalHeight (caseSurface gamma B m v χ W q τ y E O) R (fun (k : Finset.Icc 1 (m+2)) x => outerSheet (4/5) (u k) (StackOuter.cylinderPoint (Real.artanh (4/5)) x)) α' δ' μ ν flow w ∧
        ∀ k ∈ Finset.Icc 1 (m+2), sheetHeights α' (markAngle (ell := m+2) (k := k) (stackingPhysicalAngle n m v y)) (sheetMap (u k)) w K₀ (Real.sqrt τ) μ)

/-- **The corrected surface of a solution on one stacking**: one unit normal `ν` and one height `w` of size `μ` with limits at the ends, read by the solution in the sense of `rd`; its curvature equation has a source `Q` which vanishes on the sheets outside the bridges and is `Ψ z` on the bridges. If `z = 0`, the graph is minimal. -/
def SolvedGraph (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (χ : ℝ → ℝ) (W : Pl → Pl) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Pl → ℝ) (R : E3 → ℝ)
    (flow : Phase × ℝ → Phase) (α' δ' S ε μ : ℝ) (z : StackBridge (stackingPhaseCountExcess gamma B) m → ℝ) (rd : (E3 → E3) → (E3 → ℝ) → Prop) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  let ρ := Real.sqrt τ
  let D := stackBridge n m v q τ y W χ E O
  let M := stackSurface a o p (m+2) ρ u D
  ∃ (ν : E3 → E3) (η : ℝ) (V : Set Phase) (w Q : E3 → ℝ), rd ν w ∧ unitNormalOn M ν ∧ normalPhases M V ∧ auxiliaryFlow η V flow ∧ ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η) ∧ μ < η / 2 ∧ heightOn M R μ w ∧
    (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, SteklovLean.Realization.Flux.EndDecay.endHeight α' δ' B' T w₀ (fun x => w (outerSheet (4/5) (u k) (StackOuter.cylinderPoint (Real.artanh (4/5)) x)))) ∧ sourceEq M flow ν R w Q ∧
    (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) ρ k (u k), Q (outerSheet (4/5) (u k) x) = 0) ∧
    (∀ e : StackBridge n m, SteklovLean.Realization.Flux.halfSource ν Q (D (e.1.val+1) e.2) ρ (stackFrame (a (e.1.val+1) e.2) (o (e.1.val+1) e.2) (p (e.1.val+1) e.2)) S (2*(s (e.1.val+1) e.2/ε)) (4*ρ) (z e)) ∧
    (z = 0 → sourceEq M flow ν R w fun _ => 0)

/-- **A height which is read by a solution, on a surface without full necks**: one unit normal, the source, its values on the bridges, and the minimality for `z = 0`. -/
theorem halfSurface_height {EH I : Type} [Fintype EH] [Fintype I] {SH : EH → ℝ} {hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {M : Set E3}
    {r : E3 → ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {G : SurfaceCharts Empty EH I T} {eF : Empty × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
    {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (pc : PiecesOn G (fun e => e.elim) SH R eF eH M) (cn : CutNormals G (fun e => e.elim) SH R eF eH) {εH : EH → ℝ} {σ : I → ℝ} (σ1 : ∀ i, |σ i| = 1) (eH1 : ∀ e, |εH e| = 1) (sg : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1)
    (pre : IsPreconnected M) (or : ∃ ν, unitNormalOn M ν) (sm : ∀ Y ∈ M, smoothAt M Y) (Rp : ∀ Y ∈ M, 0 < r Y)
    {x : BrokenHeights hF hH T hR α δ} {w : E3 → ℝ} {c μ : ℝ} (hw : IsHeightOf G M c (fun e => e.elim) εH σ x w) (hW : heightOn M r μ w) (hμ : μ < η)
    (eq : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (pos : ∀ i p, (T i).outside R p → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p)) {S ε ρ : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 16)
    {T' : EH → StackHalfBridge} {L : EH → E3 ≃ₗᵢ[ℝ] E3} {cores : Set E3} (nH : ∀ e, IsNeckCore r cores χ.χ ρ S (G.aH e) (fun v => 0 + G.qH e (G.YH e v)) (T' e) (L e))
    (lH : ∀ e, S ≤ SH e) (cc : G.closedCores = cores) (cl : IsClosed cores) :
    ∃ (ν : E3 → E3) (q : E3 → ℝ), unitNormalOn M ν ∧ normalPhases M V ∧ sourceEq M flow ν r w q ∧ (∀ Y, Y ∉ cores → q Y = 0) ∧
      (∀ e, SteklovLean.Realization.Flux.halfSource ν q (T' e) ρ (L e) S (2 * ((T' e).a / ε)) (4 * ρ) (x.1.2.2.2 e)) ∧ (x.1.2.2.2 = 0 → sourceEq M flow ν r w fun _ => 0) ∧ G.ReadsGraph M ν flow w x := by
  have ext := pc.exterior
  obtain ⟨_, hν₀⟩ := or
  obtain ⟨ν, hν, n1, n2, n3⟩ := pc.exists_normal hν₀ pre cn (σ := σ) (εF := fun e => e.elim) (εH := εH) σ1 (fun e => e.elim) eH1 (fun p => p.1.elim) sg
  have rg := hw.readsGraph pc pre fl hV hν (fun Y hY => (hW.bound Y hY).trans_lt hμ) σ1 (fun e => e.elim) eH1 n1 n2 n3
  have hG := height_graph_contDiffAt fl hflow hV ext hν hW hμ sm
  obtain ⟨qs, sq, hqs, h0s⟩ := exists_source (r := r) hG
  have nP : normalPhases M V := fun Y hY n _ n1 => hV Y n (ext Y hY) n1
  have r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0 := fun i p _ h => (pos i p h).ne'
  obtain ⟨off, a2⟩ := halfSources_of_reading rg hν ext hG hqs h0s eq r0 Rp hε nH lH cc cl
  refine ⟨ν, qs, hν, nP, sq, off, a2, fun zH Φ D' y c' c3 hy s hs hn => ?_, rg⟩
  rw [sq Φ D' y c' c3 hy s hs hn]
  exact rg.source_zero hν ext hG hqs eq (fun e => e.elim) (fun j => (nH j).waist ▸ (nH j).pos) r0 Rp h0s (funext fun e => e.elim) zH _ (chart_point c')


/-- The neck chart of a stacking is the core of the half bridge for `|σ| ≤ S - 1`, where `S` is the length of the neck. -/
theorem stackingHalfNeck_core (τ : ℝ) (χ ψ : ℝ → ℝ) (S a c : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℂ → ℝ) (outer : ℝ → Pl → ℝ) {x : Pl} (hx : |x.1| ≤ S - 1) : stackingHalfNeck τ χ ψ S a c B gap outer x = coreChart (halfBridgeOf χ a c B gap outer) x :=
  ite_eq_left hx

/-- **The necks of the stackings become long.** -/
theorem stacking_necks_long {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {β : ℝ} {P : StackingParameters (stackingPhaseCountExcess gamma B) m} (hP : P.Admissible) (S₀ : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v β P τ f y E O sc R → ∀ e : StackBridge (stackingPhaseCountExcess gamma B) m, 0 ≤ stackingCutLength |Real.log τ| (bridgeWeight v P.q τ y e) → S₀ ≤ stackingCutLength |Real.log τ| (bridgeWeight v P.q τ y e) := by
  obtain ⟨c, K, hc, hK, waist⟩ := stacking_waists (gamma := gamma) (B := B) (m := m) (v := v) (β := β) hP
  obtain ⟨⟨hq, hq1⟩, -, -, -, -, -, -, hCh, -, -, -⟩ := id hP
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [waist, stacking_cosh_cut (stackingPhaseCountExcess gamma B) m hq hq1 hCh, hrt.eventually_lt_const (show 0 < 5 / 2 / (K * Real.cosh S₀) by have := Real.cosh_pos S₀; positivity), self_mem_nhdsWithin] with τ waist cut small (ht : 0 < τ) f y E O sc R M e h0
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have w := (waist f y E O sc R M (e.1.val + 1) (Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩) e.2).2.2
  have k := cut v y (by rw [M.1]) M.2.2.1.1.1 e
  have c0 := Real.cosh_pos S₀
  rw [lt_div_iff₀ (by positivity)] at small
  have sq := Real.mul_self_sqrt ht.le
  by_contra hlt
  have lt : Real.cosh (stackingCutLength |Real.log τ| (bridgeWeight v P.q τ y e)) ≤ Real.cosh S₀ := by
    rw [Real.cosh_le_cosh, abs_of_nonneg h0]
    exact (not_le.mp hlt).le.trans (le_abs_self _)
  have a1 : stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ y (e.1.val + 1) e.2 * Real.cosh (stackingCutLength |Real.log τ| (bridgeWeight v P.q τ y e)) ≤ K * τ * Real.cosh S₀ :=
    mul_le_mul w lt (Real.cosh_pos _).le (by positivity)
  rw [k] at a1
  have a2 : K * τ * Real.cosh S₀ = Real.sqrt τ * (K * Real.cosh S₀) * Real.sqrt τ := by nth_rewrite 1 [← sq]; ring
  rw [a2] at a1
  have a3 := lt_of_mul_lt_mul_right (lt_of_le_of_lt a1 (mul_lt_mul_of_pos_right small hs)) hs.le
  linarith

/-- For necks of length at least `2` the closed cores of the charts of a stacking are the cores of the bridges. -/
theorem stacking_closedCores {n : ℕ → ℕ} {m : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (y : StackingNormalizedHeightInput n m) (q τ : ℝ) (χ ψ : ℝ → ℝ) (W : Pl → Pl)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Pl → ℝ) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) (κ G)
    (len : ∀ e : StackBridge n m, 2 ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) :
    let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
    let a := stackingPhysicalAngle n m v y
    let s := stackingPhysicalWaist n m v q τ y
    let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s h
    (stackingCharts hα hα1 hδ hδ1 v y q τ χ ψ V (fun i j => stackGap W (m + 2) a s h i j) O Z κ G).closedCores = stackCores a (stackMiddle a u) (stackMiddleSlope a u) (m + 2) (stackBridge n m v q τ y W χ V O) := by
  intro h a s u
  have core (e : StackBridge n m) (p : Pl) (hp : |p.1| ≤ 1) := stackingHalfNeck_core τ χ ψ (stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (s (e.1.val + 1) e.2) (stackGapSlope (m + 2) a s h (e.1.val + 1) e.2) (V (e.1.val + 1) e.2)
    (stackGap W (m + 2) a s h (e.1.val + 1) e.2) (O (e.1.val + 1) e.2) (x := p) (hp.trans (by linarith [len e]))
  ext Y
  constructor
  · rintro (⟨e, -⟩ | ⟨e, p, hp, hs, rfl⟩)
    · exact e.elim
    · exact ⟨e.1.val + 1, Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩, e.2, p, hs, hp, congrArg (fun X => 0 + stackFrame (a (e.1.val + 1) e.2) (stackMiddle a u (e.1.val + 1) e.2) (stackMiddleSlope a u (e.1.val + 1) e.2) X) (core e p hp)⟩
  · rintro ⟨i, hi, j, p, hs, hp, rfl⟩
    obtain ⟨i0, i1⟩ := Finset.mem_Ioo.mp hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact .inr ⟨⟨⟨k, by omega⟩, j⟩, p, hp, hs, (congrArg (fun X => 0 + stackFrame (a (k + 1) j) (stackMiddle a u (k + 1) j) (stackMiddleSlope a u (k + 1) j) X) (core ⟨⟨k, by omega⟩, j⟩ p hp)).symm⟩


/-- `SolvedStack` for every small global solution, for all charts of the collars and all radii of the sheets. -/
def stackMemberSolved (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (W : Pl → Pl) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (V : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Pl → ℝ) (R : E3 → ℝ) (flow : Phase × ℝ → Phase)
    (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (CZ C₁ ρ S ε μ : ℝ) (K₀ : ℝ → ℝ) (k : ℕ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
  ∀ (hR : 0 < stackingRadius |Real.log τ|) (hF : ∀ e : Empty, neckDNThreshold ≤ (e.elim : ℝ)) (hH : ∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient),
    IsStackingChartFamily v y q τ CZ V gap O Z →
    (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
      (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((Steklov.Realization.Analytic.endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
    ∀ κ G, let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ hδ1 v y τ i).toSheet (κ i) (G i)
      (∀ i, SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole (stackingRadius |Real.log τ|) (T i).tF) (κ i) (k * (1 + |Real.log (stackingRadius |Real.log τ|)|) ^ k)) →
      let c : SurfaceCharts Empty (StackBridge n m) (Fin (m + 2)) T := stackingCharts hα hα1 hδ hδ1 v y q τ χ.χ ψ V gap O Z κ G
      ∀ 𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ, (∀ i p, (T i).outside (stackingRadius |Real.log τ|) p → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p)) →
        ∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ → c.Projected flow hF hH hR δ χ hα1.le 𝔯 x → x ∈ c.globalHeights (T := T) (α := α) hF hH hR δ (noFullEnds _) (stackEnds n m) →
          SolvedStack gamma B m v χ.χ W q τ y V O R flow α δ S ε μ K₀ x.1.2.2.2 ∧
            SolvedGraph gamma B m v χ.χ W q τ y V O R flow α δ S ε μ x.1.2.2.2 fun ν w => c.ReadsGraph (caseSurface gamma B m v χ.χ W q τ y V O) ν flow w x

/-- **Heights of the solutions on the stackings.** `C₀` does not depend on `S`, `ε`, the threshold for `τ` does not depend on the force. -/
theorem stacking_member_height {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η) (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U)
    (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) {P : StackingParameters (stackingPhaseCountExcess gamma B) m} (hP : P.Admissible) (hχ : χ.χ = P.χ)
    {CZ C₁ : ℝ} (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ C₁) {Cs : ℝ} (hCs : 0 < Cs) (N k : ℕ) :
    ∃ (C₀ : ℝ) (K₀ : ℝ → ℝ), 0 < C₀ ∧ ∀ S ε : ℝ, (0 < ε ∧ ε ≤ 1 / 16) → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y V O sc R, StackingMember gamma B m v α P τ f y V O sc R →
      stackMemberSolved gamma B m v P.W P.q τ y V O R flow χ ψ hα hα1 hδ hδ1 CZ C₁ (Cs * |Real.log τ| ^ N * τ ^ 2) S ε (C₀ * |Real.log τ| ^ N * τ ^ 2) K₀ k := by
  obtain ⟨⟨hq, hq1⟩, -, ⟨hPδ, hPδ1⟩, hW, hr₀, hA, -, hCh, hd, ⟨p₁, p₂, p₃, p₄, p₅⟩, -⟩ := id hP
  obtain ⟨c₀, C, hm, hC, heights⟩ := stacking_heights gamma B m χ hψ h0 h1 hM hα hα1 hW (q := P.q) (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (r₀ := P.r₀) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA hr₀ hPδ hPδ1 hδ hδ1 CZ C₁ hCZ hC₁
  obtain ⟨m₁, hm₁, cuts⟩ := stacking_cutsControlled gamma B m χ hψ h0 h1 hM hα hα1 hW (q := P.q) (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (r₀ := P.r₀) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA hr₀ hδ hδ1 CZ C₁ hCZ hC₁
  obtain ⟨e₀, R₀, c, he₀, hR₀, hc, HC⟩ := globalCutConstants hm₁
  obtain ⟨e₁, R₁, e₂, R₂, K₀, c₁, c₂, HF, r1, HH, ct1, ct2, i1, i2, i3, i4, i5⟩ := HC
  refine ⟨C * (2 * Cs), fun r => sharpFactor r / C, by positivity, fun S ε hε => ?_⟩
  have pl : PolyLog fun τ => C * (2 * Cs) * |Real.log τ| ^ N := (PolyLog.const (by positivity)).mul (PolyLog.log.pow N)
  have rsm : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * (5 / 2 * Real.sqrt t) * (k * (1 + |Real.log (5 / 2 * Real.sqrt t)|) ^ k) ≤ 1 := by
    have t0 : Tendsto (fun t : ℝ => 5 / 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)⟩
      have c : Continuous fun t : ℝ => 5 / 2 * Real.sqrt t := by fun_prop
      have := c.tendsto 0
      rw [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact t0.eventually (radius_log_small k k)
  filter_upwards [heights k v, cuts e₀ R₀ he₀ hR₀, stacking_piecesOn gamma B m χ hψ h0 h1 hM hα hα1 hW (q := P.q) (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (r₀ := P.r₀) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA hr₀ hδ hδ1 CZ C₁ hCZ hC₁ v,
    SteklovLean.Realization.Flux.stacking_smooth_all gamma B m v p₁ p₂ p₃ p₄ p₅ P.W P.A₁ P.δ P.K hq hq1.le hCh hd hA hr₀ hα hα1, stacking_cores gamma B m v P.χ P.W P.A₁ α P.δ P.K hq hq1.le hCh hd hA hr₀,
    stacking_necks_long (v := v) (β := α) hP (max 2 (S + 1)), pl.small (show 0 < η / 4 by positivity), PolyLog.log.small one_pos, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos), log_large, rsm, stacking_charted (v := v) (α := (α : ℝ)) hP]
    with τ heights cuts pieces smooth core long small _ (ht : 0 < τ) (ht1 : τ < 1) hl rsm charted f y V O sc R X
  obtain ⟨hy, -, case, scEnds, -, -⟩ := id X
  have hy1 : y.1 = 1 / |Real.log τ| := by rw [hy]
  have case' : stackCase gamma B m v χ.χ P.W P.q P.C P.d P.A P.A₁ P.r₀ α P.δ P.K τ y V O sc R := by rw [hχ]; exact case
  have L0 : 0 < |Real.log τ| := by linarith
  -- the size of the height
  let b := 2 * Cs * |Real.log τ| ^ N * τ ^ 2
  have hB : Cs * |Real.log τ| ^ N * τ ^ 2 < b := by
    have : 0 < Cs * |Real.log τ| ^ N * τ ^ 2 := by positivity
    simp only [b]; linarith
  have eB : C * b = C * (2 * Cs) * |Real.log τ| ^ N * τ ^ 2 := by simp only [b]; ring
  have small' : C * (2 * Cs) * |Real.log τ| ^ N * τ ^ 2 < η / 2 := by
    calc C * (2 * Cs) * |Real.log τ| ^ N * τ ^ 2 = (C * (2 * Cs) * |Real.log τ| ^ N * τ) * τ := by ring
      _ ≤ η / 4 * 1 := mul_le_mul small ht1.le ht.le (by positivity)
      _ < η / 2 := by linarith
  unfold stackMemberSolved
  intro n h gap hR hF hH Z zc zp κ G T rad ch 𝔯 pos x nx eq gl
  have ab := fun i => (rad i).above
  have ext : ∀ Y ∈ caseSurface gamma B m v χ.χ P.W P.q τ y V O, 1 ≤ ‖Y‖ := fun Y hY => case'.2.2.2.1.2.2.2.1 hY
  have cut := cuts v y V O sc R hy1 case' hH ext Z zc zp κ G ab
  have pc := pieces y V O sc R hy1 case' hH Z zc zp κ G ab
  obtain ⟨w, hw, hwB⟩ := heights y V O sc R hy1 case' scEnds hR hF hH Z zc zp κ G rad x gl
  have hW := hwB b (nx.trans_lt hB)
  rw [eB] at hW
  have len (e) := long f y V O sc R X e (neckDN_pos (hH e)).le
  obtain ⟨clC, coH, coS⟩ := core y V O sc R case
  rw [← hχ] at clC coH coS
  have s1 (i : Fin (m + 2)) : |stackSign i| = 1 := by simp [stackSign]
  have e1 (e : StackBridge n m) : |(-(-1 : ℝ) ^ e.1.val)| = 1 := by simp
  have hi (e : StackBridge n m) : e.1.val + 1 ∈ Finset.Ioo 0 (m + 2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, by omega⟩
  obtain ⟨ν, qs, hν, nP, sq, off, src, zero, rg⟩ := halfSurface_height (S := S) (ρ := Real.sqrt τ) fl hflow hU pc (cutNormals_of_placed HF HH i1 i3 i2 i4 cut.placed) (σ := stackSign) (εH := fun e => -(-1 : ℝ) ^ e.1.val) s1 e1 stacking_signs
    case'.2.2.2.1.2.1.isConnected.isPreconnected (case'.2.2.2.1.2.2.2.2.2.1.imp fun _ h => h.1) (by rw [hχ]; exact smooth y V O sc R case) (fun Y hY => (case'.2.2.2.2.2.1 Y hY).2) hw hW (by linarith) eq pos hε
    (fun e => ⟨rfl, rfl, (coH _ (hi e) e.2).1, unitCross_stackFrame _ _ _, fun p hp => congrArg (fun X => 0 + stackFrame _ _ _ X) (stackingHalfNeck_core _ _ _ _ _ _ _ _ _ (by have := (le_max_right _ _).trans (len e); linarith)), (coH _ (hi e) e.2).2.1, (coH _ (hi e) e.2).2.2⟩)
    (fun e => by have := (le_max_right _ _).trans (len e); linarith) (stacking_closedCores hα hα1 hδ hδ1 v y P.q τ χ.χ ψ P.W V O Z κ G fun e => (le_max_left _ _).trans (len e)) clC
  have ends (j : ℕ) (hj : j ∈ Finset.Icc 1 (m + 2)) : ∃ w₀ B' T', SteklovLean.Realization.Flux.EndDecay.endHeight α δ B' T' w₀ (fun x => w (outerSheet (4/5) (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) h j) (StackOuter.cylinderPoint (Real.artanh (4/5)) x))) := by
    obtain ⟨j0, j1⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨S₁, hS₁⟩ := stacking_end hα hα1 hδ hδ1 v y P.q τ χ.χ ψ V gap O Z κ G ⟨i, by omega⟩
    obtain ⟨S₀, e⟩ := IsHeightOf.onEnd (hF := hF) (hH := hH) (hR := hR) (α := α) (δ := δ) hα ch ⟨i, by omega⟩ hS₁
    obtain ⟨w₀, -, k⟩ := e hw (s1 _) (nx.trans_lt hB) (lt_add_one S₀)
    exact ⟨w₀, _, _, k⟩
  have sharp (j : ℕ) (hj : j ∈ Finset.Icc 1 (m + 2)) : sheetHeights α (markAngle (ell := m + 2) (k := j) (stackingPhysicalAngle n m v y)) (sheetMap (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) h j)) w (fun r => sharpFactor r / C)
      (Real.sqrt τ) (C * (2 * Cs) * |Real.log τ| ^ N * τ ^ 2) := by
    obtain ⟨j0, j1⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
    have ch := charted _ _ _ _ _ _ X (i + 1) hj
    rw [← hχ] at ch
    have key := stacking_sheetHeights hα hα1 hδ hδ1 v y ht ht1 χ.χ ψ V gap O Z κ G hR (fun e => (zp e).1) (by rw [hRe]; exact rsm) rad hw hW (nx.trans_lt hB) ⟨i, by omega⟩ (s1 _)
      fun r hr p hp => ch p (region_sheet (Real.sqrt_pos.mpr ht) hr hp)
    intro r r1 r2
    have k := key r r1 r2
    have e : sharpFactor r * b = sharpFactor r / C * (C * (2 * Cs) * |Real.log τ| ^ N * τ ^ 2) := by rw [← eB]; field_simp
    rwa [e] at k
  refine ⟨?_, ⟨ν, η, U, w, qs, rg, hν, nP, fl, hflow, by linarith, hW, ends, sq, fun j hj p hp => off _ (coS j hj p hp), src, zero⟩⟩
  exact ⟨⟨ν, η, U, flow, w, qs, hν, nP, fl, hflow, by linarith, hW, ends, sq, fun j hj p hp => off _ (coS j hj p hp), src⟩, fun zH => ⟨ν, w, ⟨hW, fun j => ends j.1 j.2, hν, ⟨η, U, fl, hflow, nP, small'⟩, zero zH⟩, sharp⟩⟩


end SteklovLean.Realization.Assembly
