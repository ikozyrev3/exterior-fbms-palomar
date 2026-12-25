module

public import SteklovLean.Realization.Analytic.AmplitudesOfHeight
public import SteklovLean.Realization.Analytic.DoublingBalance
public import SteklovLean.Realization.Analytic.DoublingNeckLength
public import SteklovLean.Realization.Analytic.GluedNeckOperators
public import SteklovLean.Realization.Analytic.HeightReadsGraph
public import SteklovLean.Realization.Analytic.SolvedHeight
public import SteklovLean.Realization.Assembly.DoublingHeights
public import SteklovLean.Realization.Assembly.DoublingOperator
public import SteklovLean.Realization.Assembly.FamilyEnds
public import SteklovLean.Realization.Assembly.FamilySurface
public import SteklovLean.Realization.Assembly.GlobalSolution

@[expose] public section

/-! **The height of one doubling.** `γ, b ≥ 1`. Let `(u, z)` be a small solution of the projected equation without jumps on a doubling `X` of the family. Then there is a height `w` on the surface with the bounds of thm:existence whose source has the amplitudes `z` at the bridges (`HasAmplitudes`),
and if `z = 0`, then the graph of `w` is minimal and `w` satisfies all conditions of thm:existence (`minimalHeight`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Holder Neck Interface Jets Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Assembly SteklovLean.Realization.Flux
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
open Steklov.Realization.Nonlinear Holder Neck Interface Jets
open SteklovLean.Realization.Flux SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_5cfbd543_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The bound of the heights in thm:existence. -/
def heightSize (γ b : ℕ) [NeZero γ] [NeZero b] (C₀ : ℝ) (N : ℕ) (d : ℝ) : ℝ := C₀ * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2

/-- The two conclusions for one doubling and one solution with the coefficients `zF`, `zH`. -/
def SolvedMember {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (flow : Phase × ℝ → Phase) (χ : ℝ → ℝ) (α δ S ε S' ε' μ : ℝ) (zF : Fin γ → ℝ × ℝ) (zH : Fin b → ℝ) : Prop :=
  HasAmplitudes X χ α S ε S' ε' μ (fun i => zF ((residueEquiv γ).symm i)) (fun j => zH ((residueEquiv b).symm j)) ∧
    (zF = 0 → zH = 0 → ∃ (ν : E3 → E3) (w : E3 → ℝ), minimalHeight (X.surface χ α) X.R (fun (i : Fin 2) x => outerSheet (realizationCriticalParameter d) (doublingSheets (referenceWaist γ b d) d X.A i) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)) α δ μ ν flow w)

/-- The graph of the broken height `x` over the full neck `j`. -/
def SurfaceCharts.neckGraphF {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ}
    (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (x : BrokenHeights hF hH T hR α δ) (j : EF) : Pl → E3 := auxiliaryChartGraph flow (G.placedF j) (chartNormal (G.placedF j)) (heightJet (neckDN_pos (hF j)).le (x.1.1 j) 0)
/-- The graph of the broken height `x` over the half neck `j`. -/
def SurfaceCharts.neckGraphH {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ}
    (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (x : BrokenHeights hF hH T hR α δ) (j : EH) : Pl → E3 := auxiliaryChartGraph flow (G.placedH j) (chartNormal (G.placedH j)) (heightJet (neckDN_pos (hH j)).le (x.1.2.2.1 j).val 0)

/-- **The height `w` of a small solution and its graphs over the bridges**: `w` has the bound `μ` and the property `rd` (below: the graph of `w` is read by the solution in all charts, `ReadsGraph`), its source `q` vanishes on the tails of all bridges, and over the cores the graph of `w` is the chart graph `gF`, `gH` of the solution. -/
def GraphMember {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (flow : Phase × ℝ → Phase) (χ : ℝ → ℝ) (α S ε S' ε' μ : ℝ) (rd : (E3 → E3) → (E3 → ℝ) → Prop) (gF : Fin γ → Pl → E3) (gH : Fin b → Pl → E3) : Prop :=
  ∃ (ν : E3 → E3) (η : ℝ) (V : Set Phase) (w q : E3 → ℝ), unitNormalOn (X.surface χ α) ν ∧ normalPhases (X.surface χ α) V ∧ auxiliaryFlow η V flow ∧ ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η) ∧ μ < η ∧
    heightOn (X.surface χ α) X.R μ w ∧ rd ν w ∧ sourceEq (X.surface χ α) flow ν X.R w q ∧
    (∀ j, let T := fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ
      let E := fun y : Pl => centrePoint X.A (.inl (residue γ j)) + fullAxesAt X.A X.hu X.hu1 (residue γ j) (T.core y)
      (∀ s, s = 1 ∨ s = -1 → ∀ x ∈ ring (2 * (T.a / ε)) (4 * Real.sqrt (referenceWaist γ b d)), q (centrePoint X.A (.inl (residue γ j)) + fullAxesAt X.A X.hu X.hu1 (residue γ j) (flatGraph (T.f s) x)) = 0) ∧
        ∀ p : Pl, |p.1| < S → graphOver flow ν w ∘ E =ᶠ[𝓝 p] gF j) ∧
    ∀ j, let T := (X.D χ α).chartBridge X.a (residue b j)
      let L := halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j))
      (∀ s, s = 1 ∨ s = -1 → ∀ x ∈ halfPlane ∩ ring (2 * (T.a / ε')) (4 * Real.sqrt (referenceWaist γ b d)), q (0 + L (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x)) = 0) ∧
        ∀ p : Pl, |p.1| < S' → |p.2| < Real.pi / 2 → graphOver flow ν w ∘ (fun y => 0 + L (coreChart T y)) =ᶠ[𝓝 p] gH j

/-- **One doubling, for abstract charts.** The hypotheses on the charts are proved for the doublings of the family in `doubling_member_height`. -/
theorem solvedMember_of_height {γ b : ℕ} [NeZero γ] [NeZero b] {r₀ d : ℝ} {X : SteklovLean.Realization.Assembly.DoublingData γ b r₀ d} {χ : ForceProfileCutoff} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} (hα : 0 < (α : ℝ)) {δ : ℝ} {T : Bool → ReferenceSheet} {R : ℝ} {hR : 0 < R}
    {SF : Fin γ → ℝ} {SH : Fin b → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {eF : Fin γ × Bool ≃ Σ i, Fin (T i).γ} {eH : Fin b × Bool ≃ Σ i, Fin (T i).β} {G : SurfaceCharts (Fin γ) (Fin b) Bool T} {𝔯 : ∀ s, FilledCylinder (filledDoublingA (T s).d) → ℝ}
    {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (pc : PiecesOn G SF SH R eF eH (X.surface χ.χ α)) (cn : CutNormals G SF SH R eF eH) (sgF : ∀ p : Fin γ × Bool, endSign (eF p).1 * endSign p.2 = 1) (sgH : ∀ p : Fin b × Bool, endSign (eH p).1 * endSign p.2 = 1)
    (pre : IsPreconnected (X.surface χ.χ α)) (or : ∃ ν, unitNormalOn (X.surface χ.χ α) ν) (sm : ∀ Y ∈ X.surface χ.χ α, smoothAt (X.surface χ.χ α) Y) (Rp : ∀ Y ∈ X.surface χ.χ α, 0 < X.R Y)
    {x : BrokenHeights hF hH T hR α δ} {w : E3 → ℝ} {m μ B : ℝ} (hw : IsHeightOf G (X.surface χ.χ α) m (fun _ => 1) (fun _ => 1) endSign x w) (hW : heightOn (X.surface χ.χ α) X.R μ w) (nx : ‖x‖ < B) (hμ : μ < η / 2) (hη : 0 < η)
    (eq : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (pos : ∀ s p, (T s).outside R p → 0 < 𝔯 s (sheetJetPoint (filledDoublingA (T s).d) p)) {S S' ε ε' : ℝ} (hε : 0 < ε ∧ ε ≤ 1 / 16) (hε' : 0 < ε' ∧ ε' ≤ 1 / 16)
    (nF : ∀ j, G.aF j = (fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ).a ∧ ∀ v : Pl, |v.1| < S →
      G.pF j + G.qF j (G.YF j v) = centrePoint X.A (.inl (residue γ j)) + fullAxesAt X.A X.hu X.hu1 (residue γ j) ((fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ).core v))
    (nH : ∀ j, G.aH j = ((X.D χ.χ α).chartBridge X.a (residue b j)).a ∧ ∀ v : Pl, |v.1| < S' →
      0 + G.qH j (G.YH j v) = 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j)) (coreChart ((X.D χ.χ α).chartBridge X.a (residue b j)) v))
    (lF : ∀ j, S ≤ SF j) (lH : ∀ j, S' ≤ SH j) (cc : G.closedCores = bridgeCores X χ.χ α) (cl : IsClosed (bridgeCores X χ.χ α))
    (cF : ∀ i, let T := fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ.χ
      0 < T.a ∧ (∀ y : Pl, |y.1| ≤ 1 → X.R (centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (T.core y)) = T.a * Real.cosh y.1) ∧
        ∀ (s : ℝ) (x : Pl), |s| = 1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) → centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (flatGraph (T.f s) x) ∉ bridgeCores X χ.χ α)
    (cH : ∀ j, let T := (X.D χ.χ α).chartBridge X.a j
      0 < T.a ∧ (∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → X.R (0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (coreChart T y)) = T.a * Real.cosh y.1) ∧
        ∀ (s : ℝ) (x : Pl), |s| = 1 → 0 ≤ x.1 → T.a * (Real.cosh 1 + 1) < flatRadius x → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) →
          0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x) ∉ bridgeCores X χ.χ α)
    (ends : ∀ s : Bool, ∃ S₁ : ℝ, ∀ q : ℝ × ℝ, S₁ ≤ q.1 → G.X s q = outerSheet (realizationCriticalParameter d) (doublingSheets (referenceWaist γ b d) d X.A (sideSheet (endSign s))) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) q)) :
    SolvedMember X flow χ.χ α δ S ε S' ε' μ x.1.2.1 x.1.2.2.2 ∧
      GraphMember X flow χ.χ α S ε S' ε' μ (fun ν w => G.ReadsGraph (X.surface χ.χ α) ν flow w x) (G.neckGraphF flow x) (G.neckGraphH flow x) := by
  have ext := pc.exterior
  obtain ⟨_, hν₀⟩ := or
  obtain ⟨ν, hν, n1, n2, n3⟩ := pc.exists_normal hν₀ pre cn (σ := endSign) (εF := fun _ => 1) (εH := fun _ => 1) endSign_unit (fun _ => abs_one) (fun _ => abs_one) sgF sgH
  have lt : μ < η := by linarith
  have rg := hw.readsGraph pc pre fl hV hν (fun Y hY => (hW.bound Y hY).trans_lt lt) endSign_unit (fun _ => abs_one) (fun _ => abs_one) n1 n2 n3
  have hG := height_graph_contDiffAt fl hflow hV ext hν hW lt sm
  obtain ⟨qs, sq, hqs, h0s⟩ := exists_source (r := X.R) hG
  have nP : normalPhases (X.surface χ.χ α) V := fun Y hY n _ n1 => hV Y n (ext Y hY) n1
  have r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0 := fun i p _ h => (pos i p h).ne'
  obtain ⟨a1, a2⟩ := amplitudes_of_reading (S := S) (S' := S') rg hν ext hG hqs h0s eq r0 Rp hε hε' nF nH lF lH cc cl cF cH
  refine ⟨⟨?_, fun zF zH => ⟨ν, w, ?_⟩⟩, ν, η, V, w, qs, hν, nP, fl, hflow, lt, hW, rg, sq, fun j => ⟨(a1 j).2, fun p hp => ?_⟩, fun j => ⟨(a2 j).2, fun p hp hφ => ?_⟩⟩
  · refine ⟨ν, η, V, flow, w, qs, hν, nP, fl, hflow, lt, hW, sq, fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, rfl⟩ := (residueEquiv γ).surjective i
      have k := a1 j
      simp only [Equiv.symm_apply_apply]
      exact k
    · obtain ⟨i, rfl⟩ := (residueEquiv b).surjective j
      have k := a2 i
      simp only [Equiv.symm_apply_apply]
      exact k
  · refine ⟨hW, fun i => ?_, hν, ⟨η, V, fl, hflow, nP, hμ⟩, ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s : Bool, i = sideSheet (endSign s) := by
        fin_cases i
        · exact ⟨false, by simp [sideSheet, endSign]⟩
        · exact ⟨true, by simp [sideSheet, endSign, not_lt.mpr (zero_le_one' ℝ)]⟩
      obtain ⟨S₁, hS₁⟩ := ends s
      obtain ⟨S₀, e⟩ := IsHeightOf.onEnd (hF := hF) (hH := hH) (hR := hR) (α := α) (δ := δ) hα G s hS₁
      obtain ⟨w₀, -, k⟩ := e hw (endSign_unit s) nx (lt_add_one S₀)
      exact ⟨w₀, _, _, k⟩
    · intro Φ D' y c' c3 hy s hs hn
      rw [sq Φ D' y c' c3 hy s hs hn]
      exact rg.source_zero hν ext hG hqs eq (fun j => (nF j).1 ▸ (cF _).1) (fun j => (nH j).1 ▸ (cH _).1) r0 Rp h0s zF zH _ (chart_point c')
  · have o : ∀ᶠ v : Pl in 𝓝 p, |v.1| < S := (isOpen_lt (f := fun v : Pl => |v.1|) (by fun_prop) continuous_const).mem_nhds hp
    refine EventuallyEq.trans ?_ (rg.full j p (hp.trans_le (lF j))).2
    exact o.mono fun v hv => congrArg (graphOver flow ν w) ((nF j).2 v hv).symm
  · have o : ∀ᶠ v : Pl in 𝓝 p, |v.1| < S' := (isOpen_lt (f := fun v : Pl => |v.1|) (by fun_prop) continuous_const).mem_nhds hp
    refine EventuallyEq.trans ?_ (rg.half j p (hp.trans_le (lH j)) hφ).2
    exact o.mono fun v hv => congrArg (graphOver flow ν w) ((nH j).2 v hv).symm

/-- `SolvedMember` and `GraphMember` for every small solution without jumps, for all charts of the collars and all radii. -/
def doublingMemberSolved {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (F : IndependentDoublingForces γ b) (flow : Phase × ℝ → Phase) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (δ CZ ρ S ε S' ε' μ : ℝ) (k : ℕ) : Prop :=
  ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
  let τ := referenceWaist γ b d
  let q := normalizedData (branchRadius γ b) hd F τ
  ∀ (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)) (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
    (∀ s j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign s) CZ (ZF s j)) →
    (∀ s j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign s) CZ (ZH s j)) →
    (∀ s, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
      (doublingOuter d τ X.A (sideSheet (endSign s))) (Sum.elim (ZF s) (ZH s))) →
    ∀ κ G, let T : Bool → ReferenceSheet := fun s => (matchedSheets hd hd1 F X.z s).toSheet (κ s) (G s)
      (∀ s, SheetHeightRadii (sheetTau (T s).tF) (mixAngle (T s).θF (T s).θH) (sheetHole q.R (T s).tF) (κ s) (k * (1 + |Real.log q.R|) ^ k)) →
      let c : SurfaceCharts (Fin γ) (Fin b) Bool T := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G
      ∀ (c0 : ℝ) (𝔯 : ∀ s, FilledCylinder (filledDoublingA (T s).d) → ℝ) (h𝔯 : ∀ s, ∀ p ∈ sheetClosedDomain (sheetTau (T s).tF) (mixAngle (T s).θF (T s).θH) (sheetHole q.R (T s).tF), 0 ≤ 𝔯 s p),
        (∀ s p, (T s).outside q.R p → 0 < 𝔯 s (sheetJetPoint (filledDoublingA (T s).d) p)) → ∀ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1 c →
          ∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ → c.Projected flow hF hH hR δ χ hα1 𝔯 x → (∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 (fun e => q.len (.inl e)) (fun e => q.len (.inr e)), D.IsGluedImage (doublingEquiv γ) (doublingEquiv b) χ hα1 x y ∧ y.2.2 = 0) →
            SolvedMember X flow χ.χ α δ S ε S' ε' μ x.1.2.1 x.1.2.2.2 ∧
              GraphMember X flow χ.χ α S ε S' ε' μ (fun ν w => c.ReadsGraph (X.surface χ.χ α) ν flow w x) (c.neckGraphF flow x) (c.neckGraphH flow x)

/-- **Heights of the solutions on the doublings.** -/
theorem doubling_member_height {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (CZ : ℝ) {Cs : ℝ} (hCs : 0 < Cs) (N k : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S ε S' ε' : ℝ, (0 < ε ∧ ε ≤ 1 / 16) → (0 < ε' ∧ ε' ≤ 1 / 16) → ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : SteklovLean.Realization.Assembly.DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      doublingMemberSolved X F flow χ ψ hα1.le δ CZ (Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2) S ε S' ε' (heightSize γ b C₀ N d) k := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have hχ : profile χ.χ := profile_cutoff χ
  obtain ⟨m, C, hm, hC, heights⟩ := doubling_heights γ b χ hψ h0 h1 hM hα hα1 hP hδ.le hδ1.le CZ
  obtain ⟨m₁, hm₁, cuts⟩ := doubling_cutsControlled γ b χ hψ h0 h1 hM hα hα1 hP CZ
  obtain ⟨e₀, R₀, c, he₀, hR₀, hc, H⟩ := globalCutConstants hm₁
  obtain ⟨e₁, R₁, e₂, R₂, K₀, c₁, c₂, HF, r1, HH, ct1, ct2, i1, i2, i3, i4, i5⟩ := H
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨C * (2 * Cs), by positivity, fun S ε S' ε' hε hε' => ?_⟩
  obtain ⟨hr, hK, hL, ⟨hδ₀, -⟩, -⟩ := id hP
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := id hχ
  filter_upwards [heights k, cuts e₀ R₀ he₀ hR₀, doubling_piecesOn γ b χ hψ h0 h1 hM hα hα1 hP CZ, doubling_smooth_all γ b p₁ p₂ p₃ p₄ p₅ hr hK hL hδ₀ hα hα1, doubling_core_scale γ b hχ hα hα1 hP, doubling_cores_closed γ b hχ hα hα1 hP,
    doubling_necks_long γ b (max 2 (max (S + 1) (S' + 1))), win, waist_eventually_small gp one_pos, StackOuter.waist_power gp (show 0 < min (η / 2) (c * (5 / 2)) / Cs by positivity) N 0,
    doubling_small gp (show 0 < η / 4 / (C * (2 * Cs)) by positivity) N, self_mem_nhdsWithin] with d heights cuts pieces smooth core closed long win sm1 sm2 sm3 (d0 : 0 < d) F hF X hX
  have hv := (win F hF X.z hX.2.1.1).1
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  have ht1 : referenceWaist γ b d ≤ 1 := by
    have a := sm1 _ hv
    have a2 := Real.mul_self_sqrt ht.le
    have a3 := Real.sqrt_nonneg (referenceWaist γ b d)
    change Real.sqrt (referenceWaist γ b d) ≤ 1 at a
    nlinarith
  have hΛ : |Real.log (referenceWaist γ b d)| ≤ d⁻¹ + |Real.log (referenceWaist γ b d)| := by have := inv_pos.mpr d0; linarith
  have hΛ0 : 0 < d⁻¹ + |Real.log (referenceWaist γ b d)| := by have := inv_pos.mpr d0; have := abs_nonneg (Real.log (referenceWaist γ b d)); linarith
  have s2 : Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ^ N ≤ min (η / 2) (c * (5 / 2)) / Cs := by
    have := sm2 _ hv
    simp only [pow_zero, mul_one] at this
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΛ _) (Real.sqrt_nonneg _)) this
  obtain ⟨q1, q2⟩ := radius_small hCs ht (abs_nonneg _) (sm1 _ hv) s2 hη
  -- the size of the height
  let B := 2 * Cs * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2
  have hB : Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2 < B := by
    have a : Cs * |Real.log (referenceWaist γ b d)| ^ N * referenceWaist γ b d ^ 2 ≤ Cs * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2 := by gcongr
    have a2 : 0 < Cs * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ^ 2 := by positivity
    change _ < 2 * Cs * _ * _
    linarith
  have eB : C * B = heightSize γ b (C * (2 * Cs)) N d := by simp only [B, heightSize]; ring
  have small : heightSize γ b (C * (2 * Cs)) N d < η / 2 := by
    have a : (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d ≤ η / 4 / (C * (2 * Cs)) := (sm3 _ hv).2
    rw [le_div_iff₀ (by positivity)] at a
    have a2 : heightSize γ b (C * (2 * Cs)) N d = ((d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ N * referenceWaist γ b d * (C * (2 * Cs))) * referenceWaist γ b d := by simp only [heightSize]; ring
    rw [a2]
    calc _ ≤ η / 4 * 1 := mul_le_mul a ht1 ht.le (by positivity)
      _ < _ := by linarith
  intro hd hd1 τ q hR lF lH ZF ZH yF yH cp κ G T rad ch c0 𝔯 h𝔯 pos D rd x nx eq jz
  obtain ⟨y, im, j0⟩ := jz
  have ab := fun s => (rad s).above
  have l1 := fun s => (rad s).le_one
  have cut := cuts F hF X hX hd hd1 lF lH ZF ZH yF yH cp κ G ab l1
  have pc := pieces F hF X hX hd hd1 lF lH ZF ZH yF yH cp κ G ab l1
  have gl := (projected_global HF r1 HH ct1 ct2 i1 i2 i3 i4 fl hflow hV rd hα cut im j0 eq pos (nx.trans_lt q1) (nx.trans (q2.trans (mul_le_mul_of_nonneg_right i5 hR.le)))).1
  obtain ⟨w, hw, hwB⟩ := heights F hF X hX hd hd1 hR lF lH ZF ZH yF yH cp κ G rad x gl
  have hW := hwB B (nx.trans_lt hB)
  rw [eB] at hW
  obtain ⟨-, case, -, top⟩ := id hX
  obtain ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩ := id case
  obtain ⟨coF, coH⟩ := core F hF X hX
  obtain ⟨clC, tF, tH⟩ := closed F hF X hX
  obtain ⟨kF, kH⟩ := matched_neck_core hd hd1 X F χ.χ ψ α ZF ZH κ G
  have len := long hd F hF
  have lS (e) : S + 1 ≤ neckLen γ b hd F e := ((le_max_left _ _).trans (le_max_right _ _)).trans (len e)
  have lS' (e) : S' + 1 ≤ neckLen γ b hd F e := ((le_max_right _ _).trans (le_max_right _ _)).trans (len e)
  exact solvedMember_of_height (hF := lF) (hH := lH) (hR := hR) (G := ch) hα fl hflow hV pc (cutNormals_of_placed HF HH i1 i3 i2 i4 cut.placed) (fun p => doubling_signs γ p) (fun p => doubling_signs b p) top.2.1.isConnected.isPreconnected
    (top.2.2.2.2.2.2.2.2.2.imp fun _ h => h.1) (smooth F hF _ _ _ _ _ _ _ _ _ _ _ case) (fun Y hY => (hRs.1 Y hY).2) hw hW (nx.trans_lt hB) small hη eq pos hε hε'
    (fun j => ⟨(kF j).1, fun v hv => (kF j).2 v (by linarith [lS (.inl j)])⟩) (fun j => ⟨(kH j).1, fun v hv => (kH j).2 v (by linarith [lS' (.inr j)])⟩)
    (fun j => (by linarith [lS (.inl j)] : S ≤ neckLen γ b hd F (.inl j))) (fun j => (by linarith [lS' (.inr j)] : S' ≤ neckLen γ b hd F (.inr j))) (matched_closedCores hd hd1 X F χ.χ ψ α ZF ZH κ G fun e => (le_max_left _ _).trans (len e)) clC
    (fun i => ⟨(dataF i).1, (coF i).2.1, tF i⟩) (fun j => ⟨(dataH j).1, (coH j).2.1, tH j⟩) (fun s => doubling_end hd hd1 X F χ.χ ψ ZF ZH κ G s)


end Steklov.Realization.Analytic
