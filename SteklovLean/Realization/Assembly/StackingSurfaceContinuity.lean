module

public import SteklovLean.Realization.Analytic.GluedSheetOperators
public import SteklovLean.Realization.Analytic.MixedSymmetry
public import SteklovLean.Realization.Assembly.StackingCurvatureLimit
public import SteklovLean.Realization.Assembly.StackingNeckJets
public import SteklovLean.Realization.Assembly.StackingSurfaceTransport

@[expose] public section

/-! # The transport of the operators of the glued stackings and the limits of the curvature

The pieces of `StackingSurfaceTransport` give the transport of the whole glued operator, continuous in the parameter, and the limits of the curvature of one height moved to all surfaces. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_a1257799_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {n : ℕ → ℕ} {m : ℕ}

namespace StackSurfaces
section
variable {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ}

theorem isStackNeck {χ : ℝ → ℝ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (ht : 0 < τ) (ht1 : τ < 1) (x : X) (e : StackBridge n m) :
    IsStackNeck W χ ψ κ' d r₀ A α v q τ (z x) (e.1.val + 1) e.2 ((𝓢.family.G x).placedH e) := (𝓢.S x).isStackNeck hα hα1 hδ hδ1 ht ht1 χ ψ (𝓢.κ x) (𝓢.Q x) e

theorem necks_continuous [PreconnectedSpace X] {χ : ℝ → ℝ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (ht : 0 < τ) (ht1 : τ < 1)
    {Cl : ℝ} {l : ℕ} (lk : 𝓢.IsLinked Cl l) {κn Cn : ℝ} (est : NeckEstimates χ ψ Cn A r₀ α τ) (e : StackBridge n m) (nc : NecksContinuous W χ ψ κn κ' d r₀ A α v q τ univ z (e.1.val + 1) e.2)
    {kn : X → ℝ → ℝ} (L : ∀ x, NeckLink (𝓢.family.SH o e) (𝓢.family.SH x e) (neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e)) (kn x)) :
    Continuous fun x => halfConj (α := (stackingSheetBase τ α δ).α) (L x) hα1.le (neckDN_pos (𝓢.family.hH o e)) (neckDN_pos (𝓢.family.hH x e)) (articleBrokenHalfNeckJacobiCLM (𝓢.family.SH x e) (neckDN_pos (𝓢.family.hH x e)) (stackingSheetBase τ α δ).α hα1.le + (𝓢.family.D x).neckH e) :=
  stacking_half_neck_conj (α := (stackingSheetBase τ α δ).α) hα hα1.le o est nc (by linarith [lk.long e]) (neckDN_pos (𝓢.family.hH o e)) (fun x => stackingCutLength_waist v q ht ht1 (z x) e) (fun x => lk.stretch x e) (Y := fun x => (𝓢.family.G x).placedH e) (fun x => 𝓢.isStackNeck ht ht1 x e) L
    (fun x => neckDN_pos (𝓢.family.hH x e)) (fun x => articleBrokenHalfNeckJacobiCLM (𝓢.family.SH x e) (neckDN_pos (𝓢.family.hH x e)) (stackingSheetBase τ α δ).α hα1.le + (𝓢.family.D x).neckH e) (fun x => (𝓢.family.reads x).neckH_operator e)

theorem ends_continuous [PreconnectedSpace X] {χ : ℝ → ℝ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (ht : 0 < τ) (ht1 : τ < 1)
    {Cl : ℝ} {l : ℕ} (lk : 𝓢.IsLinked Cl l) {κn Cn : ℝ} (est : NeckEstimates χ ψ Cn A r₀ α τ) (e : StackBridge n m) (nc : NecksContinuous W χ ψ κn κ' d r₀ A α v q τ univ z (e.1.val + 1) e.2)
    {kn : X → ℝ → ℝ} (L : ∀ x, NeckLink (𝓢.family.SH o e) (𝓢.family.SH x e) (neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e)) (kn x)) (r : Bool) :
    Continuous fun x => halfEndConj (α := (stackingSheetBase τ α δ).α) (L x) hα1.le (neckDN_pos (𝓢.family.hH o e)) (neckDN_pos (𝓢.family.hH x e))
      (neckHalfC1RadialTraceCLM (neckDN_pos (𝓢.family.hH x e)).le (stackingSheetBase τ α δ).α (cylinderEndpoint (neckDN_pos (𝓢.family.hH x e)) r) + (𝓢.family.D x).endH e r) := by
  have hT (x : X) := (𝓢.family.reads x).endH_trace e r
  simp only [cylinderEndpoint_cosh] at hT
  have c (x : X) : (𝓢.family.G x).aH e * Real.cosh (𝓢.family.SH x e) * articleAuxiliaryRadialOmegaAmbient (0 + (𝓢.family.G x).qH e (bridgeCentre true)) = 5 / 2 * Real.sqrt τ := by
    rw [bridgeCentre_factor, mul_one, show 𝓢.family.SH x e = heightLength v q τ (e.1.val + 1) e.2 (z x) from stackingCutLength_waist v q ht ht1 (z x) e]
    exact (nc.2.1 x (mem_univ _)).2.2
  simp only [c] at hT
  exact stacking_half_end_conj ht (α := (stackingSheetBase τ α δ).α) hα hα1.le o est nc (by linarith [lk.long e]) (neckDN_pos (𝓢.family.hH o e)) (fun x => stackingCutLength_waist v q ht ht1 (z x) e) (fun x => lk.stretch x e) (Y := fun x => (𝓢.family.G x).placedH e) (fun x => 𝓢.isStackNeck ht ht1 x e) L
    (fun x => neckDN_pos (𝓢.family.hH x e)) r (fun x => neckHalfC1RadialTraceCLM (neckDN_pos (𝓢.family.hH x e)).le (stackingSheetBase τ α δ).α (cylinderEndpoint (neckDN_pos (𝓢.family.hH x e)) r) + (𝓢.family.D x).endH e r) hT

theorem transport_of_pieces [PreconnectedSpace X] {χ : ForceProfileCutoff} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (ht : 0 < τ) (ht1 : τ < 1) (hc0 : 0 < c0) (hC : 1 ≤ C) (hΛ : 0 ≤ Λ0)
    (small : 4 * (stackingSheetBase τ α δ).R * (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k) ≤ 1) {Cl : ℝ} {l : ℕ} (lk : 𝓢.IsLinked Cl l) {κn : Fin (m + 1) → ℝ} {Cn : ℝ} (est : NeckEstimates χ.χ ψ Cn A r₀ α τ)
    (nc : ∀ e : StackBridge n m, NecksContinuous W χ.χ ψ (κn e.1) κ' d r₀ A α v q τ univ z (e.1.val + 1) e.2) (sh : 𝓢.SheetsContinuous) (cu : 𝓢.CutsContinuous) {M : ℝ} (iso : 𝓢.HasIsomorphisms M) (hM : 0 ≤ M) :
    𝓢.family.Transport χ (noFullEnds _) (stackEnds n m) (20 * 512 ^ 3 + M) := by
  have h2 (e : StackBridge n m) : 2 < 𝓢.family.SH o e := by linarith [lk.long e]
  have adm := areAdmissible (𝓢 := 𝓢) hc0 hC hΛ small
  choose Ka ra Kκ _ adm using adm
  choose eU eQ hU hQ n1 n2 n3 n4 using iso
  choose kn Ln using lk.neck
  have cH (e : StackBridge n m) := 𝓢.necks_continuous ht ht1 lk est e (nc e) (fun x => Ln x e)
  have dH (e : StackBridge n m) (r : Bool) := 𝓢.ends_continuous ht ht1 lk est e (nc e) (fun x => Ln x e) r
  intro 𝒜 h𝒜
  have ops (x : X) (i : Fin (m + 2)) := PieceDifferences.exists_sheetOperator (𝓢.family.reads x) (h𝒜 x) i (adm x i)
  choose Nm hN hN' using ops
  have MA : M ≤ 20 * 512 ^ 3 + M := by linarith
  exact hasContinuousTransport_of_pieces (B := stackingSheetBase τ α δ) (m₀ := 𝓢.family.m o) (m := 𝓢.family.m) (hF₀ := 𝓢.family.hF o) (hH₀ := 𝓢.family.hH o) (𝔯₀ := 𝓢.family.𝔯 o) (𝔯 := 𝓢.family.𝔯) (hF := 𝓢.family.hF) (hH := 𝓢.family.hH)
    (h𝔯₀ := 𝓢.family.h𝔯 o) (h𝔯 := 𝓢.family.h𝔯) (c0 := c0) (kF := fun _ e => e.elim) (fun _ e => e.elim) Ln hα1.le (Φ := 𝓢.family.Φ) (fun e => e.elim) h2 χ (eF := noFullEnds _) (eH := stackEnds n m) o
    (fun x i => (lk.sheet x i).1) (fun i j => j.elim0) 𝓢.family.D 𝒜 h𝒜 (fun e => e.elim) cH (fun e => e.elim) dH (by linarith) eU eQ hU hQ (fun x i => (n1 x i).trans MA) (fun x i => (n2 x i).trans MA) (fun x i => (n3 x i).trans MA) (fun x i => (n4 x i).trans MA)
    Nm (fun x u i => hN' x i u) (fun i => sh i (fun x => Nm x i) (fun x => hN x i) (fun x => eU x i) (fun x => eQ x i) (fun x => hU x i) (fun x => hQ x i)) (fun i j => j.elim0) (fun i j => cu i (fun x => eU x i) (fun x => hU x i) j)
end

/-- The limits of the curvature on the sheets of the family. -/
def SheetLimits {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ}
    {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) : Prop :=
  ∀ {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η U flow → ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η) → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) → ∀ x₀ i,
    SheetLimit flow η (fun x => (𝓢.family.G x).X i) (fun x => 𝓢.family.Φ x i) {p | filledDoublingA (-(7 / 25)) < p.1 ∧ p ∈ ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).closed} x₀

theorem exists_sheetLimits {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ q C₁ Cl c0 C Λ0 K1 : ℝ) (N0 k l : ℕ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C₁ → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X), IsContinuousData v q τ d z →
        ∀ (χ ψ : ℝ → ℝ) (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k), 𝓢.IsLinked Cl l → 𝓢.SheetLimits := by
  obtain ⟨κ, hκ, lim⟩ := stacking_sheet_limit hW n m hd
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l hκ' hr₀ hq hq1 hC₁ => ?_⟩
  filter_upwards [lim ρ hρ hρ1 κ' A r₀ α q C₁ hκ' hr₀ hq hq1 hC₁, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ lim (ht : 0 < τ) (ht1 : τ < 1)
  intro v X _ z o cz χ ψ 𝓢 lk η U flow fl hβ hV x₀ i
  have F := lk.movedFamily cz.input cz.good i
  have key := lim v z cz.input cz.good i (z o).2.1 F.apart F.small (fun x => sheetCollars (𝓢.S x).Z i) F.collars fl hβ hV x₀
  have eτ : sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0) = fun _ => T₀ := stack_sheetTau v (z o).2.1 i 0 (𝓢.Q o i)
  have eΦ : (fun x => 𝓢.family.Φ x i) = fun x => moveMap ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (z o).2.1 i)) (stackSheetShift (z o).2.1 (z x).2.1 i) 0 := by
    funext x
    change moveMap ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) _ _ _ = _
    rw [eτ]
  have eE : {p | filledDoublingA (-(7 / 25)) < p.1 ∧ p ∈ ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).closed} =
      {p | T₀ < p.1 ∧ p ∈ closedSheet T₀ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (z o).2.1 i)) (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5))} := by
    change {p | _ ∧ p ∈ closedSheet (filledDoublingA (-(7 / 25))) (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) _ (sheetHole (stackingSheetBase τ α δ).R (stackingSheetMarks v (z o).2.1 i (𝓢.κ o i) (𝓢.Q o i)).tF)} = _
    rw [stack_sheetHole v (z o).2.1 i (𝓢.κ o i) (𝓢.Q o i) ht ht1, eτ, filledDoublingA_stacking]
    rfl
  rw [eΦ, eE]
  exact key

/-- **The continuity of all surfaces of a family of glued stackings**: the transport of the operators with a polynomial bound, the conditions on the sheets and the limits of the curvature. `κ` depends only on `W`, `d`, `ρ`, the
cutoffs and the numbers of the poles. -/
theorem exists_continuity {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (χ : ForceProfileCutoff) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ q C₁ Cl c0 C Λ0 K1 : ℝ) (N0 k l : ℕ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C₁ → 0 < c0 → 1 ≤ C → 0 ≤ Λ0 → 1 ≤ K1 → ∃ (A' : ℝ) (N : ℕ), 0 ≤ A' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X), IsContinuousData v q τ d z →
        ∀ 𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k, 𝓢.IsLinked Cl l →
          𝓢.family.Transport χ (noFullEnds _) (stackEnds n m) (20 * 512 ^ 3 + A' * (25 / 7 * (1 + |Real.log (stackingSheetBase τ α δ).R|)) ^ N) ∧
          𝓢.family.AreAdmissible C Λ0 (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k) ∧
          ∀ {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η U flow → ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η) → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) → (∀ x₀, 𝓢.family.HasCurvatureLimits flow η x₀) ∧
            𝓢.family.HasMovedJets flow η := by
  obtain ⟨κa, hκa, necks⟩ := stacking_necks_common hW n m hd hα hα1 hψ h0 h1 hM
  obtain ⟨κb, hκb, sheets⟩ := exists_sheetsContinuous hW n m hd hα hα1 hδ hδ1
  obtain ⟨κc, hκc, cuts⟩ := exists_cutsContinuous hW n m hd hα hα1 hδ hδ1
  obtain ⟨κe, hκe, lims⟩ := exists_sheetLimits hW n m hd hα hα1 hδ hδ1
  refine ⟨min (min κa κb) (min κc κe), lt_min (lt_min hκa hκb) (lt_min hκc hκe), fun χ ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l hκ' hr₀ hq hq1 hC₁ hc0 hC hΛ hK1 => ?_⟩
  have ka : κ' ≤ κa := hκ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have kb : κ' ≤ κb := hκ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have kc : κ' ≤ κc := hκ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ke : κ' ≤ κe := hκ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨κn, Cn, necks⟩ := necks χ κ' A r₀ q C₁ ka hr₀ hq hq1
  obtain ⟨A', N, hA', iso⟩ := exists_hasIsomorphisms n m hα hα1 hδ hδ1 Cl N0 l hc0 hC hΛ hK1
  refine ⟨A', N, hA', ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have small := lt.eventually (eventually_operator_small (Nat.cast_nonneg (α := ℝ) k) k)
  filter_upwards [necks, sheets ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l kb hr₀ hq hq1 hC₁ hc0 hC hΛ, cuts ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l kc hr₀ hq hq1 hC₁, lims ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l ke hr₀ hq hq1 hC₁,
    small, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ necks sheets cuts lims small (ht : 0 < τ) (ht1 : τ < 1)
  intro v X _ _ z o cz 𝓢 lk
  have nc (e : StackBridge n m) := necks.2 e.1 v z cz 𝓢.S e.2
  have sm := small _ (stackingSheetBase τ α δ).pos rfl
  refine ⟨𝓢.transport_of_pieces ht ht1 hc0 hC hΛ sm lk necks.1 nc (sheets v z o cz _ _ 𝓢 lk) (cuts v z o cz _ _ 𝓢 lk) (iso 𝓢 lk) (by positivity), areAdmissible hc0 hC hΛ sm, fun {η U flow} fl hβ hV => ⟨fun x₀ => ⟨fun e => e.elim, fun e => ?_, lims v z o cz _ _ 𝓢 lk fl hβ hV x₀⟩, fun ext {eX eY} tr {u} cu small e x₀ s φ₀ hs hφ => ?_⟩⟩
  rotate_left
  · have h2 : 2 < 𝓢.family.SH o e := by linarith [lk.long e]
    choose kn Ln using fun x => lk.neck x e
    have cH : Continuous fun x => ((eX x (u x)).1.2.2.1 e).val := continuous_subtype_val.comp ((continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp cu)))))
    have mv (x : X) (p : Pl) (hp : |p.1| < 𝓢.family.SH o e) : heightJet (neckDN_pos (𝓢.family.hH x e)).le ((u x).1.2.2.1 e).val 0 (neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e) p.1, p.2) = heightJet (neckDN_pos (𝓢.family.hH o e)).le ((eX x (u x)).1.2.2.1 e).val 0 p :=
      heightJet_stretch h2 (Ln x) _ _ ((tr.height x).neckH (u x) e) hp
    exact stacking_neck_jets necks.1 (nc e) h2 (fun x => stackingCutLength_waist v q ht ht1 (z x) e) (fun x => lk.stretch x e) Ln (fun x => 𝓢.isStackNeck ht ht1 x e) (fun x p h1 h2 => ext x e p h1 h2) fl hβ hV (neckDN_pos (𝓢.family.hH o e)).le cH
      (fun x p hp => mv x p hp ▸ (neckH_value_le (u x) e _).trans_lt (small x)) mv x₀ hs hφ
  exact stacking_neck_limit necks.1 (nc e) (by linarith [lk.long e]) (fun x => stackingCutLength_waist v q ht ht1 (z x) e) (fun _ => rfl) (fun x => lk.stretch x e) (fun x => 𝓢.isStackNeck ht ht1 x e) fl hβ hV x₀
end StackSurfaces


end SteklovLean.Realization.Assembly
