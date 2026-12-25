module

public import SteklovLean.Realization.Assembly.StackingMemberHeight
public import SteklovLean.Realization.Assembly.StackingTheorem

@[expose] public section

/-! # thm:existence for the stackings

`stackingHeights_all`: for all `gamma`, `B`, `m` and every small `τ` there is a force for which the stacking of the family carries a height with the bounds of thm:existence whose graph is minimal with free boundary. The proof: the solutions of the projected equation depend continuously on the force
(`exists_continuous_stackings`), every solution is a height with the source `Ψ z(f)` (`stacking_member_height`), and the balance of the forces gives `z(f) = 0` for one `f` (`stacking_balanced_force`). -/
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_1be71ee2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The height of the solution on the surface `x` of a family. -/
theorem StackSurfaces.solved {gamma B m : ℕ} {X : Type} {z : X → StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {q τ : ℝ} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
    {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (hC : 0 < C) (x : X) {flow : Phase × ℝ → Phase} {R : E3 → ℝ} {Rb S ε μ : ℝ} {K₀ : ℝ → ℝ}
    (h : stackMemberSolved gamma B m v W q τ (z x) (𝓢.S x).B (𝓢.S x).outer R flow χ ψ hα hα1 hδ hδ1 (2 * C₁) C₁ Rb S ε μ K₀ k) (ch : (𝓢.S x).IsCharted) {u : 𝓢.family.Heights x} (g : 𝓢.family.IsGlobal χ (noFullEnds _) (stackEnds _ m) flow Rb x u) :
    SolvedStack gamma B m v χ.χ W q τ (z x) (𝓢.S x).B (𝓢.S x).outer R flow α δ S ε μ K₀ u.1.2.2.2 := by
  refine (h (stackingSheetBase τ α δ).pos (fun e => e.elim) (𝓢.hH x) (𝓢.S x).Z ch.1 ch.2 (𝓢.κ x) (𝓢.Q x) (𝓢.radii x) (𝓢.𝔯 x) (fun i p hp => ?_) u (IsGlobalSolution.bound g) (IsGlobalSolution.equation g) (IsGlobalSolution.isGlobal g)).1
  obtain ⟨K, r1, fam⟩ := 𝓢.scale x i
  exact scale_pos_outside_general (stackingSheetBase τ α δ).pos hC fam () p hp

/-- One stacking of the family with the parameter `τ` carries a minimal height: the conclusion of thm:existence for one `τ`. -/
def HasMinimalStack (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (α δ μ τ : ℝ) (K₀ : ℝ → ℝ) : Prop :=
  ∃ f y E O sc R, StackingMember gamma B m v α P τ f y E O sc R ∧
      let n := stackingPhaseCountExcess gamma B
      let g := stackingPhysicalRadialGrowth (m+2) (fun r => P.q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) g
      ∃ (ν : E3 → E3) (β : Phase × ℝ → Phase) (w : E3 → ℝ),
        minimalHeight (caseSurface gamma B m v P.χ P.W P.q τ y E O) R (fun (k : Finset.Icc 1 (m+2)) x => outerSheet (4/5) (u k) (StackOuter.cylinderPoint (Real.artanh (4/5)) x)) α δ μ ν β w ∧
        ∀ k ∈ Finset.Icc 1 (m+2), sheetHeights α (markAngle (ell := m+2) (k := k) (stackingPhysicalAngle n m v y)) (sheetMap (u k)) w K₀ (Real.sqrt τ) μ

section one
variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {P : StackingParameters (stackingPhaseCountExcess gamma B) m} {χ : ℝ → ℝ} {τ : ℝ} {y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m}
  {E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ} {O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Pl → ℝ} {R : E3 → ℝ} {flow : Phase × ℝ → Phase} {α δ S ε μ : ℝ} {K₀ : ℝ → ℝ}
  {z : StackBridge (stackingPhaseCountExcess gamma B) m → ℝ}

theorem SolvedStack.amplitudes (h : SolvedStack gamma B m v χ P.W P.q τ y E O R flow α δ S ε μ K₀ z) (hχ : χ = P.χ) : HasStackAmplitudes gamma B m v P.χ P.W P.q τ y E O R α δ S ε μ z := by
  subst hχ
  exact h.1

theorem SolvedStack.minimal (h : SolvedStack gamma B m v χ P.W P.q τ y E O R flow α δ S ε μ K₀ z) (hχ : χ = P.χ) (hz : z = 0) {f : StackingFinitePhases (stackingPhaseCountExcess gamma B) m}
    {sc : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → E3 → ℝ} (mem : StackingMember gamma B m v α P τ f y E O sc R) : HasMinimalStack gamma B m v P α δ μ τ K₀ := by
  subst hχ
  have k := h.2 hz
  obtain ⟨ν, w, hw⟩ := k
  exact ⟨f, y, E, O, sc, R, mem, ν, flow, w, hw⟩
end one

/-- Zero amplitudes for one force of a family over a ball, from the balance of the forces. -/
theorem StackSurfaces.exists_minimal {gamma B m : ℕ} {r : ℝ} {o : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r} {P : StackingParameters (stackingPhaseCountExcess gamma B) m} {κ' d r₀ A C₁ ρ : ℝ}
    {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {τ : ℝ} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ}
    (𝓢 : StackSurfaces (fun f : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r => stackInput P.psi τ f.1) o P.W κ' d r₀ A C₁ ρ v P.q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (hC : 0 < C) (hχ : χ.χ = P.χ)
    {flow : Phase × ℝ → Phase} {Rb S ε μ : ℝ} {K₀ : ℝ → ℝ}
    (heights : ∀ f y V O sc R, StackingMember gamma B m v α P τ f y V O sc R → stackMemberSolved gamma B m v P.W P.q τ y V O R flow χ ψ hα hα1 hδ hδ1 (2 * C₁) C₁ Rb S ε μ K₀ k)
    (member : ∀ f, (∃ sc R, StackingMember gamma B m v α P τ f.1 (stackInput P.psi τ f.1) (𝓢.S f).B (𝓢.S f).outer sc R) ∧ (𝓢.S f).IsCharted) {u : ∀ f, 𝓢.family.Heights f} (g : ∀ f, 𝓢.family.IsGlobal χ (noFullEnds _) (stackEnds _ m) flow Rb f (u f))
    (balance : ∀ R : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → E3 → ℝ, (∀ f, ∃ sc, StackingMember gamma B m v α P τ f.1 (stackInput P.psi τ f.1) (𝓢.S f).B (𝓢.S f).outer sc (R f)) →
      (∀ f, HasStackAmplitudes gamma B m v P.χ P.W P.q τ (stackInput P.psi τ f.1) (𝓢.S f).B (𝓢.S f).outer (R f) α δ S ε μ (u f).1.2.2.2) → ∃ f, (u f).1.2.2.2 = 0) :
    HasMinimalStack gamma B m v P α δ μ τ K₀ := by
  choose sc R mem using fun f => (member f).1
  have solved := fun f => 𝓢.solved hC f (heights f.1 _ _ _ _ _ (mem f)) (member f).2 (g f)
  have key := balance R (fun f => ⟨sc f, mem f⟩) fun f => (solved f).amplitudes hχ
  exact key.elim fun f hf => (solved f).minimal hχ hf (mem f)

/-- **From the continuous projected solutions to thm:existence**, for one family of stackings. -/
theorem HasContinuousStackings.heights {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {P : StackingParameters (stackingPhaseCountExcess gamma B) m} (hP : P.Admissible) {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow)
    (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (articleSectionTwoAuxiliaryAmbientOmega x)⁻¹ • n) ∈ U) {χ : ForceProfileCutoff} (hχ : χ.χ = P.χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1)
    {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α β : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {hβ : 0 < (β : ℝ)} {hβ1 : (β : ℝ) < 1} {δ δ' : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {hδ' : 0 < δ'} {hδ1' : δ' < 1} {c0 : ℝ}
    (h : HasContinuousStackings gamma B m v P flow χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0) : stackingHeightsSharp gamma B m := by
  obtain ⟨r, C₁, ρ, K1, Cs, _, k, k', N, _, hr, -, hC₁, -, ⟨hCs, -⟩, family⟩ := h
  have H := stacking_member_height fl hflow fl.1 hU gamma B m χ hψ h0 h1 hM hβ hβ1 hδ' hδ1' v hP hχ (CZ := 2 * C₁) (C₁ := C₁) (by positivity) hC₁.le hCs N k'
  obtain ⟨C₀, K₀, hC₀, heights⟩ := H
  have B' := stacking_balanced_force (gamma := gamma) (B := B) (m := m) (v := v) hP hβ hβ1
  obtain ⟨S, ε, hS, balance⟩ := B'
  refine ⟨v, β, P, β, δ', C₀, N, K₀, ⟨hβ, hβ1⟩, hP, ⟨hβ, hβ1⟩, ⟨hδ', hδ1'⟩, hC₀, ?_⟩
  filter_upwards [family, heights S ε hS.2, balance hβ hβ1 hδ' hδ1' C₀ N hC₀ r hr] with τ family heights balance
  have F := family (mem_closedBall_self hr.le)
  obtain ⟨𝓠, member, data, u, w, glob, cont, -⟩ := F
  refine 𝓠.high.exists_minimal (by norm_num) hχ heights member glob fun R mem amp => ?_
  choose sc mem using mem
  exact balance _ _ _ sc R data.input mem _ cont.zH amp

/-- **thm:existence for the stackings with the second derivatives on the sheets**, for all `gamma`, `B`, `m`. -/
theorem stackingHeightsSharp_all (gamma B m : ℕ) : stackingHeightsSharp gamma B m := by
  obtain ⟨η, U, flow, fl, hflow, hU⟩ := exists_exterior_flow
  obtain ⟨ψ, M, hψ, h0, h1, -, hM⟩ := exists_neck_cutoff
  obtain ⟨α, hα, hα1⟩ : ∃ α : ℝ≥0, 0 < (α : ℝ) ∧ (α : ℝ) < 1 / 2 := ⟨1 / 4, by norm_num, by norm_num⟩
  obtain ⟨β, hαβ, hβ1⟩ : ∃ β : ℝ≥0, α < β ∧ (β : ℝ) < 1 := ⟨1 / 2, by rw [← NNReal.coe_lt_coe]; push_cast; exact hα1, by norm_num⟩
  have hβ : 0 < (β : ℝ) := hα.trans (NNReal.coe_lt_coe.mpr hαβ)
  have X := exists_continuous_stackings fl hflow fl.1 hU gamma B m hψ h0 h1 hM hα (by linarith) hβ hβ1 hαβ (δ := 1 / 4) (δ' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c0 := 1) one_pos
  obtain ⟨v, -, fam⟩ := X
  obtain ⟨P, -, hP, χ, hχ, h⟩ := fam 1 one_pos
  exact h.heights hP fl hflow hU hχ hψ h0 h1 hM

/-- **thm:existence for the stackings**, for all `gamma`, `B`, `m`. -/
theorem stackingHeights_all (gamma B m : ℕ) : stackingHeights gamma B m := (stackingHeightsSharp_all gamma B m).heights


end SteklovLean.Realization.Assembly
