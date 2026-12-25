module

public import SteklovLean.Realization.Analytic.Statement.Challenge
public import SteklovLean.Realization.Assembly.FamilySurface
public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Assembly.StackFamily

@[expose] public section

/-! # The main theorem, from the existence of the heights

`heightsExist` is the premise from which `mainTheorem_direct` (`Assembly.DirectWitness`) derives the main theorem. It is proved in `Assembly.MainTheoremProved` (`heightsExist_all`). It is the conclusion of thm:existence: for the configurations of the stackings, the doublings
  and the doublings of genus zero, and for every sufficiently small parameter, a member of the family has a height with the properties
  `minimalHeight`. The elliptic regularity at the free boundary is proved: `elliptic_regularity`. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The conclusion of thm:existence for the stackings with `m+2` sheets, `B+1` boundary components and genus `gamma`. -/
def stackingHeights (gamma B m : ℕ) : Prop :=
  ∃ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (α : ℝ)
    (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (α' δ' C₀ : ℝ) (N : ℕ),
    (0 < α ∧ α < 1) ∧ P.Admissible ∧ (0 < α' ∧ α' < 1) ∧ (0 < δ' ∧ δ' < 1) ∧ 0 < C₀ ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ f y E O sc R, StackingMember gamma B m v α P τ f y E O sc R ∧
      let n := stackingPhaseCountExcess gamma B
      let g := stackingPhysicalRadialGrowth (m+2) (fun r => P.q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) g
      ∃ (ν : E3 → E3) (β : Phase × ℝ → Phase) (w : E3 → ℝ),
        minimalHeight (caseSurface gamma B m v P.χ P.W P.q τ y E O) R
          (fun (k : Finset.Icc 1 (m+2)) x => outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x))
          α' δ' (C₀*|Real.log τ|^N*τ^2) ν β w

/-- The conclusion of thm:existence for the doublings of genus `γ ≥ 1` with `b` boundary components. -/
def doublingHeights (γ b : ℕ) [NeZero γ] [NeZero b] : Prop :=
  ∃ (χ : ℝ → ℝ) (α : ℝ) (P : DoublingParameters) (α' δ' C₀ : ℝ) (N : ℕ),
    profile χ ∧ (0 < α ∧ α < 1) ∧ P.Admissible ∧ (0 < α' ∧ α' < 1) ∧ (0 < δ' ∧ δ' < 1) ∧ 0 < C₀ ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 ∧ ∃ X : DoublingData γ b P.r d, DoublingMember χ α P F X ∧
      let l := realizationCriticalParameter d
      let τ := referenceWaist γ b d
      ∃ (ν : E3 → E3) (β : Phase × ℝ → Phase) (w : E3 → ℝ),
        minimalHeight (X.surface χ α) X.R (fun (i : Fin 2) x => outerSheet l (doublingSheets τ d X.A i) (cylinderPoint (Real.artanh l) x))
          α' δ' (C₀*(d⁻¹+|Real.log τ|)^N*τ^2) ν β w

/-- The conclusion of thm:existence for the doublings of genus zero with `b` boundary components. -/
def genusZeroHeights (b : ℕ) [NeZero b] : Prop :=
  ∃ (χ : ℝ → ℝ) (α : ℝ) (P : GenusZeroParameters) (α' δ' C₀ : ℝ) (N : ℕ),
    profile χ ∧ (0 < α ∧ α < 1) ∧ P.Admissible ∧ (0 < α' ∧ α' < 1) ∧ (0 < δ' ∧ δ' < 1) ∧ 0 < C₀ ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ X : GenusZeroData b P.r d, GenusZeroMember χ α P X ∧
      let l := realizationCriticalParameter d
      let τ := genusZeroWaist b d
      ∃ (ν : E3 → E3) (β : Phase × ℝ → Phase) (w : E3 → ℝ),
        minimalHeight (X.surface χ α) X.R
          (fun (i : Fin 2) x => outerSheet l (doublingSheets τ d (genusZeroNativeData b d) i) (cylinderPoint (Real.artanh l) x))
          α' δ' (C₀*(d⁻¹+|Real.log τ|)^N*τ^2) ν β w

/-- **The conclusion of thm:existence.** It is proved in `Assembly.MainTheoremProved` (`heightsExist_all`). -/
def heightsExist : Prop :=
  (∀ gamma B m : ℕ, 1 ≤ m → stackingHeights gamma B m) ∧ (∀ (γ b : ℕ) [NeZero γ] [NeZero b], doublingHeights γ b) ∧
    ∀ (b : ℕ) [NeZero b], genusZeroHeights b


theorem space_borel : borel RealizationChallenge.Space = WithLp.measurableSpace 2 (Fin 3 → ℝ) :=
  (BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 3))).symm


end SteklovLean.Realization.Assembly
