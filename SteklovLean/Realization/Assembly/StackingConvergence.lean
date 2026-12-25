module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Assembly.StackFamily
public import SteklovLean.Realization.Flux.BridgeJump

@[expose] public section

/-! # Convergence of the minimal stackings to the critical annulus with multiplicity `m+2` -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter Metric Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Embedding
  SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- The function of the sheet `k` of the stacking with the data `y`. -/
def caseField (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (q τ : ℝ)
    (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m) (k : ℕ) : stackCylinder → ℝ :=
  let n := stackingPhaseCountExcess gamma B
  stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y)
    (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|) k

variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle}
  {P : StackingParameters (stackingPhaseCountExcess gamma B) m}

/-- The sheets are charts of the stacking outside the bridges. -/
theorem stacking_charted (hP : P.Admissible) {α : ℝ} : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v α P τ f y E O sc R →
    let a := stackingPhysicalAngle (stackingPhaseCountExcess gamma B) m v y
    let u := caseField gamma B m v P.q τ y
    ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ sheetRegion a (stackMiddle a u) (stackMiddleSlope a u) (m+2) (Real.sqrt τ) k (u k),
      chartedAt (caseSurface gamma B m v P.χ P.W P.q τ y E O) (sheetMap (u k)) (upperHalf T₀) x := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨⟨hq,hq1⟩,-,-,-,hr₀,hA,-,hC,hd,-,-⟩ := id hP
  filter_upwards [stack_sheet_setting (stackingPhaseCountExcess gamma B) m hq hq1.le hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stacking_sheet_extends (stackingPhaseCountExcess gamma B) m (C := P.C) (d := P.d) hq hq1.le,
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),self_mem_nhdsWithin] with τ set ext hρ ht f y E O sc R mem a u k hk x hx
  have t0 : 0 < τ := ht
  obtain ⟨-,-,⟨⟨hY,sep,data⟩,V,T,-⟩,-⟩ := mem
  have sets := set v y hY sep data (stackBridge (stackingPhaseCountExcess gamma B) m v P.q τ y P.W P.χ E O)
    (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1) (fun i hi j => (T i hi j).2)
  exact sheetSetting.region_charted (sets k hk) le_rfl (Real.sqrt_pos.mpr t0) (by linarith) (ext v y hY sep data _ _ k hk) hx


variable {ι : Type} {l : Filter ι}


end SteklovLean.Realization.Assembly
