module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Filter

@[expose] public section

/-!
# Input interface: exact positive-genus doubling bridge-waist ratios

The pinned source defines the full waists as `τ ω_i` and the half waists as
`τ κ_j` (Section 4, lines 635–636). The exact finite-doubling theorem gives
`ω_i → 1` and `κ_j → c_* = 1/√2` (Theorem `thm:finitedoubling`, item 1,
lines 748–759). This interface records those positive ratio limits for a
finite bridge set. `pathWaists` in `Analytic.DoublingInstance` identifies each index as a full or half bridge and proves the limits for the balanced data. No neck
length, coupling estimate, or operator conclusion is assumed here.
-/

open Filter Topology

namespace Steklov.Realization.Analytic.Interface

inductive ExactDoublingBridgeKind where
  | full
  | half
  deriving DecidableEq

/-- The exact limits of the dimensionless full and half waist ratios. -/
noncomputable def exactDoublingWaistRatioLimit : ExactDoublingBridgeKind → ℝ
  | .full => 1
  | .half => Real.sqrt (1 / 2 : ℝ)

structure ExactDoublingBridgeWaists (E : Type*) where
  kind : E → ExactDoublingBridgeKind
  ratio : ℝ → E → ℝ
  ratio_tendsto : ∀ e,
    Tendsto (fun d : ℝ => ratio d e) (𝓝[>] (0 : ℝ))
      (𝓝 (exactDoublingWaistRatioLimit (kind e)))

namespace ExactDoublingBridgeWaists


end ExactDoublingBridgeWaists


end Steklov.Realization.Analytic.Interface
