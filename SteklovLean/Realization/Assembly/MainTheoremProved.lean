module

public import Mathlib.Topology.MetricSpace.Sequences
public import SteklovLean.Realization.Analytic.DoublingExistence
public import SteklovLean.Realization.Assembly.DirectWitness
public import SteklovLean.Realization.Assembly.MainFromDoublings

@[expose] public section

/-! # thm:main, thm:doubling and cor:classification without premises

`heightsExist_all`: thm:existence holds in the three cases, stackings (`stackingHeights_all`), doublings with `γ, b ≥ 1` (`doublingHeights_all`) and doublings of genus zero (`genusZeroHeights_all`). This was the only premise of the three theorems. -/
noncomputable section
set_option autoImplicit false
open Filter Topology Set
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite

/-- The premise of thm:main holds. -/
theorem heightsExist_all : heightsExist :=
  heightsExist_of_doublings fun γ b _ _ => Steklov.Realization.Analytic.doublingHeights_all γ b

/-- **thm:main.** The compactification comes from the explicit ends (`mainTheorem_direct`). -/
theorem main_theorem [MeasurableSpace RealizationChallenge.Space] [BorelSpace RealizationChallenge.Space] : RealizationChallenge.MainTheorem :=
  mainTheorem_direct heightsExist_all


end SteklovLean.Realization.Assembly
