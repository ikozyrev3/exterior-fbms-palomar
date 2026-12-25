module

public import SteklovLean.Realization.Assembly.MainTheoremProved

/-! The proof of the target of `Challenge`. The definitions are in `Definitions`, with the text of `Challenge`. -/

@[expose] public section
noncomputable section
namespace RealizationChallenge

/-- The target. -/
theorem main_theorem [MeasurableSpace Space] [BorelSpace Space] : MainTheorem := SteklovLean.Realization.Assembly.main_theorem

end RealizationChallenge
