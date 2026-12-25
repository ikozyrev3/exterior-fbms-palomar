module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Uniform angular Fourier synthesis with a compact parameter
Only pointwise coordinate derivatives are required, together with joint
continuity of the derivative functions on the actual compact product. The
quadratic majorant is uniform in the parameter; no Banach-valued derivative
or coefficient summability is assumed.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_5332a8e7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {X : Type*} [MetricSpace X] [CompactSpace X]


end Steklov.Realization.Analytic.Holder
