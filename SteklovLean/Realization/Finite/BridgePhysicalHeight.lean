module

public import SteklovLean.Realization.Finite.BridgeHeightFormula

@[expose] public section

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open MazetMendesHalfCylinder FraserSargentProperEmbedding
set_option maxHeartbeats 1200000

def family (g : ℝ × (ℝ × ℝ) → ℝ × ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  z.1.1 * vertical z.1.2.1 (g (z.1.2.1,z.1.2.2 • z.2))


end SteklovLean.Realization.Finite.BridgeScale


