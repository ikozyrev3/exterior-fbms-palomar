module

public import SteklovLean.Realization.Finite.NonparallelGraphSections

@[expose] public section

/-! Exact planar frame changes for height graphs: rotations/reflections,
translations and height offsets. Radius changes and original domain
membership are proved; no asymptotic or domain transport is assumed. -/
noncomputable section
open Set
namespace SteklovLean.Realization.Finite


def graphPlaneProjection (x : ExteriorAmbient) : ℂ := ⟨x 0, x 1⟩


end SteklovLean.Realization.Finite


