module

public import SteklovLean.Realization.Finite.DoublingFieldRegularization

@[expose] public section

/-! Exact vertical midpoint and half-gap models for the finite doubling field
used by the bridge construction in Section 6. -/
noncomputable section
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace SteklovLean.Realization.Finite

variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]

/-- The source's linear vertical midpoint model, with its chart factor and
base-graph area factor kept explicit. -/
def articleLinearVerticalMidpointModel {Q : Type*} (chartFactor areaFactor lower upper : Q → ℝ)
    (q : Q) : ℝ :=
  chartFactor q * areaFactor q * ((upper q + lower q) / 2)


/-- The two actual scalar normal graphs in the finite doubling are the
opposite signs of the original finite field. -/
def finiteDoublingBridgeLowerGraph (τ d : ℝ) (A : FiniteDoublingData c I J)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  -finiteDoublingField τ d A q

def finiteDoublingBridgeUpperGraph (τ d : ℝ) (A : FiniteDoublingData c I J)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  finiteDoublingField τ d A q


end SteklovLean.Realization.Finite


