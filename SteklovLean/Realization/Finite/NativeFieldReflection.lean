module

public import SteklovLean.Realization.Finite.NativeFiniteFieldBoundary

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The physical finite field lifted to real time and angle. -/
def articleNativeFieldLift {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b : ℝ) (q : ℝ × ℝ) : ℝ :=
  if ht : Real.artanh c ≤ q.1 then
    articleNativeFiniteField p v w z b (⟨q.1,ht⟩, (q.2 : AddCircle (2*Real.pi)))
  else 0


end SteklovLean.Realization.Finite


