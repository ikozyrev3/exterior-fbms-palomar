module

public import SteklovLean.Realization.Analytic.DoublingSurfaceFamily
public import SteklovLean.Realization.Analytic.GluedIsomorphism

@[expose] public section

/-! **The family of constructed doublings exists.** `γ, b ≥ 1`. For all small `d` there is a `DoublingOperatorFamily`: a closed oriented surface with the residual `F` and its glued operator for each force of the ball. The scale functions are
those of one surface of the force `0`, moved by the maps of the sheets. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_3ef53e02_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The map of the cylinder defined by the identity is the identity. -/
theorem cylinderMap_of_eq {a : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : ∀ x, Φ x = x) (p : FilledCylinder a) : cylinderMap a Φ p = p := by
  unfold cylinderMap
  rw [h]
  exact Prod.ext (Subtype.ext (sheetJetPoint_fst p.1.2)) (Real.Angle.coe_toReal p.2)

/-- The map of the cylinder defined by an inverse map is a left inverse. -/
theorem SheetMap.cylinderMap_leftInverse {ι : Type*} {α : ℝ≥0} {C a S r r' : ℝ} {τ c τ' c' m m' : ι → ℝ} {Φ Ψ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) (h' : SheetMap α C a S r' τ' c' τ c m' Ψ) (inv : ∀ x, Ψ (Φ x) = x)
    (p : FilledCylinder a) : cylinderMap a Ψ (cylinderMap a Φ p) = p := by
  have e : cylinderMap a Ψ (cylinderMap a Φ p) = sheetJetPoint a (Ψ (Φ (p.1.val, Real.Angle.toReal p.2))) := h'.cylinderMap_apply (h.half _ p.1.2)
  rw [e, inv]
  exact Prod.ext (Subtype.ext (sheetJetPoint_fst p.1.2)) (Real.Angle.coe_toReal p.2)

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)


/-- **The operators of the family**: the perturbations of the pieces are at most `ε F`, the glued equations define an isomorphism `𝒜` of the broken spaces, and its inverse has norm at most `2 s F`. -/
def HasOperators (ε s : ForceBall γ b d → ℝ) : Prop :=
  ∀ F, (𝓕.D F).HasIsomorphism χ hα1 (doublingEquiv γ) (doublingEquiv b) (ε F) (s F)

end DoublingOperatorFamily


end Steklov.Realization.Analytic
