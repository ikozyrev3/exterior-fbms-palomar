module

public import SteklovLean.Realization.Finite.ScaledFieldDerivativeBounds
public import SteklovLean.Realization.Finite.ScaledFieldJetBounds

@[expose] public section

/-! Applying the shifted first-jet estimate to the original scaled field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
namespace SteklovLean.Realization.Finite

/-- Extract the actual first and second derivatives and Hessian increments
from the original scaled field norm. -/
theorem scaled_field_hessian_increment
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set E} (ho : IsOpen T) (hc : Convex ℝ T)
    {u : E → F} {k : ℕ} {a r ε : ℝ}
    (hu : ScaledHolder.MemScaledHolder T (k+3) a r u)
    (hn : ScaledHolder.scaledHolderNorm T (k+3) a r u ≤ ε) :
    (∀ x ∈ T, DifferentiableAt ℝ u x) ∧
    (∀ x ∈ T, DifferentiableAt ℝ (fderiv ℝ u) x) ∧
    (∀ x ∈ T, ‖fderiv ℝ u x‖ ≤ ε/r) ∧
    (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε/r^2) ∧
    (∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (ε/r^3)*‖x-y‖) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
  have hD := hu.2.2.2.1.fderiv_of_isOpen ho
    (show (2 : WithTop ℕ∞)+1 ≤ ((k+3 : ℕ) : WithTop ℕ∞) by exact_mod_cast Nat.le_add_left 3 k)
  have hd (x) (hx : x ∈ T) : DifferentiableAt ℝ u x :=
    (hu.2.2.2.1.differentiableOn (by exact_mod_cast (show k+3 ≠ 0 by omega)) x hx).differentiableAt
      (ho.mem_nhds hx)
  have hd' (x) (hx : x ∈ T) : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hD.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx)
  have he (x) : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
  refine ⟨hd,hd',?_,?_,?_⟩
  · intro x hx
    simpa only [pow_one] using scaled_field_fderiv_bound ho
      (show ScaledHolder.MemScaledHolder T ((k+2)+1) a r u from hu) hn x hx
  · intro x hx
    rw [he x]
    exact scaled_field_iteratedFDeriv_bound ho hu hn (by omega : 2 ≤ k+3) x hx
  · intro x hx y hy
    -- The Hessian is the first jet of the derivative. Its increment is
    -- bounded using the actual second derivative of that derivative.
    have hh (z) (hz : z ∈ T) : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) z := by
      have h : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) T :=
        hD.fderiv_of_isOpen ho (by norm_num)
      exact (h.differentiableOn (by norm_num) z hz).differentiableAt (ho.mem_nhds hz)
    have hb (z) (hz : z ∈ T) :
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z‖ ≤ ε/r^3 := by
      have h := scaled_field_iteratedFDeriv_bound ho hu hn (by omega : 3 ≤ k+3) z hz
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_one] at h
      exact h
    exact hc.norm_image_sub_le_of_norm_fderiv_le hh hb hy hx


end SteklovLean.Realization.Finite


