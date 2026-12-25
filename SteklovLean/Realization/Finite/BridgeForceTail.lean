module

public import SteklovLean.Realization.Finite.BridgeForceEdge

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1600000

theorem force_tail_identity {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ K : ℝ, ∀ a b c σ φ sign : ℝ, 1 ≤ σ → |sign| = 1 →
      let X := articleBridgeCatenoid a (sign*σ) φ
      forceVector χ a b c (sign*σ) φ 2 - sign*(b*X 0 + c*X 1) =
        sign*a*(b*Real.cos φ+c*Real.sin φ)*((σ+K)*Real.tanh σ-1)/Real.cosh σ := by
  obtain ⟨C,hC⟩ := force_W_tail hc he hs hm
  refine ⟨4*Real.pi*C,?_⟩
  intro a b c σ φ sign hσ hsign X
  have hw : forceW χ (sign*σ) = forceW χ σ := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsign with h | h <;> simp [h,force_W_even he]
  have ht : Real.tanh (sign*σ) = sign*Real.tanh σ := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsign with h | h <;>
      simp [h,Real.tanh_eq_sinh_div_cosh,neg_div]
  have hh : Real.cosh (sign*σ) = Real.cosh σ := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsign with h | h <;> simp [h]
  have hp := Real.cosh_pos σ
  have hid : 4*Real.pi*forceW χ σ*Real.tanh σ - Real.cosh σ =
      ((σ+4*Real.pi*C)*Real.tanh σ-1)/Real.cosh σ := by
    rw [hC σ hσ,Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [congrArg (· * Real.cosh σ) (Real.cosh_sq_sub_sinh_sq σ)]
  simp only [forceVector,PiLp.smul_apply,smul_eq_mul,articleBridgeNormal_coord2,
    forceHeight,forceAngle,hw,ht,X,articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,
    Real.Angle.cos_coe,Real.Angle.sin_coe,hh]
  rw [mul_div_assoc,← hid]
  ring


end SteklovLean.Realization.Finite.BridgeScale


