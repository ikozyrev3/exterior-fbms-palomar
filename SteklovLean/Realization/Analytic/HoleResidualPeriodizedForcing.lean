module

public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalEndConvex
public import SteklovLean.Realization.Analytic.FilledPhysicalPeriodizedForcing
public import SteklovLean.Realization.Analytic.HoleGlobalResidualPointValue

@[expose] public section

/-! Concrete periodized forcing from the constructed geometric residual.
The native reading is a finite translated-residual sum; no unproved
commutation with a quotient differential operator is assumed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_5fa7f66d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledPhysicalPeriodizedForcing_native_sum {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 t : Ici (filledDoublingA d)) (θ0 θ : ℝ)
    (f : CircleC2Jet α) (q : Source ℂ α) (hqzero : ∀ z : ℂ, 4≤‖z‖ → values q z=0)
    (hq : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      R<‖z‖ → values q z=holeGlobalResidualPointValue hd0 hd t0 θ0 R f z)
    (hout : ∀ n : ℤ, R<‖(⟨filledDoublingScale d t0.val*(t.val-t0.val),
        filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I‖) :
    let F := fun n : ℤ => holeGlobalResidualPointValue hd0 hd t0 θ0 R f
      ((⟨filledDoublingScale d t0.val*(t.val-t0.val),filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I)
    Summable F ∧ filledPhysicalPeriodizedForcing t0 θ0 q (t,(θ : AddCircle (2*Real.pi)))=∑' n, F n := by
  have hk := filledDoublingScale_pos hd0 hd t0.property
  have hterm (n : ℤ) : values q
      ((⟨filledDoublingScale d t0.val*(t.val-t0.val),filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I)=
      holeGlobalResidualPointValue hd0 hd t0 θ0 R f
      ((⟨filledDoublingScale d t0.val*(t.val-t0.val),filledDoublingScale d t0.val*(θ-θ0)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*filledDoublingScale d t0.val) : ℝ) : ℂ)*Complex.I) := by
    apply hq _ _ (hout n)
    rw [mem_filledDoublingComplexEndDomain_iff hk]
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero] using
      mul_le_mul_of_nonneg_left (sub_le_sub_right t.property t0.val) hk.le
  refine ⟨(filledPhysicalPeriodizedForcing_summable hd0 hd t0 t θ0 θ q hqzero).congr hterm,?_⟩
  rw [filledPhysicalPeriodizedForcing_real]
  exact tsum_congr hterm


end Steklov.Realization.Analytic
