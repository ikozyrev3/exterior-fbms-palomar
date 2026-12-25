module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.HalfExteriorRetraction
public import SteklovLean.Realization.Analytic.Holder.ScaledBoundedLipschitzLift

@[expose] public section

/-! The true radial drift direction on the closed half-plane exterior.
Joint estimates include the straight boundary and the cut circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

theorem abs_re_div_norm_le_one {z : ℂ} (hz : 0 < ‖z‖) : |z.re/‖z‖| ≤ 1 := by
  rw [abs_div,abs_of_pos hz]
  exact (div_le_one hz).mpr (Complex.abs_re_le_norm z)

theorem logPoleExteriorDirection_lipschitz {R : ℝ} (hR : 0 < R)
    (z w : halfClosedExterior R) :
    |z.val.re/‖z.val‖-w.val.re/‖w.val‖| ≤ (2/R)*dist z w := by
  have hz := hR.trans_le z.property.2
  have hw := hR.trans_le w.property.2
  have he (a b r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
      a/r-b/s = (a-b)/r+(b/s)*((s-r)/r) := by field_simp; ring
  rw [he _ _ _ _ hz.ne' hw.ne']
  have hre : |z.val.re-w.val.re| ≤ dist z w := by
    simpa only [Subtype.dist_eq,dist_eq_norm,Complex.sub_re] using Complex.abs_re_le_norm (z.val-w.val)
  have hnorm : |‖w.val‖-‖z.val‖| ≤ dist z w := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using abs_norm_sub_norm_le w.val z.val |>.trans_eq (norm_sub_rev _ _)
  have hdir := abs_re_div_norm_le_one hw
  have hd : dist z w / ‖z.val‖ ≤ dist z w / R :=
    div_le_div_of_nonneg_left dist_nonneg hR z.property.2
  calc
    _ ≤ |(z.val.re-w.val.re)/‖z.val‖| +
        |(w.val.re/‖w.val‖)*((‖w.val‖-‖z.val‖)/‖z.val‖)| := abs_add_le _ _
    _ = |z.val.re-w.val.re|/‖z.val‖ +
        |w.val.re/‖w.val‖| *(|‖w.val‖-‖z.val‖|/‖z.val‖) := by
      simp only [abs_mul,abs_div,abs_of_pos hz]
    _ ≤ dist z w/‖z.val‖ + 1*(dist z w/‖z.val‖) := by
      gcongr
    _ ≤ dist z w/R + 1*(dist z w/R) := by gcongr
    _ = (2/R)*dist z w := by ring

def logPoleExteriorDirectionSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {R : ℝ}
    (hR : 0 < R) : Source (halfClosedExterior R) α :=
  scaledBoundedLipschitzHolderSource hα1
    ⟨fun z => z.val.re/‖z.val‖,
      (Complex.continuous_re.comp continuous_subtype_val).div
        continuous_subtype_val.norm
        (fun z => (hR.trans_le z.property.2).ne')⟩
    1 (2/R) R hR (fun z => abs_re_div_norm_le_one (hR.trans_le z.property.2))
    (by positivity) (logPoleExteriorDirection_lipschitz hR)

@[simp] theorem logPoleExteriorDirectionSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) (z : halfClosedExterior R) :
    values (logPoleExteriorDirectionSource hα1 hR) z = z.val.re/‖z.val‖ := rfl

theorem scaledNorm_logPoleExteriorDirectionSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    sourceScaledHolderNorm R (logPoleExteriorDirectionSource hα1 hR) ≤ 3 := by
  have h := scaledNorm_scaledBoundedLipschitzHolderSource_le hα1
    ⟨fun z : halfClosedExterior R => z.val.re/‖z.val‖,
      (Complex.continuous_re.comp continuous_subtype_val).div
        continuous_subtype_val.norm (fun z => (hR.trans_le z.property.2).ne')⟩
    1 (2/R) R hR zero_le_one
    (fun z => abs_re_div_norm_le_one (hR.trans_le z.property.2))
    (by positivity) (logPoleExteriorDirection_lipschitz hR)
  have he : (2/R)*R = 2 := div_mul_cancel₀ _ hR.ne'
  change sourceScaledHolderNorm R (logPoleExteriorDirectionSource hα1 hR) ≤ _ at h
  exact h.trans_eq (by rw [he]; norm_num)

end Steklov.Realization.Analytic
