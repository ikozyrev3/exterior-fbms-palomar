module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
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
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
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
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckZeroUniqueness

@[expose] public section

/-! Zero-mode uniqueness on the closed real half-line, using actual one-sided
derivatives. Boundedness removes the growing radial field; noncritical Robin
data then remove the bounded field. No solution classification is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem constant_on_halfLine_of_zero_derivative {f : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ x ∈ Ici a, HasDerivWithinAt f 0 (Ici a) x) (ht : a≤t) : f t=f a := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ => le_refl ‖(0:ℝ)‖) (convex_Ici a) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
  have hz : ‖f t-f a‖≤0 := by simpa only [norm_zero,zero_mul] using h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem halfLine_zero_homogeneous_representation {F G H : ℝ → ℝ} {a t : ℝ}
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x+2*neckPotential x*F x=0) (ht : a≤t) :
    F t=(sharpDerivative a*F a-sharpField a*G a)*zeroField t-
      (neckPotential a*F a-zeroField a*G a)*sharpField t := by
  have hA := constant_on_halfLine_of_zero_derivative (f := fun x => sharpDerivative x*F x-sharpField x*G x)
    (a := a) (t := t) (by
      intro x hx
      apply (((hasDerivAt_sharpDerivative x).hasDerivWithinAt.mul (hF x hx)).sub
        ((hasDerivAt_sharpField x).hasDerivWithinAt.mul (hG x hx))).congr_deriv
      have h := congrArg (fun z : ℝ => z*sharpField x) (heq x hx)
      nlinarith only [h]) ht
  have hB := constant_on_halfLine_of_zero_derivative (f := fun x => neckPotential x*F x-zeroField x*G x)
    (a := a) (t := t) (by
      intro x hx
      apply (((hasDerivAt_neckPotential x).hasDerivWithinAt.mul (hF x hx)).sub
        ((hasDerivAt_zeroField x).hasDerivWithinAt.mul (hG x hx))).congr_deriv
      have h := congrArg (fun z : ℝ => z*zeroField x) (heq x hx)
      nlinarith only [h]) ht
  have hw := congrArg (fun z : ℝ => z*F t) (zero_wronskian t)
  nlinarith only [hw,congrArg (fun z : ℝ => z*zeroField t) hA,
    congrArg (fun z : ℝ => z*sharpField t) hB]

theorem bounded_halfLine_zero_coefficient {F : ℝ → ℝ} {a A B M : ℝ}
    (hrep : ∀ t : ℝ, a≤t → F t=A*zeroField t-B*sharpField t)
    (hbound : ∀ t : ℝ, a≤t → |F t|≤M) : B=0 := by
  by_contra hB
  have hb : 0 < |B| := abs_pos.mpr hB
  have hw : 0<zeroField 1 := zeroField_pos (by norm_num)
  let T := max a (max 1 ((M+|A|+|B|+1)/(|B| * zeroField 1)))
  have haT : a≤T := le_max_left _ _
  have h1T : 1≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hqT : (M+|A|+|B|+1)/(|B| * zeroField 1)≤T :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlarge : M+|A|+|B|+1 ≤ T*(|B| * zeroField 1) := (div_le_iff₀ (mul_pos hb hw)).mp hqT
  have hwT : zeroField 1≤zeroField T := strictMono_zeroField.monotone h1T
  have hsT : T*zeroField 1-1≤sharpField T := by
    unfold sharpField
    change _≤T*zeroField T-1
    nlinarith only [mul_le_mul_of_nonneg_left hwT (show 0≤T by linarith only [h1T])]
  have hbs : |B| * |sharpField T|≤M+|A| := by
    have hs : B*sharpField T=A*zeroField T-F T := by rw [hrep T haT]; ring
    have h := abs_sub (A*zeroField T) (F T)
    rw [← hs,abs_mul,abs_mul] at h
    have hwabs := (Real.abs_tanh_lt_one T).le
    change |zeroField T|≤1 at hwabs
    have hm := mul_le_mul_of_nonneg_left hwabs (abs_nonneg A)
    nlinarith only [h,hm,hbound T haT]
  have hlo := mul_le_mul_of_nonneg_left (hsT.trans (le_abs_self _)) hb.le
  nlinarith only [hlarge,hbs,hlo]

theorem filledZero_homogeneous_robin_unique {F G H : ℝ → ℝ} {c d a M : ℝ}
    (hd : d≠0) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x+2*neckPotential x*F x=0)
    (hrobin : G a-c*F a=0) (hbound : ∀ t : ℝ, a≤t → |F t|≤M) :
    ∀ t : ℝ, a≤t → F t=0 := by
  have hrep := fun t ht => halfLine_zero_homogeneous_representation hF hG heq (t := t) ht
  have hb := bounded_halfLine_zero_coefficient hrep hbound
  have hf0 : F a=0 := by
    have hp : neckPotential a=1-c^2 := by unfold neckPotential; rw [hw]
    rw [hp,hw] at hb
    have hz : d*F a=0 := by rw [hcritical]; nlinarith only [hb,congrArg (fun z : ℝ => c*z) hrobin]
    exact (mul_eq_zero.mp hz).resolve_left hd
  have hg0 : G a=0 := by rw [hf0] at hrobin; simpa using hrobin
  intro t ht
  rw [hrep t ht,hf0,hg0]
  ring


end Steklov.Realization.Analytic
