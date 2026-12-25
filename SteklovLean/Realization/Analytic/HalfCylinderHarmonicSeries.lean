module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! Smooth harmonic reconstruction of summable real boundary coefficients.
The complex normal-convergence argument proves actual joint interior
smoothness, without assuming summability of boundary second derivatives. -/
noncomputable section
open scoped ContDiff ComplexConjugate
namespace Steklov.Realization.Analytic
open Set Holder InnerProductSpace
local instance localInstance_bd84747c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def halfCylinderComplexTerm (A B : ℕ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ((A k : ℂ)+Complex.I*B k)*Complex.exp (-((k+2 : ℕ) : ℂ)*z)

def halfCylinderComplexSum (A B : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k, halfCylinderComplexTerm A B k z

theorem norm_halfCylinderComplexTerm_le (A B : ℕ → ℝ) (k : ℕ) (z : ℂ) (hz : 0≤z.re) :
    ‖halfCylinderComplexTerm A B k z‖≤|A k|+|B k| := by
  have hc : ‖(A k : ℂ)+Complex.I*B k‖≤|A k|+|B k| := by
    exact (norm_add_le _ _).trans_eq (by simp [norm_mul,Complex.norm_I,Real.norm_eq_abs])
  have he : ‖Complex.exp (-((k+2 : ℕ) : ℂ)*z)‖≤1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.natCast_re,Complex.natCast_im,neg_zero,zero_mul,sub_zero]
    nlinarith only [hz,show (0 : ℝ)≤((k+2 : ℕ) : ℝ) by positivity]
  rw [halfCylinderComplexTerm,norm_mul]
  exact (mul_le_mul hc he (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem differentiableOn_halfCylinderComplexSum (A B : ℕ → ℝ)
    (hAB : Summable (fun k => |A k|+|B k|)) :
    DifferentiableOn ℂ (halfCylinderComplexSum A B) {z : ℂ | 0<z.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm hAB
  · intro k
    exact (by unfold halfCylinderComplexTerm; fun_prop : Differentiable ℂ (halfCylinderComplexTerm A B k)).differentiableOn
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro k z hz
    exact norm_halfCylinderComplexTerm_le A B k z hz.le

def halfCylinderComplexCoordinate (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm p-(a : ℂ)

def halfCylinderHarmonicLift (a : ℝ) (A B : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (halfCylinderComplexSum A B (halfCylinderComplexCoordinate a p)).re

theorem contDiffOn_halfCylinderHarmonicLift (a : ℝ) (A B : ℕ → ℝ)
    (hAB : Summable (fun k => |A k|+|B k|)) :
    ContDiffOn ℝ ∞ (halfCylinderHarmonicLift a A B) (Ioi a ×ˢ (univ : Set ℝ)) := by
  have hs : ContDiffOn ℂ ∞ (halfCylinderComplexSum A B) {z : ℂ | 0<z.re} :=
    (differentiableOn_halfCylinderComplexSum A B hAB).contDiffOn
      (isOpen_lt continuous_const Complex.continuous_re)
  have hr : ContDiffOn ℝ ∞ (halfCylinderComplexSum A B) {z : ℂ | 0<z.re} := hs.restrict_scalars ℝ
  have hc : ContDiff ℝ ∞ (halfCylinderComplexCoordinate a) :=
    Complex.equivRealProdCLM.symm.contDiff.sub contDiff_const
  have hm : MapsTo (halfCylinderComplexCoordinate a) (Ioi a ×ˢ (univ : Set ℝ)) {z : ℂ | 0<z.re} := by
    intro p hp
    change 0<(Complex.equivRealProdCLM.symm p-(a : ℂ)).re
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.equivRealProdCLM_symm_apply,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    exact sub_pos.mpr hp.1
  exact Complex.reCLM.contDiff.comp_contDiffOn (hr.comp hc.contDiffOn hm)


theorem unitCircle_fourier_real_exp (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2*Real.pi))=Complex.exp (Complex.I*(n : ℂ)*θ) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem unitCircle_cosine_real (n : ℤ) (θ : ℝ) :
    circleCosine (2*Real.pi) n (θ : AddCircle (2*Real.pi))=Real.cos ((n : ℝ)*θ) := by
  unfold circleCosine
  rw [unitCircle_fourier_real_exp,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

theorem unitCircle_sine_real (n : ℤ) (θ : ℝ) :
    circleSine (2*Real.pi) n (θ : AddCircle (2*Real.pi))=Real.sin ((n : ℝ)*θ) := by
  unfold circleSine
  rw [unitCircle_fourier_real_exp,Complex.exp_im]
  simp [Complex.mul_re,Complex.mul_im]

theorem halfCylinderComplexTerm_re (a : ℝ) (A B : ℕ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    (halfCylinderComplexTerm A B k (halfCylinderComplexCoordinate a p)).re=
      Real.exp (-((k+2 : ℕ) : ℝ)*(p.1-a))*
        (A k*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))+
         B k*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))) := by
  rw [unitCircle_cosine_real,unitCircle_sine_real]
  simp only [halfCylinderComplexTerm,halfCylinderComplexCoordinate,Complex.equivRealProdCLM_symm_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,neg_zero,
    Complex.exp_re,Complex.exp_im,Int.cast_natCast]
  ring_nf
  simp only [Real.cos_neg,Real.sin_neg]
  ring

theorem halfCylinderHarmonicLift_eq_series (a : ℝ) (A B : ℕ → ℝ)
    (hAB : Summable (fun k => |A k|+|B k|)) (p : ℝ × ℝ) (hp : a≤p.1) :
    halfCylinderHarmonicLift a A B p=
      ∑' k, Real.exp (-((k+2 : ℕ) : ℝ)*(p.1-a))*
        (A k*circleCosine (2*Real.pi) ((k+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))+
         B k*circleSine (2*Real.pi) ((k+2 : ℕ) : ℤ) (p.2 : AddCircle (2*Real.pi))) := by
  have hz : 0≤(halfCylinderComplexCoordinate a p).re := by
    change 0≤(Complex.equivRealProdCLM.symm p-(a : ℂ)).re
    simpa [Complex.equivRealProdCLM_symm_apply] using sub_nonneg.mpr hp
  have hs : Summable (fun k => halfCylinderComplexTerm A B k (halfCylinderComplexCoordinate a p)) :=
    hAB.of_norm_bounded (fun k => norm_halfCylinderComplexTerm_le A B k _ hz)
  unfold halfCylinderHarmonicLift halfCylinderComplexSum
  change Complex.reCLM (∑' k, halfCylinderComplexTerm A B k (halfCylinderComplexCoordinate a p))=_
  rw [Complex.reCLM.map_tsum hs]
  apply tsum_congr
  intro k
  exact halfCylinderComplexTerm_re a A B k p

end Steklov.Realization.Analytic
