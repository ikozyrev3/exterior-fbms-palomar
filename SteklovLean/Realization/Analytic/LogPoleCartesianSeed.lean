module

public import SteklovLean.Realization.Analytic.LogPoleRadialSeed
public import SteklovLean.Realization.Analytic.NativeGlobalJacobiPeriodization
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation

@[expose] public section

/-! The actual fixed logarithmic pole in Cartesian space and its genuine
finite-support periodization. Regularity excludes only the pole images;
no homogeneous equation or filled correction is asserted here. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2517096b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def logPoleCartesianSeed : (ℝ×ℝ)→ℝ := polarScalarCartesian (fun r _ ↦ logPoleRadialSeed r)

def logPoleComplexSeed (z : ℂ) : ℝ := logPoleCartesianSeed (Complex.equivRealProdCLM z)

theorem logPoleCartesianSeed_polar {r : ℝ} (hr : 0<r) (θ : ℝ) :
    logPoleCartesianSeed (realPolarPoint r θ)=logPoleRadialSeed r :=
  polarScalarCartesian_polar _ hr θ

theorem contDiffAt_logPoleCartesianSeed {r : ℝ} (hr : 0<r) (θ : ℝ) :
    ContDiffAt ℝ 2 logPoleCartesianSeed (realPolarPoint r θ) :=
  contDiffAt_polarScalarCartesian _ hr θ
    ((contDiffAt_logPoleRadialSeed hr).comp (r,θ) contDiffAt_fst)

theorem contDiffAt_logPoleComplexSeed (z : ℂ) (hz : z≠0) : ContDiffAt ℝ 2 logPoleComplexSeed z := by
  have hr : 0<‖z‖ := norm_pos_iff.mpr hz
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  have h := contDiffAt_logPoleCartesianSeed hr z.arg
  rw [he] at h
  exact h.comp z Complex.equivRealProdCLM.contDiff.contDiffAt

theorem logPoleComplexSeed_zero_outer (z : ℂ) (hz : 2≤‖z‖) : logPoleComplexSeed z=0 := by
  have hr : 0<‖z‖ := by linarith
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  unfold logPoleComplexSeed
  rw [← he,logPoleCartesianSeed_polar hr]
  exact (logPoleRadialSeed_zero_outer hz).1

theorem logPoleComplexSeed_inner (z : ℂ) (hz : z≠0) (hz1 : ‖z‖<1) :
    logPoleComplexSeed z=Real.log ‖z‖ := by
  have hr : 0<‖z‖ := norm_pos_iff.mpr hz
  have he : realPolarPoint ‖z‖ z.arg=Complex.equivRealProdCLM z :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  unfold logPoleComplexSeed
  rw [← he,logPoleCartesianSeed_polar hr]
  exact (logPoleRadialSeed_inner hr hz1).1

theorem logPoleComplexSeed_periodization_inner {L : ℝ} (hL : 3≤L) (z : ℂ)
    (hz : z≠0) (hz1 : ‖z‖<1) :
    verticalPeriodization L logPoleComplexSeed z=Real.log ‖z‖ := by
  exact (verticalPeriodization_eq_on_inner_domain hL logPoleComplexSeed
    (S := Set.univ) (fun _ _ _ ↦ Set.mem_univ _)
    (fun w _ hw ↦ logPoleComplexSeed_zero_outer w hw) (Set.mem_univ z) hz1.le).trans
      (logPoleComplexSeed_inner z hz hz1)

theorem logPoleComplexSeed_periodization_native {d L : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (hL : 0<L)
    (φ : C(ℝ×ℝ,ℂ)) (hφ : ContDiff ℝ 2 φ) (p : ℝ×ℝ)
    (hout : ∀ n : ℤ, φ p+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I≠0) :
    ContDiffAt ℝ 2 (fun q ↦ verticalPeriodization L logPoleComplexSeed (φ q)) p ∧
    Summable (fun n : ℤ ↦ filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ logPoleComplexSeed (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ verticalPeriodization L logPoleComplexSeed (φ q)) p=
      ∑' n : ℤ, filledDoublingNativeGlobalConjugatedJacobi hd0 hd
        (fun q ↦ logPoleComplexSeed (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p := by
  apply filledDoublingNativeGlobalConjugatedJacobi_verticalPeriodization hd0 hd hL
    logPoleComplexSeed (fun z hz ↦ logPoleComplexSeed_zero_outer z hz) φ p
  intro n
  have hg : ContDiffAt ℝ 2 (fun q : ℝ×ℝ ↦ φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) p :=
    hφ.contDiffAt.add contDiffAt_const
  exact ContDiffAt.comp (f := fun q : ℝ×ℝ ↦ φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
    (g := logPoleComplexSeed) p (contDiffAt_logPoleComplexSeed _ (hout n)) hg

end Steklov.Realization.Analytic
