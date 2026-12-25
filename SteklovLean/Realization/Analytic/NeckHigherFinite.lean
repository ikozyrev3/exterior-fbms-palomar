module

public import SteklovLean.Realization.Analytic.NeckHigherParticular

@[expose] public section

/-! # Higher-mode inhomogeneous Dirichlet construction on the finite neck
The source lives on [-S,S]. Constant continuation supplies a continuous global
source, and homogeneous endpoint correction imposes arbitrary endpoint values.
Uniqueness is asserted on the neck, not outside it. Uniform source estimates
and angular reconstruction are not part of this construction.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

def finiteModeParticular (k : ℝ) {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) : ℝ → ℝ :=
  modeParticular k (extendNeckSource hS q)

def finiteModeSolution (k : ℝ) {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ)
    (a b t : ℝ) : ℝ :=
  finiteModeParticular k hS q t - modeDirichlet k S
    (finiteModeParticular k hS q (-S) - a) (finiteModeParticular k hS q S - b) t

theorem contDiff_two_finiteModeParticular {k S : ℝ} (hk : 2 ≤ k) (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) : ContDiff ℝ 2 (finiteModeParticular k hS q) :=
  contDiff_two_modeParticular hk (continuous_extendNeckSource hS hq)

theorem contDiff_two_finiteModeSolution {k S : ℝ} (hk : 2 ≤ k) (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (a b : ℝ) :
    ContDiff ℝ 2 (finiteModeSolution k hS q a b) :=
  (contDiff_two_finiteModeParticular hk hS hq).sub (contDiff_two_modeDirichlet k S _ _)

theorem finiteModeSolution_equation {k S : ℝ} (hk : 2 ≤ k) (hS : 0 ≤ S)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (a b : ℝ) (t : Set.Icc (-S) S) :
    modeJacobi k (finiteModeSolution k hS q a b) t = q t := by
  unfold finiteModeSolution
  rw [modeJacobi_sub k (contDiff_two_finiteModeParticular hk hS hq)
    (contDiff_two_modeDirichlet k S _ _), modeJacobi_dirichlet, sub_zero]
  change modeJacobi k (modeParticular k (extendNeckSource hS q)) t = q t
  rw [modeJacobi_particular hk (continuous_extendNeckSource hS hq), extendNeckSource_on_neck]

theorem finiteModeSolution_left {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (q : Set.Icc (-S) S → ℝ) (a b : ℝ) : finiteModeSolution k hS.le q a b (-S) = a := by
  rw [finiteModeSolution, modeDirichlet_left hk hS]
  ring

theorem finiteModeSolution_right {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S)
    (q : Set.Icc (-S) S → ℝ) (a b : ℝ) : finiteModeSolution k hS.le q a b S = b := by
  rw [finiteModeSolution, modeDirichlet_right hk hS]
  ring


end Steklov.Realization.Analytic.Neck
