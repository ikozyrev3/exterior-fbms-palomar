module

public import SteklovLean.Realization.Analytic.NeckHigherUniqueness

@[expose] public section

/-! # Variation of parameters for a continuous higher-mode source
The scalar particular solution is constructed from the two explicit fields
and their nonzero Wronskian. No a priori source estimate is assumed. Uniform
bounds for the final Dirichlet solution are a separate obligation.
-/

open scoped ContDiff
noncomputable section
namespace Steklov.Realization.Analytic.Neck

def modeSourcePrimitive (f q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, f x * q x

theorem primitive_hasDerivAt {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (modeSourcePrimitive f q) (f t * q t) t := by
  have hc := hf.mul hq
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def modeWronskian (k : ℝ) : ℝ := 2 * k * (k ^ 2 - 1)

def modeParticular (k : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (modeGrowing k t * modeSourcePrimitive (modeDecaying k) q t -
    modeDecaying k t * modeSourcePrimitive (modeGrowing k) q t) / modeWronskian k

def modeParticularDerivative (k : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (modeGrowingDerivative k t * modeSourcePrimitive (modeDecaying k) q t -
    modeDecayingDerivative k t * modeSourcePrimitive (modeGrowing k) q t) / modeWronskian k

theorem modeWronskian_ne_zero {k : ℝ} (hk : 2 ≤ k) : modeWronskian k ≠ 0 := by
  have hp := mode_wronskian_pos hk 0
  rw [mode_wronskian] at hp
  exact hp.ne'

theorem hasDerivAt_modeParticular (k : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (modeParticular k q) (modeParticularDerivative k q t) t := by
  have hA := primitive_hasDerivAt (contDiff_two_modeDecaying k).continuous hq t
  have hB := primitive_hasDerivAt (contDiff_two_modeGrowing k).continuous hq t
  apply ((((hasDerivAt_modeGrowing k t).mul hA).sub
    ((hasDerivAt_modeDecaying k t).mul hB)).div_const (modeWronskian k)).congr_deriv
  dsimp [modeParticularDerivative]
  ring

theorem hasDerivAt_modeParticularDerivative {k : ℝ} (hk : 2 ≤ k)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (modeParticularDerivative k q)
      (q t + (k ^ 2 - 2 * neckPotential t) * modeParticular k q t) t := by
  have hA := primitive_hasDerivAt (contDiff_two_modeDecaying k).continuous hq t
  have hB := primitive_hasDerivAt (contDiff_two_modeGrowing k).continuous hq t
  apply ((((hasDerivAt_modeGrowingDerivative k t).mul hA).sub
    ((hasDerivAt_modeDecayingDerivative k t).mul hB)).div_const (modeWronskian k)).congr_deriv
  have hw := mode_wronskian k t
  have hn := modeWronskian_ne_zero hk
  dsimp [modeParticular]
  field_simp
  dsimp [modeWronskian] at *
  nlinarith [congrArg (fun x : ℝ => x * q t) hw]

theorem modeJacobi_particular {k : ℝ} (hk : 2 ≤ k) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    modeJacobi k (modeParticular k q) t = q t := by
  have hd : deriv (modeParticular k q) = modeParticularDerivative k q :=
    funext fun x => (hasDerivAt_modeParticular k hq x).deriv
  simp only [modeJacobi, hd, (hasDerivAt_modeParticularDerivative hk hq t).deriv]
  ring

theorem contDiff_two_modeParticular {k : ℝ} (hk : 2 ≤ k) {q : ℝ → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (modeParticular k q) := by
  have hd : deriv (modeParticular k q) = modeParticularDerivative k q :=
    funext fun x => (hasDerivAt_modeParticular k hq x).deriv
  have hdd : deriv (modeParticularDerivative k q) = fun x =>
      q x + (k ^ 2 - 2 * neckPotential x) * modeParticular k q x :=
    funext fun x => (hasDerivAt_modeParticularDerivative hk hq x).deriv
  have hu : Continuous (modeParticular k q) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_modeParticular k hq x).continuousAt
  have hv : Continuous neckPotential := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_neckPotential x).continuousAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_modeParticular k hq x).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_modeParticularDerivative hk hq x).differentiableAt, ?_⟩
  rw [hdd]
  exact hq.add ((continuous_const.sub (continuous_const.mul hv)).mul hu)

@[simp] theorem modeParticular_waist (k : ℝ) (q : ℝ → ℝ) : modeParticular k q 0 = 0 := by
  simp [modeParticular, modeSourcePrimitive]

@[simp] theorem modeParticularDerivative_waist (k : ℝ) (q : ℝ → ℝ) :
    modeParticularDerivative k q 0 = 0 := by
  simp [modeParticularDerivative, modeSourcePrimitive]

end Steklov.Realization.Analytic.Neck
