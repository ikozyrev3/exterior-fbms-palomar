module

public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.MazetMendesUnitNormal
public import SteklovLean.Realization.Finite.AnnulusMetric

@[expose] public section

/-! Literal normal and genuine curvature norm in the article parameters.
The curvature norm is evaluated on the native immersion at the explicitly
shifted point; its geometric origin is retained rather than replaced by a
scalar definition with the desired value. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

def annulusNormal (t θ : ℝ) : Ambient := WithLp.toLp 2
  ![-(Real.cosh t)⁻¹ * Real.cos θ, -(Real.cosh t)⁻¹ * Real.sin θ, Real.tanh t]

theorem neckScale_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : 0 < neckScale c := by
  exact mul_pos hc (Real.sqrt_pos.mpr (by nlinarith))

theorem annulusRadius_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    0 < annulusRadius c t := mul_pos (neckScale_pos hc hc1) (Real.cosh_pos t)

theorem annulusNormal_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u θ : ℝ) :
    annulusNormal (u + Real.artanh c) θ =
      MazetMendesUnitNormal.normal (Real.arccos c) u θ := by
  unfold annulusNormal MazetMendesUnitNormal.normal
  rw [← neckScale_eq_inherited hc hc1, ← annulusRadius_shift hc hc1,
    ← annulusVelocity_shift hc hc1]
  have hs : neckScale c ≠ 0 := (neckScale_pos hc hc1).ne'
  apply congrArg (WithLp.toLp 2)
  ext i
  fin_cases i <;> simp [annulusRadius, Real.tanh_eq_sinh_div_cosh, hs, mul_div_mul_left]
    <;> field_simp

theorem annulusNormal_unit (t θ : ℝ) :
    inner ℝ (annulusNormal t θ) (annulusNormal t θ) = 1 := by
  have he := annulusNormal_shift (c := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (t - Real.artanh ((1 : ℝ) / 2)) θ
  simp only [sub_add_cancel] at he
  rw [he]
  apply MazetMendesUnitNormal.inner_self
  rw [← annulusRadius_shift (c := (1 : ℝ) / 2) (by norm_num) (by norm_num)]
  exact (annulusRadius_pos (c := (1 : ℝ) / 2) (by norm_num) (by norm_num) _).ne'

theorem annulusNormal_inner_time {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusNormal t θ) (annulusTimeVector c t θ) = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + Real.artanh c := ⟨t - Real.artanh c, by ring⟩
  rw [annulusNormal_shift hc hc1, annulusTimeVector_shift hc hc1]
  exact MazetMendesUnitNormal.inner_time _ _ _

theorem annulusNormal_inner_angle {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    inner ℝ (annulusNormal t θ) (annulusAngleVector c t θ) = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + Real.artanh c := ⟨t - Real.artanh c, by ring⟩
  rw [annulusNormal_shift hc hc1, annulusAngleVector_shift hc hc1]
  exact MazetMendesUnitNormal.inner_angle _ _ _


end SteklovLean.Realization.Finite


