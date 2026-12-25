module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking

@[expose] public section

/-! Reflection and a nonvanishing push into the right half plane.
These maps fix the right-half exterior and have radius-independent
Lipschitz constants, avoiding a nonlinear scalar Holder extension. -/
noncomputable section
namespace Steklov.Realization.Analytic

def halfExteriorFold (z : ℂ) : ℂ := ⟨|z.re|,z.im⟩

theorem halfExteriorFold_norm (z : ℂ) : ‖halfExteriorFold z‖=‖z‖ := by
  simp only [Complex.norm_eq_sqrt_sq_add_sq,halfExteriorFold,sq_abs]

theorem halfExteriorFold_eq {z : ℂ} (hz : 0≤z.re) : halfExteriorFold z=z := by
  apply Complex.ext <;> simp [halfExteriorFold,abs_of_nonneg hz]

theorem halfExteriorFold_lipschitz : LipschitzWith 1 halfExteriorFold := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  have hr := abs_abs_sub_abs_le_abs_sub z.re w.re
  have hs := mul_self_le_mul_self (abs_nonneg (|z.re|-|w.re|)) hr
  have hs' : (|z.re|-|w.re|)^2≤(z.re-w.re)^2 := by
    simpa only [← sq,sq_abs] using hs
  have hn : ‖halfExteriorFold z-halfExteriorFold w‖^2≤‖z-w‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,halfExteriorFold]
    nlinarith only [hs']
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn

def halfExteriorPush (R : ℝ) (z : ℂ) : ℂ :=
  halfExteriorFold z+(max 0 (R-‖z‖) : ℝ)

theorem halfExteriorPush_re_nonneg (R : ℝ) (z : ℂ) : 0≤(halfExteriorPush R z).re := by
  simp only [halfExteriorPush,Complex.add_re,halfExteriorFold,Complex.ofReal_re]
  positivity

theorem halfExteriorPush_norm_floor (R : ℝ) (z : ℂ) : R≤2*‖halfExteriorPush R z‖ := by
  have hx : |z.re|+max 0 (R-‖z‖)≤‖halfExteriorPush R z‖ := by
    simpa only [halfExteriorPush,Complex.add_re,halfExteriorFold,Complex.ofReal_re] using
      Complex.re_le_norm (halfExteriorPush R z)
  have hy : |z.im|≤‖halfExteriorPush R z‖ := by
    simpa only [halfExteriorPush,Complex.add_im,halfExteriorFold,Complex.ofReal_im,add_zero] using
      Complex.abs_im_le_norm (halfExteriorPush R z)
  have hz := Complex.norm_le_abs_re_add_abs_im z
  have hm := le_max_right (0 : ℝ) (R-‖z‖)
  linarith only [hx,hy,hz,hm]

theorem halfExteriorPush_eq_fold {R : ℝ} {z : ℂ} (hz : R≤‖z‖) :
    halfExteriorPush R z=halfExteriorFold z := by
  simp only [halfExteriorPush,max_eq_left (by linarith only [hz] : R-‖z‖≤0),Complex.ofReal_zero,add_zero]

theorem halfExteriorPush_lipschitz (R : ℝ) : LipschitzWith 2 (halfExteriorPush R) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [dist_eq_norm,NNReal.coe_ofNat]
  have hf := halfExteriorFold_lipschitz.dist_le_mul z w
  simp only [dist_eq_norm,NNReal.coe_one,one_mul] at hf
  have hm := abs_max_sub_max_le_max (0 : ℝ) (R-‖z‖) 0 (R-‖w‖)
  have hn := abs_norm_sub_norm_le z w
  have hp : |max 0 (R-‖z‖)-max 0 (R-‖w‖)|≤‖z-w‖ := by
    have he : R-‖z‖-(R-‖w‖)=‖w‖-‖z‖ := by ring
    have hm' : |max 0 (R-‖z‖)-max 0 (R-‖w‖)|≤|‖z‖-‖w‖| := by
      simp only [sub_self,abs_zero,he] at hm
      rw [max_eq_right (abs_nonneg (‖w‖-‖z‖))] at hm
      exact hm.trans_eq (abs_sub_comm _ _)
    exact hm'.trans hn
  have he : halfExteriorPush R z-halfExteriorPush R w=
      (halfExteriorFold z-halfExteriorFold w)+((max 0 (R-‖z‖)-max 0 (R-‖w‖) : ℝ) : ℂ) := by
    simp only [halfExteriorPush,Complex.ofReal_sub]
    abel
  rw [he]
  have ht := norm_add_le (halfExteriorFold z-halfExteriorFold w)
    (((max 0 (R-‖z‖)-max 0 (R-‖w‖) : ℝ) : ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  linarith only [ht,hf,hp]

end Steklov.Realization.Analytic
