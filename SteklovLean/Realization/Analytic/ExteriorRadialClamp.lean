module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking

@[expose] public section

/-! Outward radial clamping on points whose norm is at least R/2.
The sharp factor two here gives factor four after the half-plane push. -/
noncomputable section
namespace Steklov.Realization.Analytic

def exteriorRadialClamp (R : ℝ) (z : ℂ) : ℂ := (max 1 (R/‖z‖) : ℝ)*z

theorem complex_scaled_sub_norm_sq (a b : ℝ) (z w : ℂ) :
    ‖(a : ℂ)*z-(b : ℂ)*w‖^2=
      a*b*‖z-w‖^2+(a-b)*(a*‖z‖^2-b*‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem exteriorRadialClamp_norm {R : ℝ} {z : ℂ} (hz : 0<‖z‖) :
    ‖exteriorRadialClamp R z‖=max ‖z‖ R := by
  unfold exteriorRadialClamp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) (le_max_left _ _)),
    max_mul_of_nonneg _ _ hz.le,one_mul,div_mul_cancel₀ _ hz.ne']

theorem exteriorRadialClamp_eq {R : ℝ} (hR : 0<R) {z : ℂ} (hz : R≤‖z‖) :
    exteriorRadialClamp R z=z := by
  have hn : 0<‖z‖ := hR.trans_le hz
  unfold exteriorRadialClamp
  rw [max_eq_left ((div_le_one hn).2 hz)]
  norm_num

theorem exteriorRadialClamp_dist_le_of_norm_le {R : ℝ} (hR : 0<R) {z w : ℂ}
    (hz : R≤2*‖z‖) (hzw : ‖z‖≤‖w‖) :
    ‖exteriorRadialClamp R z-exteriorRadialClamp R w‖≤2*‖z-w‖ := by
  have hzn : 0<‖z‖ := by linarith only [hR,hz]
  have hwn : 0<‖w‖ := hzn.trans_le hzw
  let a := max 1 (R/‖z‖)
  let b := max 1 (R/‖w‖)
  have ha0 : 0≤a := (by norm_num : (0 : ℝ)≤1).trans (le_max_left _ _)
  have hb0 : 0≤b := (by norm_num : (0 : ℝ)≤1).trans (le_max_left _ _)
  have hba : b≤a := max_le_max le_rfl (div_le_div_of_nonneg_left hR.le hzn hzw)
  have ha2 : a≤2 := max_le (by norm_num) ((div_le_iff₀ hzn).2 hz)
  have hb2 : b≤2 := hba.trans ha2
  have hu : a*‖z‖=max ‖z‖ R := by
    dsimp only [a]
    rw [max_mul_of_nonneg _ _ hzn.le,one_mul,div_mul_cancel₀ _ hzn.ne']
  have hv : b*‖w‖=max ‖w‖ R := by
    dsimp only [b]
    rw [max_mul_of_nonneg _ _ hwn.le,one_mul,div_mul_cancel₀ _ hwn.ne']
  have hrad : a*‖z‖≤b*‖w‖ := by rw [hu,hv]; exact max_le_max hzw le_rfl
  have hsq : a*‖z‖^2≤b*‖w‖^2 := by
    calc
      _ = (a*‖z‖)*‖z‖ := by ring
      _ ≤ (b*‖w‖)*‖z‖ := mul_le_mul_of_nonneg_right hrad hzn.le
      _ ≤ (b*‖w‖)*‖w‖ := mul_le_mul_of_nonneg_left hzw (mul_nonneg hb0 hwn.le)
      _ = _ := by ring
  have hterm : (a-b)*(a*‖z‖^2-b*‖w‖^2)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba) (sub_nonpos.mpr hsq)
  have hab : a*b≤4 := by nlinarith only [mul_le_mul ha2 hb2 hb0 (by norm_num : (0 : ℝ)≤2)]
  have hcoef := mul_le_mul_of_nonneg_right hab (sq_nonneg ‖z-w‖)
  have hn : ‖exteriorRadialClamp R z-exteriorRadialClamp R w‖^2≤(2*‖z-w‖)^2 := by
    change ‖(a : ℂ)*z-(b : ℂ)*w‖^2≤_
    rw [complex_scaled_sub_norm_sq]
    nlinarith only [hterm,hcoef]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hn

theorem exteriorRadialClamp_dist_le {R : ℝ} (hR : 0<R) {z w : ℂ}
    (hz : R≤2*‖z‖) (hw : R≤2*‖w‖) :
    ‖exteriorRadialClamp R z-exteriorRadialClamp R w‖≤2*‖z-w‖ := by
  rcases le_total ‖z‖ ‖w‖ with h|h
  · exact exteriorRadialClamp_dist_le_of_norm_le hR hz h
  · simpa only [norm_sub_rev] using exteriorRadialClamp_dist_le_of_norm_le hR hw h

end Steklov.Realization.Analytic
