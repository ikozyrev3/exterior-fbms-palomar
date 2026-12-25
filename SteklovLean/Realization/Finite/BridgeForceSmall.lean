module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import SteklovLean.Realization.Finite.BridgeForceCorrection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 2500000

theorem force_log_small (J : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 0 ≤ q → q ≤ ε → |q*(J-Real.log q)| ≤ δ := by
  have h : Continuous (fun q : ℝ => q*(J-Real.log q)) := by
    simp only [mul_sub]
    exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  have ht : ∀ᶠ q : ℝ in 𝓝 0, |q*(J-Real.log q)| < δ :=
    h.abs.continuousAt.eventually_lt_const (by simpa using hd)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε/2,by positivity,fun q hq hq' => le_of_lt (hε ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq]
  linarith

theorem force_parameters_small (J K : ℝ) {δ U : ℝ} (hd : 0 < δ) (hu : 1 ≤ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a k b c R sign : ℝ, 0 < a → 0 < R → |sign| = 1 →
      a ≤ ε → a/R ≤ ε → |k| ≤ U → |b|+|c| ≤ U*a →
      let p := ringForceParams a (sign*k) b c J R
      let P := (p,a/R*(K-Real.log (a/R)))
      a*(14+3*|k|/4) ≤ 1/4 ∧ |b|+|c| ≤ 1/24 ∧ a*(Real.cosh 1+1) ≤ R ∧
      ‖P‖ ≤ δ ∧ ‖P‖ ≤ 1 ∧ ‖p-passive p‖ ≤ U*a := by
  let m := min δ 1
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨e,he,h⟩ := force_log_small J hm
  obtain ⟨d,hd',h'⟩ := force_log_small K hm
  have hu' : 0 < U := by linarith
  have hc := Real.cosh_pos 1
  refine ⟨min e (min d (min (1/(Real.cosh 1+1)) (min (m/U) (1/(100*U))))),by positivity,?_⟩
  intro a k b c R sign ha hr hs ha' hq hk hb p P
  simp only [le_min_iff] at ha' hq
  have hq0 := div_pos ha hr
  have hm1 := min_le_right δ (1:ℝ)
  have ham : U*a ≤ m := by rw [mul_comm]; exact (le_div_iff₀ hu').mp ha'.2.2.2.1
  have hau : a ≤ U*a := le_mul_of_one_le_left ha.le hu
  have hmu := div_le_self hm.le hu
  have hqm : a/R ≤ m := hq.2.2.2.1.trans hmu
  have h100 := (le_div_iff₀ (by positivity : 0 < 100*U)).mp ha'.2.2.2.2
  have hka : |a*(sign*k)/4| ≤ U*a := by
    rw [abs_div,abs_mul,abs_mul,hs,one_mul,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith
  have hbm : |b| ≤ U*a := by linarith [abs_nonneg c]
  have hcm : |c| ≤ U*a := by linarith [abs_nonneg b]
  have hj : |(a/R)^2*(J-Real.log (a/R))| ≤ m := by
    rw [sq,mul_assoc,abs_mul,abs_of_pos hq0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hqm.trans hm1)).trans (h _ hq0.le hq.1)
  have hP : ‖P‖ ≤ m := by
    simp only [P,p,ringForceParams,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
      abs_of_pos hq0,abs_of_pos ha]
    exact ⟨⟨⟨hqm,hau.trans ham,hka.trans ham,hbm.trans ham⟩,hcm.trans ham,hj⟩,
      h' _ hq0.le hq.2.1⟩
  refine ⟨by nlinarith,by nlinarith,?_,(le_min_iff.mp hP).1,(le_min_iff.mp hP).2,?_⟩
  · have hh := (div_le_div_iff₀ hr (by positivity : 0 < Real.cosh 1+1)).mp hq.2.2.1
    simpa using hh
  rw [(passive_bounds p).2]
  simp only [p,ringForceParams,max_le_iff,abs_of_pos ha]
  exact ⟨⟨hau,hka,hbm⟩,hcm⟩


