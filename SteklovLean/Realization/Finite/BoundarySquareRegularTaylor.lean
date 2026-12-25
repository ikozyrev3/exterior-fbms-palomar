module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareIntegral
public import SteklovLean.Realization.Finite.InteriorFlatLogTarget

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- The genuine logarithmic kernel is smooth through the boundary at every
angle separated from the pole; the radial coordinate may be negative in the
local extension. -/
theorem dampedLogKernel_contDiffAt_boundary_regular {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) (0,ψ) := by
  let z : ℝ × ℝ → ℂ := fun x => ((-x.1 : ℝ) : ℂ) + (x.2 : ℂ) * Complex.I
  have hz : ContDiff ℝ ∞ z := by
    dsimp [z]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have harg : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (1 : ℂ) - Complex.exp (z x)) :=
    contDiff_const.sub ((Complex.contDiff_exp (𝕜 := ℝ)).comp hz)
  have hne : (1 : ℂ) - Complex.exp (z (0,ψ)) ≠ 0 := by
    simp only [z,neg_zero,Complex.ofReal_zero,zero_add]
    exact sub_ne_zero.mpr (angle_coe_ne_zero_implies_phase_ne_one hψ).symm
  have hlog : ContDiffAt ℝ ∞
      (fun x : ℝ × ℝ => Real.log ‖(1 : ℂ) - Complex.exp (z x)‖) (0,ψ) :=
    (harg.contDiffAt.norm ℝ hne).log (norm_ne_zero_iff.mpr hne)
  have heq : (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) =
      (fun x => Real.log ‖(1 : ℂ) - Complex.exp (z x)‖) := by
    funext x
    simpa only [z] using (dampedLogKernel_eq_complex_exp x.1 x.2)
  exact hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => congrFun heq x))

/-- Uniform local Lipschitz control of the literal kernel around a fixed
non-pole boundary angle, in the two native coordinates. -/
theorem dampedLogKernel_boundary_local_lipschitz {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t φ : ℝ,
      |t| < ε → |φ-ψ| < ε →
      |dampedLogKernel t φ-dampedLogKernel 0 ψ| ≤ C*(|t|+|φ-ψ|) := by
  let K : ℝ × ℝ → ℝ := fun x => dampedLogKernel x.1 x.2
  have hd : ContDiffAt ℝ 1 K (0,ψ) :=
    (dampedLogKernel_contDiffAt_boundary_regular hψ).of_le (by simp)
  obtain ⟨L,U,hU,hLip⟩ := hd.exists_lipschitzOnWith
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,(L:ℝ)+1,hε,by positivity,?_⟩
  intro t φ ht hφ
  have hp : (t,φ) ∈ U := hball (by simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using max_lt ht hφ)
  have hq : (0,ψ) ∈ U := hball (Metric.mem_ball_self hε)
  have hb := hLip.dist_le_mul (t,φ) hp (0,ψ) hq
  simp only [K, Real.dist_eq, Prod.dist_eq, sub_zero] at hb
  have hm : max |t| |φ-ψ| ≤ |t|+|φ-ψ| := max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  nlinarith [mul_nonneg L.coe_nonneg (sub_nonneg.mpr hm), abs_nonneg t, abs_nonneg (φ-ψ)]

/-- The radial increment of the actual square series has a quadratic
remainder jointly in the displacement from any non-pole boundary angle. -/
theorem boundaryDampedSquareSeries_radial_taylor_at_regular_boundary {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ h φ : ℝ, 0 ≤ h → h < ε →
      |φ-ψ| < ε → (φ : Real.Angle) ≠ 0 → |φ| ≤ 2*Real.pi →
      |boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 φ-
        h*dampedLogKernel 0 ψ| ≤ C*h*(h+|φ-ψ|) := by
  obtain ⟨ε,C,hε,hC,hLip⟩ := dampedLogKernel_boundary_local_lipschitz hψ
  refine ⟨ε,C,hε,hC,?_⟩
  intro h φ hh hhε hφ hφne hstrip
  have hK : ContinuousOn (fun t : ℝ => dampedLogKernel t φ) (Icc 0 h) := by
    intro t ht
    exact ((dampedLogKernel_continuousAt_regular ht.1 (Or.inr hφne)).comp
      (x := t) (f := fun t : ℝ => (t,φ)) (by fun_prop)).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => dampedLogKernel t φ) volume 0 h := hK.intervalIntegrable_of_Icc hh
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h)
    (C := C*(h+|φ-ψ|)) (show ∀ t ∈ uIoc (0:ℝ) h,
      ‖dampedLogKernel t φ-dampedLogKernel 0 ψ‖ ≤ C*(h+|φ-ψ|) from by
      intro t ht
      rw [uIoc_of_le hh] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ h := ht.2
      have htε : |t| < ε := by rw [abs_of_nonneg ht0]; linarith
      rw [Real.norm_eq_abs]
      exact (hLip t φ htε hφ).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg ht0]; linarith) hC.le))
  have he := boundaryDampedSquareSeries_integral_from_boundary hh hφne hstrip
  have he0 := boundaryDampedSquareSeries_boundary_value hstrip
  have hid : boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 φ-
      h*dampedLogKernel 0 ψ =
      ∫ t in (0:ℝ)..h, (dampedLogKernel t φ-dampedLogKernel 0 ψ) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    linarith
  rw [hid]
  simpa [Real.norm_eq_abs, abs_of_nonneg hh, mul_assoc, mul_comm, mul_left_comm] using hnorm

/-- Joint quadratic Taylor estimate for the actual square series near a
fixed separated boundary angle, including its explicit tangential jet. -/
theorem boundaryDampedSquareSeries_joint_taylor_at_regular_boundary {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| ≤ 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ h φ : ℝ, 0 ≤ h → h < ε →
      |φ-ψ| < ε → (φ : Real.Angle) ≠ 0 → |φ| ≤ 2*Real.pi →
      |boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 ψ-
        h*dampedLogKernel 0 ψ-
        (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*(φ-ψ)| ≤
        C*(h^2+(φ-ψ)^2) := by
  obtain ⟨ε,C,hε,hC,hRad⟩ := boundaryDampedSquareSeries_radial_taylor_at_regular_boundary hψ
  have hψ0 : ψ ≠ 0 := by intro h; subst ψ; exact hψ (by simp)
  refine ⟨min ε |ψ|,2*C+1,lt_min hε (abs_pos.mpr hψ0),by positivity,?_⟩
  intro h φ hh hhε hφ hφne hstrip
  have hhh : h < ε := lt_of_lt_of_le hhε (min_le_left _ _)
  have hφε : |φ-ψ| < ε := lt_of_lt_of_le hφ (min_le_left _ _)
  have hφψ : |φ-ψ| < |ψ| := lt_of_lt_of_le hφ (min_le_right _ _)
  have habs : |φ|-|ψ| = (if 0 < ψ then (1:ℝ) else -1)*(φ-ψ) := by
    by_cases hp : 0 < ψ
    · have hφp : 0 < φ := by
        have := (abs_lt.mp hφψ).1
        rw [abs_of_pos hp] at this
        linarith
      simp [hp,abs_of_pos hp,abs_of_pos hφp]
    · have hn : ψ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hψ0
      have hφn : φ < 0 := by
        have := (abs_lt.mp hφψ).2
        rw [abs_of_neg hn] at this
        linarith
      simp [hp,abs_of_neg hn,abs_of_neg hφn]
      ring
  have hsφ := boundaryDampedSquareSeries_boundary_value hstrip
  have hsψ := boundaryDampedSquareSeries_boundary_value hψstrip
  have hEdge : boundaryDampedSquareSeries 0 φ-boundaryDampedSquareSeries 0 ψ-
      (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*(φ-ψ) = (φ-ψ)^2/4 := by
    rw [hsφ,hsψ]
    by_cases hp : 0 < ψ <;> simp only [hp,ite_true,ite_false] at * <;> nlinarith [habs]
  have hr := hRad h φ hh hhh hφε hφne hstrip
  have heq : boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 ψ-
      h*dampedLogKernel 0 ψ-
      (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*(φ-ψ) =
      (boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 φ-
        h*dampedLogKernel 0 ψ)+(φ-ψ)^2/4 := by rw [← hEdge]; ring
  rw [heq]
  have ht := abs_add_le (boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 φ-
    h*dampedLogKernel 0 ψ) ((φ-ψ)^2/4)
  rw [abs_of_nonneg (by positivity : 0 ≤ (φ-ψ)^2/4)] at ht
  have hmix : h*(h+|φ-ψ|) ≤ 2*(h^2+(φ-ψ)^2) := by
    nlinarith [sq_nonneg (h-|φ-ψ|),sq_abs (φ-ψ)]
  have hCmix := mul_le_mul_of_nonneg_left hmix hC.le
  nlinarith [sq_nonneg (φ-ψ)]

/-- On a sufficiently small native chart the non-pole and strip conditions
hold automatically, so the joint estimate applies to every chart point. -/
theorem boundaryDampedSquareSeries_joint_taylor_local {ψ : ℝ}
    (hψ : (ψ : Real.Angle) ≠ 0) (hψstrip : |ψ| < 2*Real.pi) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ h φ : ℝ, 0 ≤ h → h < ε →
      |φ-ψ| < ε →
      |boundaryDampedSquareSeries h φ-boundaryDampedSquareSeries 0 ψ-
        h*dampedLogKernel 0 ψ-
        (if 0 < ψ then -Real.pi/2+ψ/2 else Real.pi/2+ψ/2)*(φ-ψ)| ≤
        C*(h^2+(φ-ψ)^2) := by
  obtain ⟨ε,C,hε,hC,hTaylor⟩ :=
    boundaryDampedSquareSeries_joint_taylor_at_regular_boundary hψ hψstrip.le
  have hn : {φ : ℝ | (φ : Real.Angle) ≠ 0} ∈ 𝓝 ψ := by
    have hopen : IsOpen {a : Real.Angle | a ≠ 0} := isOpen_compl_singleton
    exact Real.Angle.continuous_coe.continuousAt (hopen.mem_nhds hψ)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε (min δ (2*Real.pi-|ψ|)),C,lt_min hε (lt_min hδ (by linarith)),hC,?_⟩
  intro h φ hh hhε hφ
  have hφε : |φ-ψ| < ε := lt_of_lt_of_le hφ (min_le_left _ _)
  have hφδ : |φ-ψ| < δ := lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_left _ _))
  have hφs : |φ-ψ| < 2*Real.pi-|ψ| := lt_of_lt_of_le hφ ((min_le_right _ _).trans (min_le_right _ _))
  have hφne : (φ : Real.Angle) ≠ 0 := hball (by simpa [Metric.mem_ball,Real.dist_eq] using hφδ)
  have hstrip : |φ| ≤ 2*Real.pi := by
    have ha := abs_add_le (φ-ψ) ψ
    have he : φ-ψ+ψ = φ := by ring
    rw [he] at ha
    linarith
  exact hTaylor h φ hh (lt_of_lt_of_le hhε (min_le_left _ _)) hφε hφne hstrip

end SteklovLean.Realization.Finite


