module

public import SteklovLean.Realization.Analytic.FilledFlatLogSeries
public import SteklovLean.Realization.Analytic.FilledLogArgumentDistance

@[expose] public section

/-! The reflected logarithmic singularity is controlled by the direct
quotient distance, even when the reflected radial separation is large. -/
noncomputable section
namespace Steklov.Realization.Analytic
local instance localInstance_b6aa2c63_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem log_argument_norm_le_two {j θ : ℝ} (hj : 0≤j) :
    ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖≤2 := by
  have h := norm_sub_le (1 : ℂ) (Complex.exp (⟨-j,θ⟩ : ℂ))
  rw [norm_one,Complex.norm_exp] at h
  have he : Real.exp (-j)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  change ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖≤1+Real.exp (-j) at h
  linarith

theorem reflected_log_argument_coordinate_lower {h j θ : ℝ}
    (hh : 0≤h) (hh1 : h≤1) (hj : h≤j) (hθ : |θ|≤Real.pi) :
    max h |θ|≤(Real.exp 1+Real.pi)*‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖ := by
  have hj0 := hh.trans hj
  have hz : ‖Complex.exp (⟨0,θ⟩ : ℂ)‖=1 := by rw [Complex.norm_exp]; simp
  have hl := radial_chord_lower (Real.exp_pos (-j)).le _ hz
  rw [← exp_radial_angle_factor] at hl
  have hmono : Real.exp (-j)≤Real.exp (-h) := Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
  have hexp : Real.exp h*Real.exp (-h)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [hexp] at hm
  have hr : h*Real.exp (-h)≤‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖ := by nlinarith
  have hm2 := mul_le_mul_of_nonneg_left hr (Real.exp_pos h).le
  have heq : Real.exp h*(h*Real.exp (-h))=h := by
    calc
      _ = h*(Real.exp h*Real.exp (-h)) := by ring
      _ = h := by rw [hexp,mul_one]
  rw [heq] at hm2
  have hmono2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh1)
    (norm_nonneg (1-Complex.exp (⟨-j,θ⟩ : ℂ)))
  have ha := log_argument_angle_lower hj0 hθ
  have har : |θ|≤Real.pi*‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖ := by
    simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp ha
  apply max_le <;> nlinarith [norm_nonneg (1-Complex.exp (⟨-j,θ⟩ : ℂ)),Real.exp_pos (1 : ℝ),Real.pi_pos]

theorem abs_log_le_of_upper_and_reverse_comparison {x y B C : ℝ}
    (hx : 0<x) (hy : 0<y) (hB : 1≤B) (hC : 1≤C) (hxb : x≤B) (hyx : y≤C*x) :
    |Real.log x|≤|Real.log y|+Real.log C+Real.log B := by
  have hC0 : 0<C := by linarith
  have hl := Real.log_le_log hy hyx
  rw [Real.log_mul hC0.ne' hx.ne'] at hl
  have hu := Real.log_le_log hx hxb
  have hc := Real.log_nonneg hC
  have hb := Real.log_nonneg hB
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log y),le_abs_self (Real.log y)]

theorem abs_reflected_log_argument_le_direct_distance {h j θ : ℝ}
    (hh : 0<h) (hh1 : h≤1) (hj : h≤j) (hθ : |θ|≤Real.pi) :
    |Real.log ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖|≤
      |Real.log (dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))))|+
        Real.log (Real.exp 1+Real.pi)+Real.log 2 := by
  have hy : 0<dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))) := by
    rw [cylinder_short_angle_dist_eq hh.le hθ]
    exact hh.trans_le (le_max_left _ _)
  have hl := reflected_log_argument_coordinate_lower hh.le hh1 hj hθ
  rw [← cylinder_short_angle_dist_eq hh.le hθ] at hl
  have hx : 0<‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖ := by
    by_contra hnot
    have hz : ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖=0 :=
      le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
    rw [hz,mul_zero] at hl
    linarith
  exact abs_log_le_of_upper_and_reverse_comparison hx hy (by norm_num)
    (by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos])
    (log_argument_norm_le_two (hh.le.trans hj)) hl

theorem abs_tsum_filledHigherGreen_direct_distance_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (hnear : |t-s|≤1) (θ : ℝ) (hθ : |θ|≤Real.pi) :
    |∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Real.cos (((n+2 : ℕ) : ℝ)*θ)|≤
      (∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
        |Real.log (dist (|t-s|,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))))|+
        Real.log (Real.exp 1+Real.pi)+Real.log 2+1 := by
  have hh : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr hts)
  have hj : |t-s|≤t+s-2*a := abs_le.mpr ⟨by linarith,by linarith⟩
  have hdirect := abs_log_argument_le_cylinder_log_distance hh hnear hθ
  have hreflected := abs_reflected_log_argument_le_direct_distance hh hnear hj hθ
  have hkernel := abs_tsum_filledHigherGreen_log_bound hc hc1 hd ht hs hts θ
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  linarith


theorem exists_short_circle_difference_representative (θ φ : AddCircle (2*Real.pi)) :
    ∃ ψ : ℝ, |ψ|≤Real.pi ∧ (ψ : AddCircle (2*Real.pi))=θ-φ := by
  let ψ := AddCircle.equivIoc (2*Real.pi) (-Real.pi) (θ-φ)
  have hlo : -Real.pi<ψ.val := ψ.property.1
  have hhi : ψ.val≤Real.pi := by
    have h := ψ.property.2
    change ψ.val≤-Real.pi+2*Real.pi at h
    linarith
  exact ⟨ψ.val,abs_le.mpr ⟨hlo.le,hhi⟩,AddCircle.coe_equivIoc (p := 2*Real.pi) (a := -Real.pi) (y := θ-φ)⟩

theorem abs_tsum_filledHigherGreen_quotient_distance_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (hnear : |t-s|≤1) (θ φ : AddCircle (2*Real.pi)) :
    |∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)|≤
      (∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
        |Real.log (dist (t,θ) (s,φ))|+
        Real.log (Real.exp 1+Real.pi)+Real.log 2+1 := by
  obtain ⟨ψ,hψ,hcoe⟩ := exists_short_circle_difference_representative θ φ
  have hterm (n : ℕ) : Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)=
      Real.cos (((n+2 : ℕ) : ℝ)*ψ) := by
    rw [← hcoe]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using circleCosine_nat_real (n+2) ψ
  simp_rw [hterm]
  have hn : ‖(ψ : AddCircle (2*Real.pi))‖=|ψ| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi≠0)).mpr
    simpa only [abs_of_pos (by positivity : 0<2*Real.pi),mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ)≠0)] using hψ
  have heDist : dist (t,θ) (s,φ)=
      dist (|t-s|,(ψ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))) := by
    rw [cylinder_short_angle_dist_eq (abs_nonneg _) hψ,Prod.dist_eq,Real.dist_eq,dist_eq_norm,← hcoe,hn]
  rw [heDist]
  exact abs_tsum_filledHigherGreen_direct_distance_bound hc hc1 hd ht hs hts hnear ψ hψ

theorem abs_log_argument_far_le_log_two {j θ : ℝ} (hj : 1≤j) :
    |Real.log ‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖|≤Real.log 2 := by
  have hprod : Real.exp 1*Real.exp (-1)=1 := by norm_num [← Real.exp_add]
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 : ℝ)) (Real.exp_pos (-1)).le
  have he : Real.exp (-1)≤1/2 := by nlinarith
  have hemono : Real.exp (-j)≤Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hz : ‖Complex.exp (⟨0,θ⟩ : ℂ)‖=1 := by rw [Complex.norm_exp]; simp
  have hl := radial_chord_lower (Real.exp_pos (-j)).le _ hz
  rw [← exp_radial_angle_factor] at hl
  have hx : 0<‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖ := by linarith
  have h := abs_log_le_of_two_sided_comparison hx (by norm_num : (0 : ℝ)<1)
    (by norm_num : (1 : ℝ)≤2) (by simpa only [mul_one] using log_argument_norm_le_two (by linarith : 0≤j))
    (by linarith : 1≤2*‖1-Complex.exp (⟨-j,θ⟩ : ℂ)‖)
  simpa only [Real.log_one,abs_zero,zero_add] using h

theorem abs_tsum_filledHigherGreen_far_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hfar : 1≤|t-s|) (θ : ℝ) :
    |∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Real.cos (((n+2 : ℕ) : ℝ)*θ)|≤
      (∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+Real.log 2+1 := by
  have hts : t≠s := by intro he; rw [he,sub_self,abs_zero] at hfar; linarith
  have hj : |t-s|≤t+s-2*a := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 := abs_log_argument_far_le_log_two (θ := θ) hfar
  have h2 := abs_log_argument_far_le_log_two (θ := θ) (hfar.trans hj)
  have hk := abs_tsum_filledHigherGreen_log_bound hc hc1 hd ht hs hts θ
  linarith

theorem abs_tsum_filledHigherGreen_global_quotient_log_bound {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (θ φ : AddCircle (2*Real.pi)) :
    |∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)|≤
      (∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
        |Real.log (dist (t,θ) (s,φ))|+
        Real.log (Real.exp 1+Real.pi)+Real.log 2+1 := by
  by_cases hn : |t-s|≤1
  · exact abs_tsum_filledHigherGreen_quotient_distance_bound hc hc1 hd ht hs hts hn θ φ
  · obtain ⟨ψ,hψ,hcoe⟩ := exists_short_circle_difference_representative θ φ
    have hterm (n : ℕ) : Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)=
        Real.cos (((n+2 : ℕ) : ℝ)*ψ) := by
      rw [← hcoe]
      simpa only [Nat.cast_add,Nat.cast_ofNat] using circleCosine_nat_real (n+2) ψ
    simp_rw [hterm]
    have hk := abs_tsum_filledHigherGreen_far_bound hc hc1 hd ht hs (le_of_not_ge hn) ψ
    have hC : 0≤Real.log (Real.exp 1+Real.pi) := Real.log_nonneg
      (by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos])
    linarith [abs_nonneg (Real.log (dist (t,θ) (s,φ)))]

theorem summable_filledHigherGreen_quotient {c d a t s : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) (θ φ : AddCircle (2*Real.pi)) :
    Summable (fun n : ℕ => filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
      Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)) := by
  obtain ⟨ψ,hψ,hcoe⟩ := exists_short_circle_difference_representative θ φ
  have hterm (n : ℕ) : Holder.circleCosine (2*Real.pi) (n+2) (θ-φ)=
      Real.cos (((n+2 : ℕ) : ℝ)*ψ) := by
    rw [← hcoe]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using circleCosine_nat_real (n+2) ψ
  simp_rw [hterm]
  exact (hasSum_filledHigherGreen_log_decomposition hc hc1 hd ht hs hts ψ).summable

end Steklov.Realization.Analytic
