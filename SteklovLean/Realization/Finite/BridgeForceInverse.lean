module

public import SteklovLean.Realization.Finite.BridgeForceMonotone
public import SteklovLean.Realization.Finite.BridgeFullHeightTrace
public import SteklovLean.Realization.Finite.BridgeSignedHalf

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1600000

theorem forced_reflect {χ : ℝ → ℝ} (he : ∀ x, χ (-x) = χ x)
    (half : Bool) (a k b c φ s sign : ℝ) (hs : |sign| = 1) :
    forcedRadius half χ a k b c φ (sign*s) = forcedRadius half χ a (sign*k) b c φ s := by
  have hr : rawRadius half a k (sign*s) φ = rawRadius half a (sign*k) s φ := by
    cases half
    · exact full_signed_radius a k s sign hs φ
    · exact signed_radius a k s φ sign hs
  unfold forcedRadius forceHeight
  rw [hr]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;> simp [h,force_W_even he]

theorem forced_positive_inverse {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {half : Bool} {a k b c φ r : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hφ : half = true → |φ| ≤ Real.pi/2)
    (hr : a*(Real.cosh 1 + 1) ≤ r) :
    let f := forcedRadius half χ a k b c φ
    ∃ s : ℝ, 1 < s ∧ f s = r ∧ a*Real.sinh s/2 ≤ deriv f s ∧
      |r-a*Real.cosh s| ≤ a^2*(10+|k|/4)+2*a*(|b|+|c|) ∧
      ∀ t : ℝ, 0 ≤ t → f t = r → t = s := by
  intro f
  have hd (t : ℝ) : |f t-a*Real.cosh t| ≤ a^2*(10+|k|/4)+2*a*(|b|+|c|) := by
    unfold f forcedRadius
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add (raw_radius_error half a k t φ hφ)
      (force_radial_shift hc he hs hn hm ha b c t φ))
  have hl (t : ℝ) : |f t-a*Real.cosh t| ≤ a/2 := by
    apply (hd t).trans
    have hk' : a*(10+|k|/4) ≤ 1/4 := by nlinarith [abs_nonneg k]
    nlinarith [mul_le_mul_of_nonneg_left hk' ha.le,mul_le_mul_of_nonneg_left hb ha.le]
  have hcore (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : f t < r := by
    have hh : Real.cosh t ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht,abs_one]; exact ht')
    nlinarith [(abs_le.mp (hl t)).2]
  have hcont : Continuous f :=
    (forced_radius_smooth hc half a k b c).continuous.comp (continuous_id.prodMk continuous_const)
  have hmono : StrictMonoOn f (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
    intro t ht
    have ht' : 1 ≤ t := interior_subset ht
    have hp := Real.sinh_pos_iff.mpr (show 0 < t by linarith)
    exact lt_of_lt_of_le (by positivity) (forced_deriv_lower hc he hs hn hm ha hk hb hφ ht')
  let u := r/a+1
  have hu : 1 ≤ u := by
    unfold u
    have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
    linarith [div_pos hr' ha]
  have htop : r ≤ f u := by
    have hu' := (Real.self_le_sinh_iff.mpr (show 0 ≤ u by linarith)).trans (Real.sinh_lt_cosh u).le
    have heq : a*u = r+a := by unfold u; field_simp
    nlinarith [(abs_le.mp (hl u)).1]
  obtain ⟨s,hsi,hfs⟩ := intermediate_value_Icc hu hcont.continuousOn
    (show r ∈ Icc (f 1) (f u) from ⟨(hcore 1 zero_le_one le_rfl).le,htop⟩)
  have hfar (t : ℝ) (ht : 0 ≤ t) (hft : f t = r) : 1 < t :=
    lt_of_not_ge (fun h => (hcore t ht h).ne hft)
  have hs' := hfar s (zero_le_one.trans hsi.1) hfs
  refine ⟨s,hs',hfs,forced_deriv_lower hc he hs hn hm ha hk hb hφ hs'.le,?_,?_⟩
  · rw [← hfs]; exact hd s
  · intro t ht hft
    exact hmono.injOn (hfar t ht hft).le hs'.le (hft.trans hfs.symm)

theorem forced_inverse {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {half : Bool} {a k b c φ r sign : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hφ : half = true → |φ| ≤ Real.pi/2)
    (hr : a*(Real.cosh 1 + 1) ≤ r) (hsg : |sign| = 1) :
    let f := forcedRadius half χ a k b c φ
    ∃ σ : ℝ, 1 < sign*σ ∧ f σ = r ∧
      |r-a*Real.cosh σ| ≤ a^2*(10+|k|/4)+2*a*(|b|+|c|) ∧
      (∀ t : ℝ, 0 ≤ sign*t → f t = r → t = σ) ∧
      ∀ B : ℝ → ℝ → ℝ, let Y := rawPoint half a k B σ φ + forceVector χ a b c σ φ
        Y 0 = r*Real.cos φ ∧ Y 1 = r*Real.sin φ := by
  intro f
  have hsk : |sign*k| = |k| := by rw [abs_mul,hsg,one_mul]
  obtain ⟨s,h1,h2,_,h3,h4⟩ := forced_positive_inverse hc he hs hn hm ha
    (show a*(14+3*|sign*k|/4) ≤ 1/4 by rwa [hsk]) hb hφ hr
  have hsq : sign*sign = 1 := by nlinarith [sq_abs sign]
  have hrad : f (sign*s) = r := (forced_reflect he half a k b c φ s sign hsg).trans h2
  refine ⟨sign*s,by rwa [← mul_assoc,hsq,one_mul],hrad,?_,?_,?_⟩
  · have hcos : Real.cosh (sign*s) = Real.cosh s := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsg with h | h <;> simp [h]
    rw [hcos]
    rwa [hsk] at h3
  · intro t ht hft
    have hu := h4 (sign*t) ht (by
      rw [← forced_reflect he half a k b c φ _ sign hsg,← mul_assoc,hsq,one_mul]
      exact hft)
    rw [← hu,← mul_assoc,hsq,one_mul]
  · intro B Y
    rw [← hrad]
    exact forced_horizontal half χ a k b c B (sign*s) φ

end SteklovLean.Realization.Finite.BridgeScale


