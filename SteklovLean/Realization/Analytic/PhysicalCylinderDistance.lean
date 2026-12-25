module

public import SteklovLean.Realization.Analytic.PhysicalCylinderLogWeight

@[expose] public section

/-! Physical centre coordinates and the true quotient metric, with explicit
shortest-angle hypotheses for a single angular representative. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem physicalCentreCylinderProjection_dist_eq {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (x z : ℂ) (hang : |x.im-z.im|≤Real.pi*k) :
    dist (physicalCentreCylinderProjection k base x) (physicalCentreCylinderProjection k base z)=
      max |x.re-z.re| |x.im-z.im|/k := by
  have hr (a b c : ℝ) : (a+b/k)-(a+c/k)=(b-c)/k := by ring
  have ha : |(x.im-z.im)/k|≤|2*Real.pi|/2 := by
    rw [abs_div,abs_of_pos hk,abs_of_pos (by positivity : 0<2*Real.pi)]
    apply (div_le_iff₀ hk).mpr
    nlinarith
  have hn := (AddCircle.norm_coe_eq_abs_iff (p:=2*Real.pi) (x:=(x.im-z.im)/k)
    (by positivity : 2*Real.pi≠0)).mpr ha
  rw [Prod.dist_eq]
  change max (dist (base.1+x.re/k) (base.1+z.re/k))
    (dist ((base.2+x.im/k : ℝ) : AddCircle (2*Real.pi))
      ((base.2+z.im/k : ℝ) : AddCircle (2*Real.pi)))=_
  rw [Real.dist_eq,hr,dist_eq_norm,← AddCircle.coe_sub,hr,hn,
    abs_div,abs_div,abs_of_pos hk]
  exact max_div_div_right hk.le _ _

theorem physicalCentreCylinderProjection_dist_bounds {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (x z : ℂ) (hang : |x.im-z.im|≤Real.pi*k) :
    ‖x-z‖/(2*k)≤dist (physicalCentreCylinderProjection k base x) (physicalCentreCylinderProjection k base z) ∧
      dist (physicalCentreCylinderProjection k base x) (physicalCentreCylinderProjection k base z)≤‖x-z‖/k := by
  rw [physicalCentreCylinderProjection_dist_eq hk base x z hang]
  have hr : |x.re-z.re|≤‖x-z‖ := by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x-z)
  have hi : |x.im-z.im|≤‖x-z‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (x-z)
  have hu := Complex.norm_le_abs_re_add_abs_im (x-z)
  simp only [Complex.sub_re,Complex.sub_im] at hu
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0<2*k) hk).mpr
    have h1 := le_max_left |x.re-z.re| |x.im-z.im|
    have h2 := le_max_right |x.re-z.re| |x.im-z.im|
    nlinarith
  · exact div_le_div_of_nonneg_right (max_le hr hi) hk.le

theorem abs_log_le_of_scaled_distance {a k r : ℝ} (ha : 0<a) (hk : 0<k)
    (hl : a/(2*k)≤r) (hu : r≤a/k) :
    |Real.log r|≤|Real.log a|+|Real.log k|+Real.log 2 := by
  have hr : 0<r := (div_pos ha (by positivity : 0<2*k)).trans_le hl
  have hlo := Real.log_le_log (div_pos ha (by positivity : 0<2*k)) hl
  have hup := Real.log_le_log hr hu
  rw [Real.log_div ha.ne' (mul_pos (by norm_num) hk).ne',
    Real.log_mul (by norm_num : (2 : ℝ)≠0) hk.ne'] at hlo
  rw [Real.log_div ha.ne' hk.ne'] at hup
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log a),le_abs_self (Real.log a),
    neg_abs_le (Real.log k),le_abs_self (Real.log k),Real.log_nonneg (by norm_num : (1 : ℝ)≤2)]

theorem physicalCylinderLogWeight_local_le {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (x z : ℂ) (hne : x≠z) (hang : |x.im-z.im|≤Real.pi*k) :
    physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x) z≤
      |Real.log ‖x-z‖|+|Real.log k|+Real.log 2 := by
  have hb := physicalCentreCylinderProjection_dist_bounds hk base x z hang
  exact abs_log_le_of_scaled_distance (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hk hb.1 hb.2

theorem exists_physical_shortest_angular_shift {k : ℝ} (hk : 0<k) (x z : ℂ) :
    ∃ n : ℤ, |(x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im|≤Real.pi*k := by
  let L := 2*Real.pi*k
  let u := (x.im-z.im)/L
  let n : ℤ := -round u
  have hL : 0<L := by dsimp only [L]; positivity
  have he : (x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im-z.im=L*(u-(round u : ℝ)) := by
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
    dsimp only [n,u]
    push_cast
    field_simp
    <;> ring
  refine ⟨n, ?_⟩
  change |(x+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I).im-z.im|≤Real.pi*k
  rw [he,abs_mul,abs_of_pos hL]
  have hb := mul_le_mul_of_nonneg_left (abs_sub_round u) hL.le
  dsimp only [L] at hb
  linarith

theorem physicalCylinderLogWeight_local_le_all {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (x z : ℂ) (hang : |x.im-z.im|≤Real.pi*k) :
    physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x) z≤
      |Real.log ‖x-z‖|+|Real.log k|+Real.log 2 := by
  by_cases h : x=z
  · subst x
    simp only [physicalCylinderLogWeight,dist_self,Real.log_zero,abs_zero,sub_self,norm_zero,zero_add]
    positivity
  · exact physicalCylinderLogWeight_local_le hk base x z h hang

theorem exists_physicalCylinderLogWeight_shift_bound {k : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (x z : ℂ) :
    ∃ n : ℤ,
      |(x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im|≤Real.pi*k ∧
      physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x) z≤
        |Real.log ‖x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|+
          |Real.log k|+Real.log 2 := by
  obtain ⟨n,hn⟩ := exists_physical_shortest_angular_shift hk x z
  refine ⟨n,hn,?_⟩
  have hb := physicalCylinderLogWeight_local_le_all hk base
    (x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I) z hn
  rw [physicalCentreCylinderProjection_shift hk.ne'] at hb
  exact hb

theorem physical_shortest_shift_index_bound {k : ℝ} (hL : 3≤2*Real.pi*k)
    (x z : ℂ) (hx : ‖x‖≤2) (hz : ‖z‖≤2) (n : ℤ)
    (hn : |(x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im|≤Real.pi*k) :
    n∈Finset.Icc (-1 : ℤ) 1 := by
  have ha : |x.im-z.im|≤4 := by
    have h := abs_sub x.im z.im
    linarith [Complex.abs_im_le_norm x,Complex.abs_im_le_norm z]
  have hb : |(x.im-z.im)+(n : ℝ)*(2*Real.pi*k)|≤(2*Real.pi*k)/2 := by
    have he : (x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I).im-z.im=
        (x.im-z.im)+(n : ℝ)*(2*Real.pi*k) := by
      simp
      <;> ring
    rw [he] at hn
    convert hn using 1 <;> ring
  have hlo := (abs_le.mp ha).1
  have hhi := (abs_le.mp ha).2
  have hnl := (abs_le.mp hb).1
  have hnu := (abs_le.mp hb).2
  have hnup : (n : ℝ)<2 := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (by linarith : 0≤2*Real.pi*k)
    nlinarith
  have hnlo : (-2 : ℝ)<(n : ℝ) := by
    by_contra h
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt h) (by linarith : 0≤2*Real.pi*k)
    nlinarith
  have hu : n<2 := by exact_mod_cast hnup
  have hl : (-2 : ℤ)<n := by exact_mod_cast hnlo
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem physicalCylinderLogWeight_three_lifts_le {k : ℝ} (hk : 0<k)
    (hL : 3≤2*Real.pi*k) (base : ℝ×ℝ) (x z : ℂ) (hx : ‖x‖≤2) (hz : ‖z‖≤2) :
    physicalCylinderLogWeight k base (physicalCentreCylinderProjection k base x) z≤
      (∑ n∈Finset.Icc (-1 : ℤ) 1,
        |Real.log ‖x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|)+
      |Real.log k|+Real.log 2 := by
  obtain ⟨n,hn,hlog⟩ := exists_physicalCylinderLogWeight_shift_bound hk base x z
  have hmem := physical_shortest_shift_index_bound hL x z hx hz n hn
  have hsum : |Real.log ‖x+(((n : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|≤
      ∑ m∈Finset.Icc (-1 : ℤ) 1,
        |Real.log ‖x+(((m : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖| :=
    Finset.single_le_sum (f := fun m : ℤ =>
      |Real.log ‖x+(((m : ℝ)*(2*Real.pi*k) : ℝ) : ℂ)*Complex.I-z‖|)
      (fun m hm => abs_nonneg _) hmem
  linarith

end Steklov.Realization.Analytic
