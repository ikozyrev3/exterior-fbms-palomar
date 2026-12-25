module

public import SteklovLean.Realization.Finite.GreenRegularizedModeC2
public import SteklovLean.Realization.Finite.UniformGeometryGreenC1

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The regularized first-mode second radial derivative is the regularized
coefficient minus the actual Jacobi potential times the original kernel. -/
theorem greenRegularizedRadialSecond_one_eq (c s t : ℝ) :
    greenRegularizedRadialSecond c 1 s t = robinGreenDirectRegularizedCoefficient c 1 t s -
      2 * radialSech t^2 * robinGreenCoefficient c 1 t s := by
  by_cases ht : t ≤ s
  · have hL := robinGreenLeftBranch_equation c 1 s t
    dsimp only [fourierJacobi,radialJacobi] at hL
    have hK := robinGreenLeftBranch_agrees c 1 ht
    unfold greenRegularizedRadialSecond robinGreenDirectRegularizedCoefficient
    rw [if_pos ht, hK, abs_of_nonpos (sub_nonpos.mpr ht)]
    simp only [Nat.cast_one, one_mul, neg_mul, neg_neg, div_one, one_pow]
    unfold radialSech
    norm_num at hL
    field_simp at hL ⊢
    nlinarith
  · have hn : ¬ t ≤ s := ht
    have ht : s ≤ t := (le_of_not_ge hn)
    have hR := robinGreenRightBranch_equation c 1 s t
    dsimp only [fourierJacobi,radialJacobi] at hR
    have hK := robinGreenRightBranch_agrees c 1 ht
    unfold greenRegularizedRadialSecond robinGreenDirectRegularizedCoefficient
    rw [if_neg hn, hK, abs_of_nonneg (sub_nonneg.mpr ht)]
    simp only [Nat.cast_one, one_mul, neg_mul, div_one, one_pow]
    unfold radialSech
    norm_num at hR
    field_simp at hR ⊢
    nlinarith

/-- The original first-mode second radial derivative is uniformly bounded
across the seam, independently of both heights and Robin parameter in
the physical half-cylinder. -/
theorem greenRegularizedRadialSecond_one_uniform_bound {c t s : ℝ}
    (hcHalf : 1/2 ≤ c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |greenRegularizedRadialSecond c 1 s t| ≤ 24 := by
  have hC0 := greenRegularizedFirstMode_amplitude_bound_of_half_le hcHalf hc1 ht hs
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hC0
  have hC : |robinGreenDirectRegularizedCoefficient c 1 t s| ≤ 15/2 := by linarith
  have hE0 : 0 ≤ Real.exp (-|t-s|) := (Real.exp_pos _).le
  have hE1 : Real.exp (-|t-s|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have he : robinGreenCoefficient c 1 t s = robinGreenDirectRegularizedCoefficient c 1 t s - Real.exp (-|t-s|)/2 := by
    unfold robinGreenDirectRegularizedCoefficient
    simp only [Nat.cast_one, neg_one_mul, one_mul]
    ring
  have hK : |robinGreenCoefficient c 1 t s| ≤ 8 := by
    rw [he]
    have hh := abs_sub (robinGreenDirectRegularizedCoefficient c 1 t s) (Real.exp (-|t-s|)/2)
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-|t-s|)/2)] at hh
    linarith
  have hw := abs_le.mp (radialW_abs_le_one t)
  have hsq : |radialSech t^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [radialSech_sq_add_radialW_sq t, sq_nonneg (radialW t)]
  rw [greenRegularizedRadialSecond_one_eq]
  calc
    _ ≤ |robinGreenDirectRegularizedCoefficient c 1 t s| + |2 * radialSech t^2 * robinGreenCoefficient c 1 t s| := abs_sub _ _
    _ ≤ 15/2 + 2*1*8 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hh := mul_le_mul hsq hK (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith
    _ ≤ _ := by norm_num

/-- The first-mode radial derivative is uniformly Lipschitz on the
physical half-line, including the source seam. -/
theorem greenRegularizedRadialDerivative_one_uniform_lipschitz {c t s u : ℝ}
    (hc : 0 < c) (hcHalf : 1/2 ≤ c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (hu : Real.artanh c ≤ u) :
    |greenRegularizedRadialDerivative c 1 s t - greenRegularizedRadialDerivative c 1 s u| ≤ 24*|t-u| := by
  have hb : ∀ x ∈ Ici (Real.artanh c), ‖deriv (greenRegularizedRadialDerivative c 1 s) x‖ ≤ 24 := by
    intro x hx
    rw [(greenRegularizedRadialDerivative_hasDerivAt hc hc1 hcrit 1 s x).deriv,Real.norm_eq_abs]
    exact greenRegularizedRadialSecond_one_uniform_bound hcHalf hc1 hx hs
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := greenRegularizedRadialDerivative c 1 s) (s := Ici (Real.artanh c))
    (fun x _ => (greenRegularizedRadialDerivative_hasDerivAt hc hc1 hcrit 1 s x).differentiableAt)
    hb (convex_Ici _) hu ht
  simpa only [Real.norm_eq_abs] using hh

/-- A uniform quadratic radial Taylor estimate for the actual first
regularized Fourier coefficient. -/
theorem greenRegularizedCoefficient_one_uniform_taylor {c t s : ℝ}
    (hc : 0 < c) (hcHalf : 1/2 ≤ c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |robinGreenDirectRegularizedCoefficient c 1 t s - robinGreenDirectRegularizedCoefficient c 1 s s -
      greenRegularizedRadialDerivative c 1 s s * (t-s)| ≤ 24*|t-s|^2 := by
  let h := t-s
  let f : ℝ → ℝ := fun z => robinGreenDirectRegularizedCoefficient c 1 (s+z*h) s -
      robinGreenDirectRegularizedCoefficient c 1 s s - greenRegularizedRadialDerivative c 1 s s * (z*h)
  let f' : ℝ → ℝ := fun z => (greenRegularizedRadialDerivative c 1 s (s+z*h) - greenRegularizedRadialDerivative c 1 s s)*h
  have hD : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' z) (Icc (0:ℝ) 1) z := by
    intro z _
    have hc' : HasDerivAt (fun z : ℝ => s+z*h) h z := by
      convert (hasDerivAt_id z).mul_const h |>.const_add s using 1 <;> simp
    have hf := (greenRegularizedCoefficient_hasDerivAt hc hc1 hcrit (n := 1) (by omega) s (s+z*h)).comp z hc'
    have hh : HasDerivAt (fun z : ℝ => greenRegularizedRadialDerivative c 1 s s * (z*h)) (greenRegularizedRadialDerivative c 1 s s*h) z :=
      by simpa using ((hasDerivAt_id z).mul_const h).const_mul (greenRegularizedRadialDerivative c 1 s s)
    dsimp [f, f']
    convert ((hf.sub_const (robinGreenDirectRegularizedCoefficient c 1 s s)).sub hh).hasDerivWithinAt using 1
    · rfl
    · ring
  have hb : ∀ z ∈ Ico (0:ℝ) 1, ‖f' z‖ ≤ 24*|h|^2 := by
    intro z hz
    have hz0 : 0 ≤ z := hz.1
    have hz1 : z ≤ 1 := hz.2.le
    have hfar : Real.artanh c ≤ s+z*h := by
      dsimp [h]
      nlinarith [mul_nonneg hz0 (sub_nonneg.mpr ht), mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hs)]
    have hdist : |(s+z*h)-s| ≤ |h| := by
      rw [show (s+z*h)-s = z*h by ring,abs_mul,abs_of_nonneg hz0]
      exact mul_le_of_le_one_left (abs_nonneg h) hz1
    have he := greenRegularizedRadialDerivative_one_uniform_lipschitz hc hcHalf hc1 hcrit hfar hs hs
    have he' : |greenRegularizedRadialDerivative c 1 s (s+z*h) - greenRegularizedRadialDerivative c 1 s s| ≤ 24*|h| :=
      he.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
    dsimp [f']
    rw [abs_mul]
    calc
      _ ≤ (24*|h|)*|h| := mul_le_mul_of_nonneg_right he' (abs_nonneg _)
      _ = _ := by ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hb
  simpa [f,h,Real.norm_eq_abs] using hh

/-- Uniform two-variable quadratic Taylor control for the exceptional
first mode, through the source, with the original Frechet derivative. -/
theorem greenRegularizedFirstMode_uniform_taylor {c t s θ : ℝ}
    (hc : 0 < c) (hcHalf : 1/2 ≤ c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) :
    |greenRegularizedHigherMode c 1 s (t,θ) - greenRegularizedHigherMode c 1 s (s,0) -
      fderiv ℝ (greenRegularizedHigherMode c 1 s) (s,0) (t-s,θ)| ≤
      56 * ‖((t-s,θ) : ℝ × ℝ)‖^2 := by
  have hrad := greenRegularizedCoefficient_one_uniform_taylor hc hcHalf hc1 hcrit ht hs
  have hamp := greenRegularizedFirstMode_amplitude_bound_of_half_le hcHalf hc1 ht hs
  have hcos : |Real.cos θ-1| ≤ θ^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have heval : fderiv ℝ (greenRegularizedHigherMode c 1 s) (s,0) (t-s,θ) =
      2*greenRegularizedRadialDerivative c 1 s s*(t-s) := by
    rw [(greenRegularizedFirstMode_hasFDerivAt hc hc1 hcrit s (s,0)).fderiv]
    simp [greenRegularizedFirstModeDerivative]
  have hmode (u v : ℝ) : greenRegularizedHigherMode c 1 s (u,v) =
      2*robinGreenDirectRegularizedCoefficient c 1 u s*Real.cos v := by
    unfold greenRegularizedHigherMode robinGreenDirectRegularizedCoefficient
    simp only [Nat.cast_one, one_mul, neg_one_mul, div_one]
    ring
  have hrepr : greenRegularizedHigherMode c 1 s (t,θ) - greenRegularizedHigherMode c 1 s (s,0) -
      fderiv ℝ (greenRegularizedHigherMode c 1 s) (s,0) (t-s,θ) =
      2*(robinGreenDirectRegularizedCoefficient c 1 t s - robinGreenDirectRegularizedCoefficient c 1 s s -
        greenRegularizedRadialDerivative c 1 s s*(t-s)) +
      (2*robinGreenDirectRegularizedCoefficient c 1 t s)*(Real.cos θ-1) := by
    rw [heval,hmode,hmode]
    simp only [Real.cos_zero,mul_one]
    ring
  rw [hrepr]
  have hh : |2*(robinGreenDirectRegularizedCoefficient c 1 t s - robinGreenDirectRegularizedCoefficient c 1 s s -
        greenRegularizedRadialDerivative c 1 s s*(t-s)) +
      (2*robinGreenDirectRegularizedCoefficient c 1 t s)*(Real.cos θ-1)| ≤
      48*|t-s|^2 + (15/2)*θ^2 := by
    calc
      _ ≤ |2*(robinGreenDirectRegularizedCoefficient c 1 t s - robinGreenDirectRegularizedCoefficient c 1 s s -
          greenRegularizedRadialDerivative c 1 s s*(t-s))| +
          |(2*robinGreenDirectRegularizedCoefficient c 1 t s)*(Real.cos θ-1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have hh := mul_le_mul hamp hcos (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 15)
        nlinarith
  have h1 : |t-s| ≤ ‖((t-s,θ) : ℝ × ℝ)‖ := by simpa [Real.norm_eq_abs] using norm_fst_le ((t-s,θ) : ℝ × ℝ)
  have h2 : |θ| ≤ ‖((t-s,θ) : ℝ × ℝ)‖ := by simpa [Real.norm_eq_abs] using norm_snd_le ((t-s,θ) : ℝ × ℝ)
  have h1sq := (sq_le_sq₀ (abs_nonneg (t-s)) (norm_nonneg _)).2 h1
  have h2sq := (sq_le_sq₀ (abs_nonneg θ) (norm_nonneg _)).2 h2
  rw [sq_abs] at h2sq
  nlinarith

end SteklovLean.Realization.Finite


