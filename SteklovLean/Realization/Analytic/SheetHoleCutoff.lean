module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import SteklovLean.Realization.Analytic.HalfAnnulusLimit

@[expose] public section

/-! For the uniqueness part of lem:sheet: a cutoff around one hole, periodic in the angle, and its gradient term in Green's
formula as a shell integral in flat coordinates. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- The representative of an angle in `[-π, π]`. -/
def wrap (x : ℝ) : ℝ := x - 2 * Real.pi * round (x / (2 * Real.pi))

theorem wrap_add (x : ℝ) : wrap (x + 2 * Real.pi) = wrap x := by
  have h : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + (1 : ℤ) := by
    push_cast
    field_simp
  unfold wrap
  rw [h, round_add_intCast]
  push_cast
  ring

theorem abs_wrap_le_shift (x : ℝ) (n : ℤ) : |wrap x| ≤ |x - 2 * Real.pi * n| := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h := mul_le_mul_of_nonneg_left (round_le (x / (2 * Real.pi)) n) hπ.le
  have e (m : ℤ) : 2 * Real.pi * |x / (2 * Real.pi) - m| = |x - 2 * Real.pi * m| := by
    rw [← abs_of_pos hπ, ← abs_mul, abs_of_pos hπ]
    congr 1
    field_simp
  rw [e, e] at h
  exact h

theorem abs_wrap_sub (x y : ℝ) : |wrap x| - |y - x| ≤ |wrap y| := by
  have h := abs_wrap_le_shift x (round (y / (2 * Real.pi)))
  have h2 : |x - 2 * Real.pi * round (y / (2 * Real.pi))| ≤ |y - x| + |wrap y| := by
    have := abs_sub_le (x - 2 * Real.pi * round (y / (2 * Real.pi))) (wrap y) 0
    rw [sub_zero, sub_zero] at this
    refine this.trans (le_of_eq ?_)
    unfold wrap
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  linarith

theorem wrap_eventually {x : ℝ} (hx : |wrap x| < Real.pi) :
    ∀ᶠ y in 𝓝 x, wrap y = y - 2 * Real.pi * round (x / (2 * Real.pi)) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have ho : ∀ᶠ y in 𝓝 x, |y - 2 * Real.pi * round (x / (2 * Real.pi))| < Real.pi :=
    ((continuous_id.sub continuous_const).abs.continuousAt (x := x)).eventually (gt_mem_nhds hx)
  filter_upwards [ho] with y hy
  have h : round (y / (2 * Real.pi)) = round (x / (2 * Real.pi)) := by
    rw [round_eq, Int.floor_eq_iff]
    have e : y / (2 * Real.pi) * (2 * Real.pi) = y := by field_simp
    rw [abs_lt] at hy
    constructor
    · by_contra hc
      nlinarith [not_le.mp hc]
    · by_contra hc
      nlinarith [not_lt.mp hc]
  rw [wrap, h]

theorem wrap_of_abs_lt {x : ℝ} (hx : |x| < Real.pi) : wrap x = x := by
  have h : round (x / (2 * Real.pi)) = 0 := by
    have hπ : 0 < 2 * Real.pi := by positivity
    have e : x / (2 * Real.pi) * (2 * Real.pi) = x := by field_simp
    rw [round_eq, Int.floor_eq_iff]
    rw [abs_lt] at hx
    push_cast
    constructor
    · by_contra hc
      nlinarith [not_le.mp hc]
    · by_contra hc
      nlinarith [not_lt.mp hc]
  rw [wrap, h]
  simp

/-- Distance to the hole centre `(a, c)` on the sheet, in the coordinates `(t, θ)`. -/
def holeDist (a c : ℝ) (p : ℝ × ℝ) : ℝ := √((p.1 - a) ^ 2 + wrap (p.2 - c) ^ 2)

/-- The radial cutoff in flat coordinates: `0` for `|z| ≤ S`, `1` for `|z| ≥ S + ε`. -/
def flatCut (S ε : ℝ) (z : ℝ × ℝ) : ℝ := Real.smoothTransition ((√(z.1 ^ 2 + z.2 ^ 2) - S) / ε)

/-- The cutoff around one hole. -/
def holeCut (S ε a c : ℝ) (p : ℝ × ℝ) : ℝ := Real.smoothTransition ((holeDist a c p - S) / ε)

section flat
variable {S ε : ℝ}

theorem flat_radius_hasFDerivAt {z : ℝ × ℝ} (hz : 0 < √(z.1 ^ 2 + z.2 ^ 2)) :
    HasFDerivAt (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) ((z.1 / √(z.1 ^ 2 + z.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (z.2 / √(z.1 ^ 2 + z.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2 |>.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2)
    refine h.congr_fderiv ?_
    ext <;> simp
  refine (h1.sqrt (Real.sqrt_pos.mp hz).ne').congr_fderiv ?_
  ext <;> simp <;> field_simp

theorem flatCut_contDiffAt (hS : 0 < S) (hε : 0 < ε) (z : ℝ × ℝ) : ContDiffAt ℝ 1 (flatCut S ε) z := by
  have hc : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  rcases lt_or_ge (√(z.1 ^ 2 + z.2 ^ 2)) S with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  · have hp : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := (Real.sqrt_pos.mp (hS.trans_le h)).ne'
    have h1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2)) z :=
      ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hp
    exact Real.smoothTransition.contDiff.contDiffAt.comp z ((h1.sub contDiffAt_const).div_const ε)

theorem flatCut_fderiv (hS : 0 < S) (hε : 0 < ε) (z e : ℝ × ℝ) : fderiv ℝ (flatCut S ε) z e =
    shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * ((z.1 * e.1 + z.2 * e.2) / √(z.1 ^ 2 + z.2 ^ 2)) := by
  have hc : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  rcases lt_or_ge (√(z.1 ^ 2 + z.2 ^ 2)) S with h | h
  · have he : flatCut S ε =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    rw [he.fderiv_eq, shellWeight_zero hε (Or.inl h.le)]
    simp
  · have hd := (shellCutoff_hasDerivAt S ε (√(z.1 ^ 2 + z.2 ^ 2))).comp_hasFDerivAt z
      (flat_radius_hasFDerivAt (hS.trans_le h))
    have hd' : fderiv ℝ (flatCut S ε) z = _ := hd.fderiv
    rw [hd']
    simp
    ring

end flat

section hole
variable {S ε a c : ℝ}

theorem holeCut_periodic (S ε a c t θ : ℝ) : holeCut S ε a c (t, θ + 2 * Real.pi) = holeCut S ε a c (t, θ) := by
  unfold holeCut holeDist
  rw [show θ + 2 * Real.pi - c = θ - c + 2 * Real.pi by ring, wrap_add]

theorem holeCut_zero (hε : 0 < ε) {p : ℝ × ℝ} (hp : holeDist a c p ≤ S) : holeCut S ε a c p = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem holeCut_one (hε : 0 < ε) {p : ℝ × ℝ} (hp : S + ε ≤ holeDist a c p) : holeCut S ε a c p = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith))

theorem abs_wrap_le_holeDist (a c : ℝ) (p : ℝ × ℝ) : |wrap (p.2 - c)| ≤ holeDist a c p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 - a)])

theorem abs_height_le_holeDist (a c : ℝ) (p : ℝ × ℝ) : |p.1 - a| ≤ holeDist a c p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (wrap (p.2 - c))])

theorem holeDist_of_abs_lt {p : ℝ × ℝ} (hp : |p.2 - c| < Real.pi) :
    holeDist a c p = √((p.1 - a) ^ 2 + (p.2 - c) ^ 2) := by
  unfold holeDist
  rw [wrap_of_abs_lt hp]

/-- Away from the opposite angle the cutoff is a translate of the flat one. -/
theorem holeCut_eventually {p : ℝ × ℝ} (hp : |wrap (p.2 - c)| < Real.pi) : holeCut S ε a c =ᶠ[𝓝 p]
    fun q => flatCut S ε (q.1 - a, q.2 - c - 2 * Real.pi * round ((p.2 - c) / (2 * Real.pi))) := by
  have h : Tendsto (fun q : ℝ × ℝ => q.2 - c) (𝓝 p) (𝓝 (p.2 - c)) := by
    have : Continuous fun q : ℝ × ℝ => q.2 - c := by fun_prop
    exact this.continuousAt
  filter_upwards [h.eventually (wrap_eventually hp)] with q hq
  unfold holeCut holeDist flatCut
  rw [hq]

theorem holeCut_contDiff (hS : 0 < S) (hε : 0 < ε) (hπ : S + ε < Real.pi) : ContDiff ℝ 1 (holeCut S ε a c) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge |wrap (p.2 - c)| Real.pi with h | h
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (holeCut_eventually h)
    exact (flatCut_contDiffAt hS hε _).comp p
      ((contDiffAt_fst.sub contDiffAt_const).prodMk ((contDiffAt_snd.sub contDiffAt_const).sub contDiffAt_const))
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous fun q : ℝ × ℝ => |q.2 - c - (p.2 - c)| := by fun_prop
    have h0 : |p.2 - c - (p.2 - c)| < Real.pi - (S + ε) := by
      rw [sub_self, abs_zero]
      linarith
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with q hq
    refine holeCut_one hε (le_trans ?_ (abs_wrap_le_holeDist a c q))
    linarith [abs_wrap_sub (p.2 - c) (q.2 - c)]

theorem holeCut_fderiv (hS : 0 < S) (hε : 0 < ε) {p : ℝ × ℝ} (hp : |p.2 - c| < Real.pi) (e : ℝ × ℝ) :
    fderiv ℝ (holeCut S ε a c) p e = shellWeight S ε (√((p.1 - a) ^ 2 + (p.2 - c) ^ 2)) *
      (((p.1 - a) * e.1 + (p.2 - c) * e.2) / √((p.1 - a) ^ 2 + (p.2 - c) ^ 2)) := by
  have hc : Continuous fun q : ℝ × ℝ => |q.2 - c| := by fun_prop
  have he : holeCut S ε a c =ᶠ[𝓝 p] fun q => flatCut S ε (q - (a, c)) := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    unfold holeCut flatCut
    rw [holeDist_of_abs_lt hq]
    rfl
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := flatCut S ε) (x := p) (-(a, c))
  simp only [← sub_eq_add_neg] at h
  rw [he.fderiv_eq, h, flatCut_fderiv hS hε]
  rfl

/-- The flux integrand in flat coordinates around the hole. -/
def flatFlux (ρ : ℝ → ℝ) (W1 W2 : ℝ × ℝ → ℝ) (a c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ρ (a + z.1) * ((z.1 * W1 (a + z.1, c + z.2) + z.2 * W2 (a + z.1, c + z.2)) / √(z.1 ^ 2 + z.2 ^ 2))

theorem halfAnnulus_isCompact (R R0 : ℝ) : IsCompact (halfAnnulus R R0) := by
  have hc : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hcl : IsClosed (halfAnnulus R R0) :=
    (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R0) R0 ×ˢ Icc (-R0) R0)).of_isClosed_subset hcl fun z hz => ?_
  have h1 : |z.1| ≤ R0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hz.2.2
  have h2 : |z.2| ≤ R0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hz.2.2
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- **The gradient term of one hole** is the flat shell integral. -/
theorem holeCut_flux {S0 T1 : ℝ} (hS : 0 < S) (hε : 0 < ε) (hS0 : S + ε ≤ S0) (hπ : S0 < Real.pi) (hT : a + S0 ≤ T1)
    {ρ : ℝ → ℝ} {W1 W2 : ℝ × ℝ → ℝ} (hW1 : ∀ t θ, W1 (t, θ + 2 * Real.pi) = W1 (t, θ))
    (hW2 : ∀ t θ, W2 (t, θ + 2 * Real.pi) = W2 (t, θ)) (hF : ContinuousOn (flatFlux ρ W1 W2 a c) (halfAnnulus S S0)) :
    ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (fderiv ℝ (holeCut S ε a c) (t, θ) (1, 0) * W1 (t, θ) +
      fderiv ℝ (holeCut S ε a c) (t, θ) (0, 1) * W2 (t, θ)) =
      ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * flatFlux ρ W1 W2 a c z := by
  have hpi := Real.pi_pos
  let G : ℝ × ℝ → ℝ := fun z => shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * flatFlux ρ W1 W2 a c z
  have hGz {z : ℝ × ℝ} (hz : z ∉ halfAnnulus S S0) (h0 : 0 ≤ z.1) : G z = 0 := by
    have : √(z.1 ^ 2 + z.2 ^ 2) ≤ S ∨ S + ε ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
      by_contra hn
      rw [not_or, not_le, not_le] at hn
      exact hz ⟨h0, hn.1.le, hn.2.le.trans hS0⟩
    simp only [G]
    rw [shellWeight_zero hε this, zero_mul]
  have hr : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hi : IntegrableOn G (halfAnnulus S S0) :=
    (((shellWeight_continuous S ε).comp hr).continuousOn.mul hF).integrableOn_compact (halfAnnulus_isCompact S S0)
  have hbox : MeasurableSet (Ioc 0 (T1 - a) ×ˢ Ioc (-Real.pi) Real.pi) := measurableSet_Ioc.prod measurableSet_Ioc
  have hib : IntegrableOn G (Ioc 0 (T1 - a) ×ˢ Ioc (-Real.pi) Real.pi) (volume.prod volume) :=
    hi.of_forall_diff_eq_zero hbox fun z hz => hGz hz.2 hz.1.1.1.le
  -- one height
  have hline (t : ℝ) : ∫ θ in 0..(2 * Real.pi), ρ t * (fderiv ℝ (holeCut S ε a c) (t, θ) (1, 0) * W1 (t, θ) +
      fderiv ℝ (holeCut S ε a c) (t, θ) (0, 1) * W2 (t, θ)) = ∫ y in (-Real.pi)..Real.pi, G (t - a, y) := by
    have hper : Function.Periodic (fun θ => ρ t * (fderiv ℝ (holeCut S ε a c) (t, θ) (1, 0) * W1 (t, θ) +
        fderiv ℝ (holeCut S ε a c) (t, θ) (0, 1) * W2 (t, θ))) (2 * Real.pi) := by
      intro θ
      have hf : fderiv ℝ (holeCut S ε a c) (t, θ + 2 * Real.pi) = fderiv ℝ (holeCut S ε a c) (t, θ) := by
        have h := fderiv_comp_add_right (𝕜 := ℝ) (f := holeCut S ε a c) (x := (t, θ)) ((0 : ℝ), 2 * Real.pi)
        have e : (fun x : ℝ × ℝ => holeCut S ε a c (x + ((0 : ℝ), 2 * Real.pi))) = holeCut S ε a c := by
          funext x
          have := holeCut_periodic S ε a c x.1 x.2
          rw [show x + ((0 : ℝ), 2 * Real.pi) = (x.1, x.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
          exact this
        rw [e] at h
        rw [show (t, θ + 2 * Real.pi) = (t, θ) + ((0 : ℝ), 2 * Real.pi) from Prod.ext (add_zero _).symm rfl]
        exact h.symm
      simp only [hf, hW1, hW2]
    have h1 := hper.intervalIntegral_add_eq 0 (c - Real.pi)
    rw [zero_add] at h1
    rw [h1, show c - Real.pi + 2 * Real.pi = c + Real.pi by ring, show c - Real.pi = c + -Real.pi by ring,
      ← intervalIntegral.integral_comp_add_left]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume Real.pi] with y hy hm
    rw [uIoc_of_le (by linarith)] at hm
    have hlt : |c + y - c| < Real.pi := by
      rw [add_sub_cancel_left, abs_lt]
      exact ⟨hm.1, lt_of_le_of_ne hm.2 hy⟩
    rw [holeCut_fderiv hS hε (p := (t, c + y)) hlt, holeCut_fderiv hS hε (p := (t, c + y)) hlt]
    simp only [G, flatFlux, add_sub_cancel_left, add_sub_cancel]
    ring
  simp only [hline]
  rw [show (∫ t in a..T1, ∫ y in (-Real.pi)..Real.pi, G (t - a, y)) = ∫ x in 0..(T1 - a), ∫ y in (-Real.pi)..Real.pi, G (x, y) by
    rw [intervalIntegral.integral_comp_sub_right (fun x => ∫ y in (-Real.pi)..Real.pi, G (x, y)) a, sub_self]]
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp only [intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi)]
  have hprod : ∫ z in Ioc 0 (T1 - a) ×ˢ Ioc (-Real.pi) Real.pi, G z =
      ∫ x in Ioc 0 (T1 - a), ∫ y in Ioc (-Real.pi) Real.pi, G (x, y) := setIntegral_prod G hib
  rw [← hprod]
  refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_lt measurable_const measurable_fst)
    (fun z hz => hz.1.1) fun z hz => ?_).symm
  refine hGz (fun hA => hz.2 ?_) (le_of_lt hz.1)
  have h1 : |z.1| ≤ S0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hA.2.2
  have h2 : |z.2| ≤ S0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hA.2.2
  rw [abs_le] at h1 h2
  exact ⟨⟨hz.1, by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩


end hole

end Steklov.Realization.Analytic
