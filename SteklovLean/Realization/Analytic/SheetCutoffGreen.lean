module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-! For the uniqueness part of lem:sheet: Green's formula on a half strip with a cutoff. The cutoff vanishes near the holes
and at the end, so only the rectangle divergence theorem is needed. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- Derivative in the height, one-sided at the boundary `t = a`. -/
def radialD (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := derivWithin (fun t => u (t, q.2)) (Ici a) q.1

/-- Derivative in the angle. -/
def angularD (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun θ => u (q.1, θ)) q.2

/-- `u_tt + u_θθ + b u_t + V u`. -/
def cylinderOp (b V : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => u (t, p.2)) s) p.1 + deriv (fun φ => deriv (fun θ => u (p.1, θ)) φ) p.2 +
    b p.1 * deriv (fun t => u (t, p.2)) p.1 + V p.1 * u p

/-- `u` is `C¹` up to the boundary at `p`, and `C²` if `p` is an interior point. The field `lines` says that the derivatives
exist near `p`, so that `radialD` and `angularD` are derivatives there and not default values. -/
structure RegularAt (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop where
  value : ContinuousWithinAt u {q | a ≤ q.1} p
  radial : ContinuousWithinAt (radialD a u) {q | a ≤ q.1} p
  angular : ContinuousWithinAt (angularD u) {q | a ≤ q.1} p
  interior : a < p.1 → ContDiffAt ℝ 2 u p
  lines : ∀ᶠ q in 𝓝[{q | a ≤ q.1}] p, DifferentiableWithinAt ℝ (fun t => u (t, q.2)) (Ici a) q.1 ∧
    DifferentiableAt ℝ (fun θ => u (q.1, θ)) q.2

/-- The two components of `u ∇v - v ∇u`. -/
def crossRadial (a : ℝ) (u v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u q * radialD a v q - v q * radialD a u q
def crossAngular (u v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u q * angularD v q - v q * angularD u q

section interior
variable {a : ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem line_t (p : ℝ × ℝ) : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
  (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)

theorem line_θ (p : ℝ × ℝ) : HasDerivAt (fun θ : ℝ => (p.1, θ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
  (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)

theorem radialD_eventually (hp : a < p.1) (hu : ContDiffAt ℝ 2 u p) :
    radialD a u =ᶠ[𝓝 p] fun q => fderiv ℝ u q (1, 0) := by
  have h1 : ∀ᶠ q in 𝓝 p, a < q.1 := continuousAt_fst.eventually (lt_mem_nhds hp)
  have h2 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q := hu.eventually (by simp)
  filter_upwards [h1, h2] with q hq hc
  unfold radialD
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hq)]
  exact ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 (line_t q)).deriv

theorem angularD_eventually (hu : ContDiffAt ℝ 2 u p) : angularD u =ᶠ[𝓝 p] fun q => fderiv ℝ u q (0, 1) := by
  have h2 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q := hu.eventually (by simp)
  filter_upwards [h2] with q hc
  exact ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 (line_θ q)).deriv

theorem fderiv_apply_differentiableAt (hu : ContDiffAt ℝ 2 u p) (e : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => fderiv ℝ u q e) p :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const e)

theorem radialD_differentiableAt (hp : a < p.1) (hu : ContDiffAt ℝ 2 u p) : DifferentiableAt ℝ (radialD a u) p :=
  (fderiv_apply_differentiableAt hu _).congr_of_eventuallyEq (radialD_eventually hp hu)

theorem angularD_differentiableAt (hu : ContDiffAt ℝ 2 u p) : DifferentiableAt ℝ (angularD u) p :=
  (fderiv_apply_differentiableAt hu _).congr_of_eventuallyEq (angularD_eventually hu)

theorem radialD_eq (hp : a < p.1) : radialD a u p = deriv (fun t => u (t, p.2)) p.1 :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hp)

theorem radialD_line (hp : a < p.1) (hu : ContDiffAt ℝ 2 u p) :
    HasDerivAt (fun t => radialD a u (t, p.2)) (deriv (fun s => deriv (fun t => u (t, p.2)) s) p.1) p.1 := by
  have h := ((radialD_differentiableAt hp hu).hasFDerivAt.comp_hasDerivAt p.1 (line_t p)).differentiableAt.hasDerivAt
  have he : (fun t => radialD a u (t, p.2)) =ᶠ[𝓝 p.1] fun s => deriv (fun t => u (t, p.2)) s := by
    filter_upwards [lt_mem_nhds hp] with s hs
    exact radialD_eq (p := (s, p.2)) hs
  have h' : HasDerivAt (fun t => radialD a u (t, p.2)) (deriv (fun t => radialD a u (t, p.2)) p.1) p.1 := h
  rwa [he.deriv_eq] at h'

theorem angularD_line (hu : ContDiffAt ℝ 2 u p) :
    HasDerivAt (fun θ => angularD u (p.1, θ)) (deriv (fun φ => deriv (fun θ => u (p.1, θ)) φ) p.2) p.2 := by
  have h := ((angularD_differentiableAt hu).hasFDerivAt.comp_hasDerivAt p.2 (line_θ p)).differentiableAt.hasDerivAt
  exact h

theorem value_line_t (hp : a < p.1) (hu : ContDiffAt ℝ 2 u p) :
    HasDerivAt (fun t => u (t, p.2)) (radialD a u p) p.1 := by
  rw [radialD_eq hp]
  exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 (line_t p)).differentiableAt.hasDerivAt

theorem value_line_θ (hu : ContDiffAt ℝ 2 u p) : HasDerivAt (fun θ => u (p.1, θ)) (angularD u p) p.2 :=
  ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 (line_θ p)).differentiableAt.hasDerivAt

end interior

/-- Divergence theorem on `[a, T] × [0, L]` for a field that is periodic in the angle and vanishes at both heights. -/
theorem strip_divergence_zero {a T L : ℝ} (haT : a ≤ T) (hL : 0 ≤ L) (P Q D : ℝ × ℝ → ℝ)
    (hP : ContinuousOn P (Icc a T ×ˢ Icc 0 L)) (hQ : ContinuousOn Q (Icc a T ×ˢ Icc 0 L))
    (hD : ContinuousOn D (Icc a T ×ˢ Icc 0 L)) (hPd : ∀ p : ℝ × ℝ, a < p.1 → DifferentiableAt ℝ P p)
    (hQd : ∀ p : ℝ × ℝ, a < p.1 → DifferentiableAt ℝ Q p)
    (hdiv : ∀ p : ℝ × ℝ, a < p.1 → deriv (fun t => P (t, p.2)) p.1 + deriv (fun θ => Q (p.1, θ)) p.2 = D p)
    (hPa : ∀ θ, P (a, θ) = 0) (hPT : ∀ θ, P (T, θ) = 0) (hper : ∀ t, Q (t, L) = Q (t, 0)) :
    ∫ t in a..T, ∫ θ in 0..L, D (t, θ) = 0 := by
  have he (p : ℝ × ℝ) (hp : a < p.1) : fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) = D p := by
    rw [← hdiv p hp]
    exact congrArg₂ (· + ·) ((hPd p hp).hasFDerivAt.comp_hasDerivAt p.1 (line_t p)).deriv.symm
      ((hQd p hp).hasFDerivAt.comp_hasDerivAt p.2 (line_θ p)).deriv.symm
  have hnull : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ a := by
    have h : ∀ᵐ t : ℝ ∂volume, t ≠ a := Measure.ae_ne volume a
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hi : IntegrableOn (fun p => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) (uIcc a T ×ˢ uIcc 0 L) := by
    rw [uIcc_of_le haT, uIcc_of_le hL]
    refine (hD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc), ae_restrict_of_ae hnull] with p hp hn
    exact (he p (lt_of_le_of_ne hp.1.1 (Ne.symm hn))).symm
  have h := integral2_divergence_prod_of_hasFDerivAt_off_countable P Q (fderiv ℝ P) (fderiv ℝ Q) a 0 T L ∅
    countable_empty (by rwa [uIcc_of_le haT, uIcc_of_le hL]) (by rwa [uIcc_of_le haT, uIcc_of_le hL])
    (fun p hp => (hPd p (by have := hp.1.1.1; rwa [min_eq_left haT] at this)).hasFDerivAt)
    (fun p hp => (hQd p (by have := hp.1.1.1; rwa [min_eq_left haT] at this)).hasFDerivAt) hi
  simp only [hPa, hPT, hper, sub_self, intervalIntegral.integral_zero, add_zero] at h
  refine Eq.trans ?_ h
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le haT] at ht
  exact intervalIntegral.integral_congr fun θ _ => (he (t, θ) ht.1).symm

theorem cutoff_eventually_fderiv {ζ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ∀ᶠ q in 𝓝 p, ζ q = 0) (e : ℝ × ℝ) :
    ∀ᶠ q in 𝓝 p, fderiv ℝ ζ q e = 0 := by
  filter_upwards [h.eventually_nhds] with q hq
  have : ζ =ᶠ[𝓝 q] fun _ => 0 := hq
  rw [this.fderiv_eq]
  simp

/-- The integrand of the cutoff Green formula is continuous up to the boundary. -/
theorem cutoff_integrand_continuousOn {a : ℝ} {ρ : ℝ → ℝ} (hρc : Continuous ρ) {ζ u v f g : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hreg : ∀ p : ℝ × ℝ, a ≤ p.1 → (∀ᶠ q in 𝓝 p, ζ q = 0) ∨ (RegularAt a u p ∧ RegularAt a v p ∧
      ContinuousWithinAt f {q | a ≤ q.1} p ∧ ContinuousWithinAt g {q | a ≤ q.1} p)) :
    ContinuousOn (fun q : ℝ × ℝ => ρ q.1 * (fderiv ℝ ζ q (1, 0) * crossRadial a u v q +
      fderiv ℝ ζ q (0, 1) * crossAngular u v q + ζ q * (u q * g q - v q * f q))) {q | a ≤ q.1} := by
  have hζd (e : ℝ × ℝ) : Continuous (fun p => fderiv ℝ ζ p e) :=
    (hζ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  intro p hp
  rcases hreg p hp with h | ⟨hu, hv, hf, hg⟩
  · have h1 := cutoff_eventually_fderiv h (1, 0)
    have h2 := cutoff_eventually_fderiv h (0, 1)
    refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds ((h.and (h1.and h2)).mono fun q hq => by simp [hq.1, hq.2.1, hq.2.2]))
      (by simp [h.self_of_nhds, h1.self_of_nhds, h2.self_of_nhds])
  · exact (hρc.comp continuous_fst).continuousWithinAt.mul
      ((((hζd _).continuousWithinAt.mul ((hu.value.mul hv.radial).sub (hv.value.mul hu.radial))).add
        ((hζd _).continuousWithinAt.mul ((hu.value.mul hv.angular).sub (hv.value.mul hu.angular)))).add
        (hζ.continuous.continuousWithinAt.mul ((hu.value.mul hg).sub (hv.value.mul hf))))

/-- **Green's formula with a cutoff.** `ζ` vanishes near all points where `u` or `v` is not regular, and at height `T`. -/
theorem cutoff_green {a T : ℝ} (haT : a ≤ T) {ρ b V : ℝ → ℝ} (hρ : ∀ t, HasDerivAt ρ (ρ t * b t) t) {ζ u v f g : ℝ × ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζT : ∀ θ, ζ (T, θ) = 0)
    (hreg : ∀ p : ℝ × ℝ, a ≤ p.1 → (∀ᶠ q in 𝓝 p, ζ q = 0) ∨ (RegularAt a u p ∧ RegularAt a v p ∧
      ContinuousWithinAt f {q | a ≤ q.1} p ∧ ContinuousWithinAt g {q | a ≤ q.1} p))
    (heq : ∀ p : ℝ × ℝ, a < p.1 → ζ p = 0 ∨ (cylinderOp b V u p = f p ∧ cylinderOp b V v p = g p))
    (hbd : ∀ θ, ζ (a, θ) = 0 ∨ (radialD a u (a, θ) = 0 ∧ radialD a v (a, θ) = 0))
    (hζp : ∀ t θ, ζ (t, θ + 2 * Real.pi) = ζ (t, θ)) (hup : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hvp : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) :
    ∫ t in a..T, ∫ θ in 0..(2 * Real.pi), ρ t * (fderiv ℝ ζ (t, θ) (1, 0) * crossRadial a u v (t, θ) +
      fderiv ℝ ζ (t, θ) (0, 1) * crossAngular u v (t, θ) + ζ (t, θ) * (u (t, θ) * g (t, θ) - v (t, θ) * f (t, θ))) = 0 := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hζd (e : ℝ × ℝ) : Continuous (fun p => fderiv ℝ ζ p e) :=
    (hζ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hzero {p : ℝ × ℝ} (h : ∀ᶠ q in 𝓝 p, ζ q = 0) (e : ℝ × ℝ) : ∀ᶠ q in 𝓝 p, fderiv ℝ ζ q e = 0 := by
    filter_upwards [h.eventually_nhds] with q hq
    have : ζ =ᶠ[𝓝 q] fun _ => 0 := hq
    rw [this.fderiv_eq]
    simp
  have hang (w : ℝ × ℝ → ℝ) (hw : ∀ t θ, w (t, θ + 2 * Real.pi) = w (t, θ)) (t : ℝ) :
      angularD w (t, 2 * Real.pi) = angularD w (t, 0) := by
    have h := deriv_comp_add_const (fun θ => w (t, θ)) (2 * Real.pi) 0
    simp only [hw, zero_add] at h
    exact h.symm
  refine strip_divergence_zero (P := fun q => ζ q * (ρ q.1 * crossRadial a u v q))
    (Q := fun q => ζ q * (ρ q.1 * crossAngular u v q))
    (D := fun q => ρ q.1 * (fderiv ℝ ζ q (1, 0) * crossRadial a u v q + fderiv ℝ ζ q (0, 1) * crossAngular u v q +
      ζ q * (u q * g q - v q * f q))) haT (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    refine ContinuousWithinAt.mono (t := {q : ℝ × ℝ | a ≤ q.1}) ?_ fun q hq => hq.1.1
    rcases hreg p hp.1.1 with h | ⟨hu, hv, -, -⟩
    · refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h.mono fun q hq => by simp [hq])) (by simp [h.self_of_nhds])
    · exact hζ.continuous.continuousWithinAt.mul ((hρc.comp continuous_fst).continuousWithinAt.mul
        ((hu.value.mul hv.radial).sub (hv.value.mul hu.radial)))
  · intro p hp
    refine ContinuousWithinAt.mono (t := {q : ℝ × ℝ | a ≤ q.1}) ?_ fun q hq => hq.1.1
    rcases hreg p hp.1.1 with h | ⟨hu, hv, -, -⟩
    · refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h.mono fun q hq => by simp [hq])) (by simp [h.self_of_nhds])
    · exact hζ.continuous.continuousWithinAt.mul ((hρc.comp continuous_fst).continuousWithinAt.mul
        ((hu.value.mul hv.angular).sub (hv.value.mul hu.angular)))
  · intro p hp
    refine ContinuousWithinAt.mono (t := {q : ℝ × ℝ | a ≤ q.1}) ?_ fun q hq => hq.1.1
    rcases hreg p hp.1.1 with h | ⟨hu, hv, hf, hg⟩
    · have h1 := hzero h (1, 0)
      have h2 := hzero h (0, 1)
      refine (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds ((h.and (h1.and h2)).mono fun q hq => by simp [hq.1, hq.2.1, hq.2.2]))
        (by simp [h.self_of_nhds, h1.self_of_nhds, h2.self_of_nhds])
    · exact (hρc.comp continuous_fst).continuousWithinAt.mul
        ((((hζd _).continuousWithinAt.mul ((hu.value.mul hv.radial).sub (hv.value.mul hu.radial))).add
          ((hζd _).continuousWithinAt.mul ((hu.value.mul hv.angular).sub (hv.value.mul hu.angular)))).add
          (hζ.continuous.continuousWithinAt.mul ((hu.value.mul hg).sub (hv.value.mul hf))))
  · intro p hp
    rcases hreg p hp.le with h | ⟨hu, hv, -, -⟩
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (h.mono fun q hq => by simp [hq])
    · have hu2 := hu.interior hp
      have hv2 := hv.interior hp
      exact (hζ.differentiable (by norm_num) p).mul (((hρ p.1).differentiableAt.comp p differentiableAt_fst).mul
        (((hu2.differentiableAt (by norm_num)).mul (radialD_differentiableAt hp hv2)).sub
          ((hv2.differentiableAt (by norm_num)).mul (radialD_differentiableAt hp hu2))))
  · intro p hp
    rcases hreg p hp.le with h | ⟨hu, hv, -, -⟩
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (h.mono fun q hq => by simp [hq])
    · have hu2 := hu.interior hp
      have hv2 := hv.interior hp
      exact (hζ.differentiable (by norm_num) p).mul (((hρ p.1).differentiableAt.comp p differentiableAt_fst).mul
        (((hu2.differentiableAt (by norm_num)).mul (angularD_differentiableAt hv2)).sub
          ((hv2.differentiableAt (by norm_num)).mul (angularD_differentiableAt hu2))))
  · intro p hp
    have hz1 : HasDerivAt (fun t => ζ (t, p.2)) (fderiv ℝ ζ p (1, 0)) p.1 :=
      (hζ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 (line_t p)
    have hz2 : HasDerivAt (fun θ => ζ (p.1, θ)) (fderiv ℝ ζ p (0, 1)) p.2 :=
      (hζ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2 (line_θ p)
    rcases hreg p hp.le with h | ⟨hu, hv, -, -⟩
    · have e1 : (fun t => ζ (t, p.2) * (ρ t * crossRadial a u v (t, p.2))) =ᶠ[𝓝 p.1] fun _ => 0 :=
        ((line_t p).continuousAt.eventually h).mono fun t ht => by simp only [ht, zero_mul]
      have e2 : (fun θ => ζ (p.1, θ) * (ρ p.1 * crossAngular u v (p.1, θ))) =ᶠ[𝓝 p.2] fun _ => 0 :=
        ((line_θ p).continuousAt.eventually h).mono fun t ht => by simp only [ht, zero_mul]
      rw [e1.deriv_eq, e2.deriv_eq, (hzero h (1, 0)).self_of_nhds, (hzero h (0, 1)).self_of_nhds, h.self_of_nhds]
      simp
    · have hu2 := hu.interior hp
      have hv2 := hv.interior hp
      have d1 := (hz1.mul ((hρ p.1).mul (((value_line_t hp hu2).mul (radialD_line hp hv2)).sub
        ((value_line_t hp hv2).mul (radialD_line hp hu2))))).deriv
      have d2 := (hz2.mul (((value_line_θ hu2).mul (angularD_line hv2)).sub
        ((value_line_θ hv2).mul (angularD_line hu2)) |>.const_mul (ρ p.1))).deriv
      refine (congrArg₂ (· + ·) d1 d2).trans ?_
      simp only [crossRadial, crossAngular, Pi.mul_apply, Pi.sub_apply]
      rcases heq p hp with h0 | ⟨h1, h2⟩
      · rw [h0]
        ring
      · unfold cylinderOp at h1 h2
        rw [← radialD_eq hp] at h1 h2
        linear_combination ζ p * ρ p.1 * (u p * h2 - v p * h1)
  · intro θ
    rcases hbd θ with h | ⟨h1, h2⟩
    · simp [h]
    · simp [crossRadial, h1, h2]
  · intro θ
    simp [hζT]
  · intro t
    have e (w : ℝ × ℝ → ℝ) (hw : ∀ t θ, w (t, θ + 2 * Real.pi) = w (t, θ)) : w (t, 2 * Real.pi) = w (t, 0) := by
      simpa using hw t 0
    simp only [crossAngular, e ζ hζp, e u hup, e v hvp, hang u hup, hang v hvp]


end Steklov.Realization.Analytic
