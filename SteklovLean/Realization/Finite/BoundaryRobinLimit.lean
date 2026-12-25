module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.BoundaryKernelResolvent
public import SteklovLean.Realization.Finite.BoundaryPoleLocalJets
public import SteklovLean.Realization.Finite.BoundaryPoleRobinModes
public import SteklovLean.Realization.Finite.BoundaryRobinCorrection
public import SteklovLean.Realization.Finite.PoleFieldContinuity

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The damped geometric cosine series has a regular limit at every
nonzero circle angle. -/
theorem boundaryGeometricCos_tendsto {φ : ℝ}
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    Tendsto (fun t : ℝ => boundaryRadialResolvent (Real.exp (-t)) φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1/2 : ℝ)) := by
  have hn : boundaryRadialLogDenominator 1 φ ≠ 0 := by
    have hh := boundaryRadialLog_norm_sq 1 φ
    have hp : 0 < ‖(1 : ℂ) - (1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ := by
      rw [one_mul]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hφ.symm)
    simp only [Complex.ofReal_one] at hh
    nlinarith
  have hd : Continuous (fun t : ℝ => boundaryRadialLogDenominator (Real.exp (-t)) φ) := by
    unfold boundaryRadialLogDenominator
    fun_prop
  have he : boundaryRadialResolvent 1 φ = (-1/2 : ℝ) := by
    unfold boundaryRadialResolvent
    have hh : Real.cos φ ≠ 1 := by
      intro hh
      apply hn
      simp [boundaryRadialLogDenominator, hh]
      ring
    unfold boundaryRadialLogDenominator
    have hd0 : 1 - Real.cos φ * 2 + 1 ≠ 0 := by
      have := Real.cos_le_one φ
      intro heq
      apply hh
      linarith
    norm_num
    field_simp
    ring
  have hh : ContinuousAt (fun t : ℝ => boundaryRadialResolvent (Real.exp (-t)) φ) 0 := by
    unfold boundaryRadialResolvent
    exact (continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt).div
      hd.continuousAt (by simpa using hn)
  simpa only [neg_zero, Real.exp_zero, he] using hh.tendsto.mono_left nhdsWithin_le_nhds

theorem boundaryGeometricCos_hasSum {h φ : ℝ} (hh : 0 < h) :
    HasSum (fun k : ℕ => Real.exp (-((k+1 : ℕ) : ℝ)*h) *
      Real.cos (((k+1 : ℕ) : ℝ)*φ))
      (Real.exp (-h) * boundaryRadialResolvent (Real.exp (-h)) φ) := by
  let z := Complex.exp ((φ : ℂ) * Complex.I)
  let r := Real.exp (-h)
  have hr : ‖(r : ℂ) * z‖ < 1 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, z, Complex.norm_exp_ofReal_mul_I,
      mul_one, r, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hh' := Complex.hasSum_re (((hasSum_geometric_of_norm_lt_one hr).mul_left ((r : ℂ)*z)))
  have hv : (((r : ℂ)*z) * (1 - (r : ℂ)*z)⁻¹).re = r * boundaryRadialResolvent r φ := by
    rw [mul_assoc, Complex.mul_re]
    have h := boundaryRadialResolvent_eq_complex r φ
    dsimp only [z] at *
    rw [← div_eq_mul_inv, h]
    simp
  rw [hv] at hh'
  convert hh' using 1
  funext k
  change Real.exp (-((k+1 : ℕ) : ℝ)*h) * _ = (((r : ℂ)*z) * (((r : ℂ)*z)^k)).re
  rw [← pow_succ']
  have hc := complex_radial_phase_pow_re r φ (k+1)
  change ((((r : ℂ)*z)^(k+1))).re = _ at hc
  rw [hc]
  dsimp only [r]
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- At positive height the Robin residual of the entire original field
is the geometric cosine series plus the uniformly summable correction. -/
theorem boundaryCylinderPolePullback_robin_local {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c < t)
    (_hd : criticality c ≠ 0) (v : AddCircle (2*Real.pi)) (φ : ℝ) :
    deriv (fun s => boundaryCylinderPolePullback c v s φ) t -
      c * boundaryCylinderPolePullback c v t φ =
      ((1 - radialW t ^ 2) / (2*criticality c) - c * (radialW t / (2*criticality c))) +
      (Real.exp (-(t - Real.artanh c)) * boundaryRadialResolvent (Real.exp (-(t - Real.artanh c))) φ +
        ∑' k : ℕ, boundaryRobinCorrection c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ)*φ)) := by
  have hc0 : 0 < c := by linarith
  have hh := boundaryCylinderPolePullback_hasDerivAt_local hc hc1 ht v φ
  rw [hh.deriv, boundaryCylinderPolePullback_eq_local_tsum hc hc1 ht]
  let f := fun k : ℕ => boundaryPoleCoefficient c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ)*φ)
  let g := fun k : ℕ => deriv (boundaryPoleCoefficient c (k+1)) t * Real.cos (((k+1 : ℕ) : ℝ)*φ)
  let e := fun k : ℕ => Real.exp (-((k+1 : ℕ) : ℝ)*(t - Real.artanh c)) * Real.cos (((k+1 : ℕ) : ℝ)*φ)
  let r := fun k : ℕ => boundaryRobinCorrection c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ)*φ)
  have hf : Summable f := by
    obtain ⟨b,hb,hb'⟩ := boundaryPoleCoefficient_gap_majorant 0 hc hc1 (sub_pos.mpr ht)
    apply Summable.of_norm_bounded hb
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have h := hb' k t (by linarith)
    simp only [iteratedDeriv_zero] at h
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h
  have hg : Summable g := by
    obtain ⟨b,hb,hb'⟩ := boundaryPoleCoefficient_gap_majorant 1 hc hc1 (sub_pos.mpr ht)
    apply Summable.of_norm_bounded hb
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have h := hb' k t (by linarith)
    simp only [iteratedDeriv_one] at h
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h
  have he := boundaryGeometricCos_hasSum (φ := φ) (sub_pos.mpr ht)
  have hr : Summable r := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
    have h' := h.comp_injective (show Function.Injective (fun k : ℕ => k+1) from
      fun _ _ h => Nat.add_right_cancel h)
    apply Summable.of_norm_bounded (g := fun k : ℕ => 4 * (1 / (((k+1 : ℕ) : ℝ)^2))) (by
      simpa only [Function.comp_def] using h')
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (by simpa only [mul_one_div] using boundaryRobinCorrection_bound hc hc1 (by omega) ht.le)
  have hfg (k : ℕ) : g k - c * f k = e k + r k := by
    dsimp [g,f,e,r,boundaryRobinCorrection]
    have h := boundaryPoleCoefficient_robin_at hc0 (t := t) (by omega : 1 ≤ k+1)
    linear_combination Real.cos (((k+1 : ℕ) : ℝ)*φ) * h
  have hsum' : HasSum (fun k => g k - c * f k)
      (Real.exp (-(t - Real.artanh c)) * boundaryRadialResolvent (Real.exp (-(t - Real.artanh c))) φ +
        ∑' k, r k) := by
    simp_rw [hfg]
    exact he.add hr.hasSum
  have hsum := (hg.hasSum.sub (hf.hasSum.mul_left c)).unique hsum'
  dsimp only [f,g,r] at hsum
  linarith

/-- The full native radial Robin residual tends to zero at every
non-pole angular position, along the physical side of the boundary. -/
theorem boundaryCylinderPolePullback_robin_tendsto {c φ : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (v : AddCircle (2*Real.pi))
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    Tendsto (fun t => deriv (fun s => boundaryCylinderPolePullback c v s φ) t -
      c * boundaryCylinderPolePullback c v t φ) (𝓝[>] (Real.artanh c)) (𝓝 0) := by
  have hshift : Tendsto (fun t : ℝ => t - Real.artanh c)
      (𝓝[>] (Real.artanh c)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Continuous (fun t : ℝ => t - Real.artanh c) := by fun_prop
      simpa only [sub_self] using (hh.tendsto (Real.artanh c)).mono_left
        (show 𝓝[>] (Real.artanh c) ≤ _ from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show Real.artanh c < t from ht)
  have hgeom := (boundaryGeometricCos_tendsto hφ).comp hshift
  have hex : Tendsto (fun t : ℝ => Real.exp (-(t - Real.artanh c)))
      (𝓝[>] (Real.artanh c)) (𝓝 1) := by
    have hh : Continuous (fun t : ℝ => Real.exp (-(t - Real.artanh c))) := by fun_prop
    simpa only [sub_self, neg_zero, Real.exp_zero] using (hh.tendsto (Real.artanh c)).mono_left
      (show 𝓝[>] (Real.artanh c) ≤ _ from nhdsWithin_le_nhds)
  have hcor := (boundaryRobinCorrection_tsum_tendsto hc hc1 φ).mono_left
    (show 𝓝[>] (Real.artanh c) ≤ 𝓝[≥] (Real.artanh c) from
      nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hW : Tendsto radialW (𝓝[>] (Real.artanh c)) (𝓝 c) := by
    simpa only [radialW_boundary (by linarith : 0 < c) hc1] using
      ((radialW_contDiff).continuous.tendsto (Real.artanh c)).mono_left nhdsWithin_le_nhds
  have hz := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hW.pow 2)).div_const (2*criticality c)).sub
    ((tendsto_const_nhds (x := c)).mul (hW.div_const (2*criticality c)))
  have hl := hz.add ((hex.mul hgeom).add hcor)
  have he : (1 - c ^ 2) / (2*criticality c) - c * (c / (2*criticality c)) +
      (1 * (-1/2 : ℝ) + 0) = 0 := by
    calc
      _ = criticality c / (2*criticality c) - 1/2 := by
        unfold criticality
        ring
      _ = 0 := by field_simp [hd]; ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (boundaryCylinderPolePullback_robin_local hc hc1 ht hd v φ).symm

/-- Continuity up to the physical boundary at a non-pole angle. -/
theorem boundaryCylinderPolePullback_continuousWithinAt {c φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (hφ : (φ : Real.Angle) ≠ 0) :
    ContinuousWithinAt (fun t => boundaryCylinderPolePullback c v t φ)
      (Ici (Real.artanh c)) (Real.artanh c) := by
  let a := Real.artanh c
  let q : ℝ → FraserSargentProperEmbedding.HalfCylinder a :=
    fun t => (⟨max t a, show max t a ∈ Ici a from le_max_right t a⟩, v + (φ : AddCircle (2*Real.pi)))
  have hq : Continuous q := by
    exact ((continuous_id.max continuous_const).subtype_mk _).prodMk continuous_const
  have hne : q a ≠ boundaryCylinderPoint c v := by
    intro he
    have he' := congrArg Prod.snd he
    change v + (φ : AddCircle (2*Real.pi)) = v at he'
    apply hφ
    change (φ : AddCircle (2*Real.pi)) = 0
    exact add_left_cancel (show v + (φ : AddCircle (2*Real.pi)) = v + 0 by simpa using he')
  have hh := (boundaryCylinderPoleFieldExtension_continuousAt hc hc1 v (q a) hne).comp
    (hq.continuousAt (x := a))
  apply hh.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ∈ Ici a at ht
    have ht' : Real.artanh c ≤ t := ht
    rw [boundaryCylinderPolePullback, dite_eq_left ht']
    change _ = boundaryCylinderPoleFieldExtension c v (q t)
    congr 1
    exact Prod.ext (Subtype.ext (max_eq_left ht).symm) rfl
  · change boundaryCylinderPolePullback c v a φ = boundaryCylinderPoleFieldExtension c v (q a)
    rw [boundaryCylinderPolePullback, dite_eq_left (le_refl _)]
    congr 1
    exact Prod.ext (Subtype.ext (by simp [q, a])) rfl

/-- The actual one-sided derivative satisfies the pointwise Robin
condition at every boundary point away from the source. -/
theorem boundaryCylinderPolePullback_hasDerivWithinAt_robin {c φ : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (v : AddCircle (2*Real.pi)) (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    HasDerivWithinAt (fun t => boundaryCylinderPolePullback c v t φ)
      (c * boundaryCylinderPolePullback c v (Real.artanh c) φ)
      (Ici (Real.artanh c)) (Real.artanh c) := by
  have hc0 : 0 < c := by linarith
  have ha : (φ : Real.Angle) ≠ 0 := by
    intro he
    apply hφ
    have hh := congrArg (fun a : Real.Angle => a.toCircle) he
    simpa [Real.Angle.toCircle_coe] using congrArg (fun z : Circle => (z : ℂ)) hh
  have hcont := boundaryCylinderPolePullback_continuousWithinAt hc0 hc1 v ha
  have hlim := hcont.mono Ioi_subset_Ici_self
  have hres := boundaryCylinderPolePullback_robin_tendsto hc hc1 hd v hφ
  have hmul := (tendsto_const_nhds (x := c)).mul hlim
  have hder : Tendsto (fun t => deriv (fun s => boundaryCylinderPolePullback c v s φ) t)
      (𝓝[>] (Real.artanh c)) (𝓝 (c * boundaryCylinderPolePullback c v (Real.artanh c) φ)) := by
    have hh := hres.add hmul
    simpa only [sub_add_cancel, zero_add] using hh
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (Real.artanh c))
  · intro t ht
    exact (boundaryCylinderPolePullback_hasDerivAt_local hc hc1 ht v φ).differentiableAt.differentiableWithinAt
  · exact hlim
  · exact self_mem_nhdsWithin
  · exact hder

end SteklovLean.Realization.Finite


