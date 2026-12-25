module

public import SteklovLean.Realization.Finite.PoleFieldRegularPart

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Integration over a full turn annihilates each positive integer mode. -/
theorem positive_cosine_full_turn_integral (k : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, Real.cos (((k + 1 : ℕ) : ℝ) * φ)) = 0 := by
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos]
  have hsin : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [sub_zero, Real.sin_zero, neg_zero] using Real.sin_nat_mul_two_pi_sub 0 (k + 1)
  simp only [mul_zero, Real.sin_zero, hsin, sub_self, smul_zero]

/-- The actual natural-order angular sum is absolutely convergent at
unequal radial levels, and has zero integral over a full turn. -/
theorem greenAngleNonzeroSum_full_turn_integral {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (hne : t ≠ s) :
    (∫ φ : ℝ in 0..2 * Real.pi, greenAngleNonzeroSum c t s (φ : Real.Angle)) = 0 := by
  let F : ℕ → ℝ → ℝ := fun k φ =>
    2 * robinGreenCoefficient c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ)
  let b : ℕ → ℝ := fun k => 2 * |robinGreenCoefficient c (k + 1) t s|
  have hb : Summable b := by
    have ha : Summable (fun n : ℕ => |robinGreenCoefficient c n t s|) := by
      simpa only [mul_zero, Real.cos_zero, mul_one] using
        greenFourier_modes_absolutely_summable hc hc1 ht hs hne 0
    exact (ha.comp_injective Nat.succ_injective).mul_left 2
  have hbound : ∀ k φ, ‖F k φ‖ ≤ b k := by
    intro k φ
    change |2 * robinGreenCoefficient c (k + 1) t s * Real.cos _| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hactual : ∀ φ : ℝ, HasSum (fun k => F k φ)
      (greenAngleNonzeroSum c t s (φ : Real.Angle)) := by
    intro φ
    have ha : Summable (fun k => F k φ) := hb.of_norm_bounded (fun k => hbound k φ)
    have hcond : HasSum (fun k => F k φ) (∑' k, F k φ) (SummationFilter.conditional ℕ) :=
      ha.hasSum.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
    have hsource := greenAngleNonzeroSum_hasSum hc hc1 ht hs (φ : Real.Angle) (Or.inl hne)
    have he : (fun k => F k φ) = (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
      Real.Angle.cos ((k + 1) • (φ : Real.Angle))) := by
      funext k
      rw [angle_harmonic_cos_coe]
    rw [← he] at hsource
    have hv := hcond.unique hsource
    rw [← hv]
    exact ha.hasSum
  have hi : HasSum (fun k => ∫ φ : ℝ in 0..2 * Real.pi, F k φ)
      (∫ φ : ℝ in 0..2 * Real.pi, greenAngleNonzeroSum c t s (φ : Real.Angle)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => b k)
    · intro k
      have hcont : Continuous (F k) := continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      exact hcont.aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall (fun φ _ => hbound k φ)
    · exact Filter.Eventually.of_forall (fun _ _ => hb)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun φ _ => hactual φ)
  have hzero : (fun k => ∫ φ : ℝ in 0..2 * Real.pi, F k φ) = fun _ : ℕ => (0 : ℝ) := by
    funext k
    change (∫ φ : ℝ in 0..2 * Real.pi,
      (2 * robinGreenCoefficient c (k + 1) t s) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) = 0
    rw [intervalIntegral.integral_const_mul, positive_cosine_full_turn_integral, mul_zero]
  rw [hzero] at hi
  simpa only [tsum_zero] using hi.tsum_eq.symm


theorem greenAngleNonzeroSum_continuous_real {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (hne : t ≠ s) :
    Continuous (fun φ : ℝ => greenAngleNonzeroSum c t s (φ : Real.Angle)) := by
  have hd : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdist : |t - s| ≤ t + s - 2 * Real.artanh c := by
    rw [abs_le]; constructor <;> linarith
  have hlog : ∀ h : ℝ, 0 < h → Continuous (fun φ : ℝ => dampedLogKernel h φ) := by
    intro h hh
    apply continuous_iff_continuousAt.mpr
    intro φ
    have hC := dampedLogKernel_continuousOn.continuousAt
      ((continuous_fst.tendsto (h, φ)) (Ioi_mem_nhds hh))
    exact hC.comp (f := fun ψ : ℝ => (h, ψ)) (continuousAt_const.prodMk continuousAt_id)
  have hrem : Continuous (fun φ : ℝ => greenPositiveRemainderSum c t s φ) := by
    apply continuousOn_univ.mp
    exact (greenPositiveRemainderSum_continuousOn hc hc1 hs).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ht)
  apply ((hlog _ hd).add (hlog _ (hd.trans_le hdist)) |>.add (continuous_const.mul hrem)).congr
  intro φ
  exact (greenAngleNonzeroSum_coe_log_decomposition hc hc1 ht hs (Or.inl hne)).symm

open FraserSargentProperEmbedding (HalfCylinder)

/-- A full actual circle at fixed physical height, based at the pole angle.
Radial separation proves that every evaluated point avoids the pole. -/
def poleAngularSlice {T : ℝ} (p : HalfCylinder T) (t : Ici T) (hne : (t : ℝ) ≠ p.1)
    (φ : ℝ) : {q : HalfCylinder T // q ≠ p} :=
  ⟨(t, p.2 + (φ : AddCircle (2 * Real.pi))), by
    intro he
    exact hne (congrArg (fun q : HalfCylinder T => (q.1 : ℝ)) he)⟩

/-- Normalized integral of the actual field over one full circle. -/
def interiorCylinderPoleRotationalMean (c : ℝ) (p : InteriorCylinderPole c)
    (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ : ℝ in 0..2 * Real.pi,
    interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)

theorem interiorCylinderPoleRotationalMean_eq_zero_mode {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) :
    interiorCylinderPoleRotationalMean c p t hne =
      robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c := by
  have he : (fun φ : ℝ => interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)) =
      fun φ : ℝ => (robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c) +
        greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) := by
    funext φ
    dsimp only [interiorCylinderPoleField, poleAngularSlice]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (φ : AddCircle (2 * Real.pi)) - p.1.2 = (φ : Real.Angle)
    abel
  unfold interiorCylinderPoleRotationalMean
  rw [he, intervalIntegral.integral_add intervalIntegrable_const
    ((greenAngleNonzeroSum_continuous_real hc hc1 t.2 p.1.1.2 hne).intervalIntegrable _ _),
    greenAngleNonzeroSum_full_turn_integral hc hc1 t.2 p.1.1.2 hne,
    intervalIntegral.integral_const]
  simp only [add_zero, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]


end SteklovLean.Realization.Finite


