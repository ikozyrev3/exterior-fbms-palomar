module

public import SteklovLean.Realization.Finite.PoleFieldRegularPart
public import SteklovLean.Realization.Finite.RobinGreenCoefficientClassical

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Continuity on the physical compact prefix upgrades the proved tail
bound to a bound on the entire physical radial domain. -/
theorem robinGreenCoefficient_physical_bound (c : ℝ) (n : ℕ) (s : ℝ) :
    ∃ B : ℝ, ∀ t : ℝ, Real.artanh c ≤ t → |robinGreenCoefficient c n t s| ≤ B := by
  obtain ⟨B, hB⟩ := (robinGreenCoefficient_boundedAtTop c n s).eventually_le
  obtain ⟨R, hR⟩ := eventually_atTop.1 hB
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    ((robinGreenCoefficient_continuous_section c n s).abs.continuousOn :
      ContinuousOn (fun t => |robinGreenCoefficient c n t s|) (Icc (Real.artanh c) R))
  refine ⟨max A B, ?_⟩
  intro t ht
  by_cases htr : t ≤ R
  · exact (hA (mem_image_of_mem _ ⟨ht, htr⟩)).trans (le_max_left _ _)
  · exact (hR t (le_of_not_ge htr)).trans (le_max_right _ _)

/-- The exceptional frequency-one remainder has a uniform physical bound. -/
theorem greenFirstRemainder_physical_bound (c : ℝ) {s : ℝ} (hs : Real.artanh c ≤ s) :
    ∃ B : ℝ, ∀ t : ℝ, Real.artanh c ≤ t → |greenFourierRemainder c 1 t s| ≤ B := by
  obtain ⟨B, hB⟩ := robinGreenCoefficient_physical_bound c 1 s
  refine ⟨B + 1, ?_⟩
  intro t ht
  have hE : Real.exp (-|t - s|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hF : Real.exp (-(t + s - 2 * Real.artanh c)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 ≤ (Real.exp (-|t - s|) + Real.exp (-(t + s - 2 * Real.artanh c))) / 2 := by positivity
  have hsmall : |(Real.exp (-|t - s|) + Real.exp (-(t + s - 2 * Real.artanh c))) / 2| ≤ 1 := by
    rw [abs_of_nonneg hpos]
    linarith
  change |robinGreenCoefficient c 1 t s + _| ≤ _
  simp only [Nat.cast_one, neg_mul, one_mul, mul_one]
  exact (abs_add_le _ _).trans (add_le_add (hB t ht) hsmall)

/-- Uniform bound for the COMPLETE actual positive remainder sum,
including frequency one, over all physical heights and all real angles. -/
theorem greenPositiveRemainderSum_physical_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c ≤ s) :
    ∃ B : ℝ, ∀ t φ : ℝ, Real.artanh c ≤ t → |greenPositiveRemainderSum c t s φ| ≤ B := by
  obtain ⟨B, hB⟩ := greenFirstRemainder_physical_bound c hs
  have hb : Summable (fun n : ℕ => 70 / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 70)
  have hg : Summable (fun k : ℕ => 70 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    hb.comp_injective (fun a b h => Nat.add_right_cancel h)
  refine ⟨B + ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2, ?_⟩
  intro t φ ht
  have htail : |∑' k : ℕ, greenFourierRemainder c (k + 2) t s *
      Real.cos (((k + 2 : ℕ) : ℝ) * φ)| ≤ ∑' k : ℕ, 70 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded hg.hasSum
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa only [mul_one] using greenFourierRemainder_uniform_bound hc hc1 (by omega : 2 ≤ k + 2) ht hs)
  have hfirst : |greenFourierRemainder c 1 t s * Real.cos φ| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB t ht)
  rw [greenPositiveRemainderSum_split hc hc1 ht hs φ]
  exact (abs_add_le _ _).trans (add_le_add hfirst htail)


/-- A positive damping gap gives an explicit uniform logarithmic bound. -/
theorem dampedLogKernel_uniform_bound {ε h : ℝ} (hε : 0 < ε) (hh : ε ≤ h) (φ : ℝ) :
    |dampedLogKernel h φ| ≤ |Real.log (1 - Real.exp (-ε))| + |Real.log 2| := by
  let z : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = Real.exp (-h) := by
    simp [z, Complex.norm_exp, Complex.mul_re]
  have he : Real.exp (-h) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (neg_le_neg hh)
  have he1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlo : 1 - Real.exp (-ε) ≤ ‖1 - z‖ := by
    have hn := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one, hz] at hn
    linarith
  have hhi : ‖1 - z‖ ≤ 2 := by
    have hn := norm_sub_le (1 : ℂ) z
    simp only [norm_one, hz] at hn
    linarith
  have hp : 0 < 1 - Real.exp (-ε) := by linarith
  have hn : 0 < ‖1 - z‖ := hp.trans_le hlo
  have hloglo := Real.log_le_log hp hlo
  have hloghi := Real.log_le_log hn hhi
  change |Real.log ‖1 - z‖| ≤ _
  rw [abs_le]
  constructor
  · have ha := neg_abs_le (Real.log (1 - Real.exp (-ε)))
    linarith [abs_nonneg (Real.log 2)]
  · linarith [le_abs_self (Real.log 2), abs_nonneg (Real.log (1 - Real.exp (-ε)))]

/-- Uniform boundedness of the ACTUAL nonzero-mode field on every region
with a fixed positive radial separation. Angular-only separation is a
separate compact-region argument, not an extra hypothesis silently dropped. -/
theorem greenAngleNonzeroSum_radially_separated_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s ε : ℝ} (hs : Real.artanh c ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t φ : ℝ, Real.artanh c ≤ t → ε ≤ |t - s| →
      |greenAngleNonzeroSum c t s (φ : Real.Angle)| ≤ C := by
  obtain ⟨B, hB⟩ := greenPositiveRemainderSum_physical_bound hc hc1 hs
  let L := |Real.log (1 - Real.exp (-ε))| + |Real.log 2|
  refine ⟨2 * L + 2 * B, ?_⟩
  intro t φ ht hsep
  have hne : t ≠ s := by intro he; subst t; simpa using hε.trans_le hsep
  have hdist : |t - s| ≤ t + s - 2 * Real.artanh c := by
    rw [abs_le]; constructor <;> linarith
  have hlog1 := dampedLogKernel_uniform_bound hε hsep φ
  have hlog2 := dampedLogKernel_uniform_bound hε (hsep.trans hdist) φ
  have hrem := hB t φ ht
  rw [greenAngleNonzeroSum_coe_log_decomposition hc hc1 ht hs (Or.inl hne)]
  change |dampedLogKernel |t - s| φ + dampedLogKernel (t + s - 2 * Real.artanh c) φ +
    2 * greenPositiveRemainderSum c t s φ| ≤ _
  have htri := abs_add_le (dampedLogKernel |t - s| φ +
    dampedLogKernel (t + s - 2 * Real.artanh c) φ) (2 * greenPositiveRemainderSum c t s φ)
  have htri' := abs_add_le (dampedLogKernel |t - s| φ)
    (dampedLogKernel (t + s - 2 * Real.artanh c) φ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  dsimp only [L]
  linarith

/-- A small positive radial gap has an explicit logarithmic lower bound for
the denominator of the damped kernel. -/
theorem one_sub_exp_neg_half_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 4 ≤ 1 - Real.exp (-(ε / 2)) := by
  have hlin := Real.add_one_le_exp (ε / 2)
  have hden : 0 < 1 + ε / 2 := by positivity
  have hexp : Real.exp (-(ε / 2)) ≤ (1 + ε / 2)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) hden).2
    linarith [hlin]
  have hsquare : ε * ε ≤ ε := by nlinarith [sq_nonneg (ε - 1)]
  have hrat : ε / 4 ≤ 1 - (1 + ε / 2)⁻¹ := by
    field_simp [ne_of_gt hden]
    nlinarith [hsquare]
  calc
    ε / 4 ≤ 1 - (1 + ε / 2)⁻¹ := hrat
    _ ≤ 1 - Real.exp (-(ε / 2)) := by linarith

/-- The damped logarithmic kernel grows at most like the logarithm of the
inverse radial separation, uniformly in angle. -/
theorem dampedLogKernel_small_gap_bound {ε h : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : ε / 2 ≤ h) (φ : ℝ) :
    |dampedLogKernel h φ| ≤ |Real.log ε| + Real.log 4 + |Real.log 2| := by
  have hgap := one_sub_exp_neg_half_lower hε hε1
  have hgap_pos : 0 < 1 - Real.exp (-(ε / 2)) := by linarith
  have hgap_le : 1 - Real.exp (-(ε / 2)) ≤ 1 := by
    have : 0 < Real.exp (-(ε / 2)) := Real.exp_pos _
    linarith
  have hloglo := Real.log_le_log (by positivity : 0 < ε / 4) hgap
  have hlogε4 : Real.log (ε / 4) = Real.log ε - Real.log 4 := by
    rw [Real.log_div (ne_of_gt hε) (by norm_num : (4 : ℝ) ≠ 0)]
  have hlogratio_nonpos : Real.log (ε / 4) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (by positivity) (by linarith [hε1])
  have hgapabs : |Real.log (1 - Real.exp (-(ε / 2)))| ≤ |Real.log ε| + Real.log 4 := by
    have hgap_nonpos : Real.log (1 - Real.exp (-(ε / 2))) ≤ 0 := by
      rw [← Real.log_one]
      exact Real.log_le_log hgap_pos hgap_le
    calc
      |Real.log (1 - Real.exp (-(ε / 2)))| =
          -Real.log (1 - Real.exp (-(ε / 2))) := abs_of_nonpos hgap_nonpos
      _ ≤ -Real.log (ε / 4) := by linarith [hloglo]
      _ = -Real.log ε + Real.log 4 := by rw [hlogε4]; ring
      _ ≤ |Real.log ε| + Real.log 4 := by linarith [neg_le_abs (Real.log ε)]
  calc
    |dampedLogKernel h φ| ≤
        |Real.log (1 - Real.exp (-(ε / 2)))| + |Real.log 2| :=
      dampedLogKernel_uniform_bound (half_pos hε) hh φ
    _ ≤ |Real.log ε| + Real.log 4 + |Real.log 2| := by linarith [hgapabs]


end SteklovLean.Realization.Finite


