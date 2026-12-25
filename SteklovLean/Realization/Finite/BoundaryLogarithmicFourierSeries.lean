module

public import Mathlib.Analysis.Complex.AbelLimit
public import SteklovLean.Realization.Finite.GreenFourierConvergence
public import SteklovLean.Realization.Finite.LogarithmicFourierSeries

@[expose] public section

/-! The UN-DAMPED logarithmic Fourier series in its actual natural order.
Conditional summation is explicit; no unconditional/absolute convergence
is asserted for the unit-circle series. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Finset
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Actual finite geometric sums on the unit circle are uniformly bounded
when the phase is not one. -/
theorem unit_phase_geometric_sum_bound {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ k ∈ range N, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

theorem cosine_partial_sums_bound {φ : ℝ}
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) (N : ℕ) :
    ‖∑ k ∈ range N, Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖ ≤
      2 / ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ := by
  let z := Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have he : (∑ k ∈ range N, z ^ (k + 1)).re =
      ∑ k ∈ range N, Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    change Complex.reAddGroupHom (∑ k ∈ range N, z ^ (k + 1)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    change (z ^ (k + 1)).re = Real.cos (((k + 1 : ℕ) : ℝ) * φ)
    simpa only [Complex.ofReal_one, one_mul, one_pow] using complex_radial_phase_pow_re 1 φ (k + 1)
  have hshift : (∑ k ∈ range N, z ^ (k + 1)) = z * (∑ k ∈ range N, z ^ k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [← he, Real.norm_eq_abs]
  calc
    _ ≤ ‖∑ k ∈ range N, z ^ (k + 1)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ k ∈ range N, z ^ k‖ := by rw [hshift, norm_mul, hz, one_mul]
    _ ≤ 2 / ‖z - 1‖ := unit_phase_geometric_sum_bound hz hφ N

/-- Dirichlet's test proves existence of the ORDERED boundary limit from
actual geometric-sum bounds and reciprocal weights tending to zero. -/
theorem exists_boundary_cosine_ordered_limit {φ : ℝ}
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    ∃ l : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ range N,
      -Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 l) := by
  have ha : Antitone (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hab 1
  have ht : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hC := ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht (cosine_partial_sums_bound hφ)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC.neg
  refine ⟨l, ?_⟩
  have he : (fun N : ℕ => -(∑ k ∈ range N,
      (1 / ((k + 1 : ℕ) : ℝ)) • Real.cos (((k + 1 : ℕ) : ℝ) * φ))) =
      (fun N : ℕ => ∑ k ∈ range N,
        -Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) := by
    funext N
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    simp only [smul_eq_mul]
    ring
  change Tendsto (fun N : ℕ => -(∑ k ∈ range N,
    (1 / ((k + 1 : ℕ) : ℝ)) • Real.cos (((k + 1 : ℕ) : ℝ) * φ))) atTop (𝓝 l) at hl
  rwa [he] at hl

/-- Genuine boundary value of the logarithmic Fourier series. The filter
is explicitly CONDITIONAL, i.e. limits of range-N partial sums in order.
Abel's theorem identifies the Dirichlet limit with the actual logarithm. -/
theorem hasSum_boundaryCosine_log {φ : ℝ}
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    HasSum (fun k : ℕ => -Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ))
      (Real.log ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖) (SummationFilter.conditional ℕ) := by
  obtain ⟨l, hl⟩ := exists_boundary_cosine_ordered_limit hφ
  let f : ℕ → ℝ := fun k => -Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)
  have hab := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl).mul
    (show Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) from tendsto_id'.mpr nhdsWithin_le_nhds)
  simp only [mul_one] at hab
  have hevent : (fun r : ℝ => (∑' k : ℕ, f k * r ^ k) * r) =ᶠ[𝓝[<] 1]
      (fun r : ℝ => Real.log ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    rw [← tsum_mul_right]
    have he : (fun k : ℕ => (f k * r ^ k) * r) =
        (fun k : ℕ => -(r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ))) := by
      funext k
      dsimp only [f]
      rw [pow_succ]
      ring
    rw [he]
    exact (hasSum_negative_radial_cosine_log hr.1.le hr.2 φ).tsum_eq
  have hab' : Tendsto (fun r : ℝ => Real.log ‖1 - (r : ℂ) *
      Complex.exp ((φ : ℂ) * Complex.I)‖) (𝓝[<] 1) (𝓝 l) := hab.congr' hevent
  have hn : ‖(1 : ℂ) - (1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ≠ 0 := by
    rw [one_mul]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hφ.symm)
  have hc : Continuous (fun r : ℝ => ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by fun_prop
  have hlog : ContinuousAt Real.log ‖(1 : ℂ) - (1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ :=
    Real.continuousAt_log hn
  have hlim : Tendsto (fun r : ℝ => Real.log ‖(1 : ℂ) - (r : ℂ) *
      Complex.exp ((φ : ℂ) * Complex.I)‖) (𝓝[<] 1)
      (𝓝 (Real.log ‖(1 : ℂ) - (1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖)) :=
    (hlog.comp (f := fun r : ℝ => ‖(1 : ℂ) - (r : ℂ) *
    Complex.exp ((φ : ℂ) * Complex.I)‖) hc.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hvalue : l = Real.log ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ := by
    simpa only [Complex.ofReal_one, one_mul] using tendsto_nhds_unique hab' hlim
  rw [hvalue] at hl
  change Tendsto (fun J : Finset ℕ => ∑ k ∈ J, f k)
    (SummationFilter.conditional ℕ).filter (𝓝 (Real.log ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖))
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact hl

/-- One leading series on the whole nonnegative damping domain, excluding
its actual angular singularity. The summation filter stays explicit. -/
theorem hasSum_nonnegativeDampedCosine_log {h : ℝ} (hh : 0 ≤ h) (φ : ℝ)
    (hregular : 0 < h ∨ Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    HasSum (fun k : ℕ => -Real.exp (-((k + 1 : ℕ) : ℝ) * h) *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) (dampedLogKernel h φ)
      (SummationFilter.conditional ℕ) := by
  by_cases hp : 0 < h
  · exact (hasSum_dampedCosine_log hp φ).mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
  · have he : h = 0 := le_antisymm (not_lt.mp hp) hh
    subst h
    have hφ : Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := hregular.resolve_left (by norm_num)
    simpa only [mul_zero, Real.exp_zero, neg_mul, one_mul, dampedLogKernel,
      neg_zero, Complex.ofReal_one, one_mul] using hasSum_boundaryCosine_log hφ

/-- The ACTUAL source nonzero Green series now converges in natural order
at EVERY physical point away from the pole, including the same-level case
and boundary poles. It is not asserted absolutely convergent there. -/
theorem greenFourier_nonzero_ordered_hasSum_log_decomposition {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) {t s : ℝ}
    (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (φ : ℝ)
    (hregular : t ≠ s ∨ Complex.exp ((φ : ℂ) * Complex.I) ≠ 1) :
    HasSum (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ))
      (dampedLogKernel |t - s| φ + dampedLogKernel (t + s - 2 * Real.artanh c) φ +
        2 * ∑' k : ℕ, greenFourierRemainder c (k + 1) t s *
          Real.cos (((k + 1 : ℕ) : ℝ) * φ)) (SummationFilter.conditional ℕ) := by
  have hdist : |t - s| ≤ t + s - 2 * Real.artanh c := by
    rw [abs_le]
    constructor <;> linarith
  have hDreg : 0 < |t - s| ∨ Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
    rcases hregular with h | h
    · exact Or.inl (abs_pos.mpr (sub_ne_zero.mpr h))
    · exact Or.inr h
  have hFreg : 0 < t + s - 2 * Real.artanh c ∨ Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
    rcases hDreg with h | h
    · exact Or.inl (h.trans_le hdist)
    · exact Or.inr h
  have hD := hasSum_nonnegativeDampedCosine_log (abs_nonneg (t - s)) φ hDreg
  have hF := hasSum_nonnegativeDampedCosine_log ((abs_nonneg (t - s)).trans hdist) φ hFreg
  have hAbs : Summable (fun k : ℕ => |greenFourierRemainder c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ)|) :=
    (greenFourierRemainder_modes_absolutely_summable hc hc1 ht hs φ).comp_injective Nat.succ_injective
  have hR : Summable (fun k : ℕ => greenFourierRemainder c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ)) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  have hRordered : HasSum (fun k : ℕ => greenFourierRemainder c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ))
      (∑' k : ℕ, greenFourierRemainder c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ))
      (SummationFilter.conditional ℕ) :=
    hR.hasSum.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
  have hsum := (hD.add hF).add (hRordered.mul_left 2)
  have heq : (fun k : ℕ =>
      (-Real.exp (-((k + 1 : ℕ) : ℝ) * |t - s|) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) /
        ((k + 1 : ℕ) : ℝ) +
      -Real.exp (-((k + 1 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) *
        Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) +
      2 * (greenFourierRemainder c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ))) =
      (fun k : ℕ => 2 * robinGreenCoefficient c (k + 1) t s *
        Real.cos (((k + 1 : ℕ) : ℝ) * φ)) := by
    funext k
    dsimp only [greenFourierRemainder]
    ring
  rw [heq] at hsum
  exact hsum

end SteklovLean.Realization.Finite


