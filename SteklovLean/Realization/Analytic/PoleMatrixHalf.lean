module

public import SteklovLean.Realization.Analytic.BoundaryPoleClosedForm
public import SteklovLean.Realization.Analytic.PoleHalfFamily
public import SteklovLean.Realization.Analytic.PoleMatrixFull

@[expose] public section

/-! The columns of `𝒢 = (log R) Id + 𝒦` that belong to half centres are the columns of the matrix of pole fields.
Together with the columns of full centres this identifies the whole matrix `𝒦`. -/

noncomputable section
open Filter Set Topology
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Interface

local instance localInstance_273d18e2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem filledDoublingA_pos {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) : 0 < filledDoublingA d := by
  refine lt_of_le_of_ne (filledDoublingA_nonneg hd) fun h => ?_
  have h1 := zeroField_filledDoublingA hd0 hd
  rw [← h] at h1
  have h2 := filledDoublingC_pos hd
  simp only [Neck.zeroField, Real.tanh_zero] at h1
  linarith

theorem tanh_filledDoublingA {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) : Real.tanh (filledDoublingA d) = filledDoublingC d :=
  zeroField_filledDoublingA hd0 hd

theorem holeDist_pos_of_ne {a c : ℝ} {p : ℝ × ℝ} (h : (p.2 : AddCircle (2 * Real.pi)) ≠ (c : AddCircle (2 * Real.pi))) :
    0 < holeDist a c p := by
  refine Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos_of_ne h))
where
  pow_pos_of_ne {c : ℝ} {p : ℝ × ℝ} (h : (p.2 : AddCircle (2 * Real.pi)) ≠ (c : AddCircle (2 * Real.pi))) :
      0 < wrap (p.2 - c) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 => h ?_
    have h1 : p.2 = c + round ((p.2 - c) / (2 * Real.pi)) • (2 * Real.pi) := by
      unfold wrap at h0
      rw [zsmul_eq_mul]
      linarith
    rw [h1, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem cos_ne_one_of_holeDist {a c θ : ℝ} (h : 0 < holeDist a c (a, θ)) : Real.cos (θ - c) ≠ 1 := fun h1 => by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
  have e : θ = c + n * (2 * Real.pi) := by linarith
  rw [e, holeDist_shift] at h
  simp [holeDist, wrap] at h

theorem mem_poleDomain_of_holeDist {a c : ℝ} {p : ℝ × ℝ} (hp : a ≤ p.1) (h : 0 < holeDist a c p) :
    (p.1, p.2 - c) ∈ articlePoleDomain a := by
  rcases hp.eq_or_lt with h1 | h1
  · rw [← h1]
    refine articlePoleDomain_edge (cos_ne_one_of_holeDist (a := a) ?_)
    have e : p = (a, p.2) := Prod.ext h1.symm rfl
    rwa [e] at h
  · exact articlePoleDomain_interior h1 _

theorem articleDoublingBoundaryPoleField_neg (c d a t : ℝ) (ψ : AddCircle (2 * Real.pi)) :
    articleDoublingBoundaryPoleField c d a t (-ψ) = articleDoublingBoundaryPoleField c d a t ψ := by
  have h (n : ℤ) : circleCosine (2 * Real.pi) n (-ψ) = circleCosine (2 * Real.pi) n ψ := by
    unfold circleCosine
    rw [fourier_apply, fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]
  unfold articleDoublingBoundaryPoleField articleDoublingBoundaryPoleHigherSum
  simp only [h]

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
  (hδ1 : δ < 1) (c : ℝ)

include hd0 hd in
theorem extension_eq_field {t : ℝ} (ht : filledDoublingA d < t) (θ : ℝ) :
    articleBoundaryPoleExtension (filledDoublingA d) t θ =
      articleDoublingBoundaryPoleField (filledDoublingC d) d (filledDoublingA d) t (θ : AddCircle (2 * Real.pi)) := by
  rw [articleBoundaryPoleExtension_eq (filledDoublingA_pos hd0.le hd) ht, tanh_filledDoublingA hd0.le hd,
    ← filledDoubling_critical_relation hd]

/-- **The monopole of a half centre is the conjugated boundary pole field.** -/
theorem halfMonopoleLimit_eq (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (hpc : 0 < holeDist (filledDoublingA d) c p) :
    halfMonopoleLimit hd0 hd hα hα1 hδ hδ1 c p =
      filledDoublingArticleOmega d p * articleBoundaryPoleExtension (filledDoublingA d) p.1 (p.2 - c) := by
  have ha := filledDoublingA_pos hd0.le hd
  have hper (t θ : ℝ) : articleBoundaryPoleExtension (filledDoublingA d) t (θ + 2 * Real.pi - c) =
      articleBoundaryPoleExtension (filledDoublingA d) t (θ - c) := by
    have h : articlePoleVariable (filledDoublingA d) t (θ + 2 * Real.pi - c) = articlePoleVariable (filledDoublingA d) t (θ - c) := by
      unfold articlePoleVariable
      refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_periodic _)
      push_cast
      ring
    unfold articleBoundaryPoleExtension
    rw [h]
  have h := (halfMonopoleFamily_isPoleFamily hd0 hd hα hα1 hδ hδ1 c).eq_green (hd0 := hd0) (S00 := 1) le_rfl (Or.inl ⟨rfl, rfl⟩) one_pos
    (k := fun q => articleBoundaryPoleExtension (filledDoublingA d) q.1 (q.2 - c) / Real.pi) (fun q hq hqc => ?_)
    (fun t θ => by simp only [hper]) (fun q hq hne => ?_) p hp hpc
  · rw [h, filledDoublingArticleOmega_boundary hd0.le hd]
    have := Real.pi_ne_zero
    simp only [Finset.card_singleton, Nat.cast_one]
    field_simp
  · have h1 := (articleBoundaryPoleExtension_contDiffAt ha (mem_poleDomain_of_holeDist hq hqc) (n := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.1, q.2 - c)) q := by fun_prop
    exact ((ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, q.2 - c)) h1 h2).div_const _).continuousWithinAt
  · have hlt : filledDoublingA d < q.1 := lt_of_le_of_ne hq (Ne.symm hne)
    rw [filledFullGreenKernel_edge (filledDoublingC_lower hd) ((filledDoublingC_upper hd0.le).trans (by norm_num)) hd
      (filledDoubling_critical_relation hd) (zeroField_filledDoublingA hd0.le hd) hlt, extension_eq_field hd0 hd hlt,
      ← articleDoublingBoundaryPoleField_neg, neg_sub, ← AddCircle.coe_sub]

include hd0 hd in
/-- The boundary pole on the edge, in the form used for the pole fields. -/
theorem extension_edge {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    articleBoundaryPoleExtension (filledDoublingA d) (filledDoublingA d) θ =
      filledDoublingC d / (2 * d) + Real.log ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ +
        ((lerchCorrection (filledDoublingC d - Real.sqrt (1 - filledDoublingC d ^ 2)) (Complex.exp ((θ : ℂ) * Complex.I))).re +
          (lerchCorrection (filledDoublingC d + Real.sqrt (1 - filledDoublingC d ^ 2)) (Complex.exp ((θ : ℂ) * Complex.I))).re) / 2 := by
  have h3 : 0 < (Real.cosh (filledDoublingA d))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  have hz : articlePoleVariable (filledDoublingA d) (filledDoublingA d) θ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [articlePoleVariable]
  have hcr := filledDoubling_critical_relation hd
  rw [articleBoundaryPoleExtension_closed (filledDoublingA_pos hd0.le hd) le_rfl (articlePoleDomain_edge hθ), hz]
  unfold articlePoleExponentLow articlePoleExponentHigh
  rw [tanh_filledDoublingA hd0.le hd, ← hcr, filledDoubling_sech_eq hd0.le hd]
  field_simp
  ring

include hd0 hd in
theorem edge_exponents : -1 < filledDoublingC d - Real.sqrt (1 - filledDoublingC d ^ 2) ∧
    -1 < filledDoublingC d + Real.sqrt (1 - filledDoublingC d ^ 2) := by
  have h1 := filledDoublingC_pos hd
  rw [filledDoubling_sech_eq hd0.le hd]
  have h2 : (Real.cosh (filledDoublingA d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h3 : 0 < (Real.cosh (filledDoublingA d))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  constructor <;> linarith

theorem tendsto_log_edge : Tendsto (fun S : ℝ => Real.log ‖1 - Complex.exp ((S : ℂ) * Complex.I)‖ - Real.log S) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) Complex.I 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
    simpa using h1
  have h2 := (h.tendsto_slope_zero_right.norm).log (by simp)
  rw [Complex.norm_I, Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with S hS
  have hne : ‖1 - Complex.exp ((S : ℂ) * Complex.I)‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr fun h0 => ?_
    have h3 := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at h3
    have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hS.2.le hS.1
    rw [Real.cos_zero] at h4
    linarith
  have e : ‖S⁻¹ • (Complex.exp (((0 + S : ℝ) : ℂ) * Complex.I) - Complex.exp (((0 : ℝ) : ℂ) * Complex.I))‖ =
      S⁻¹ * ‖1 - Complex.exp ((S : ℂ) * Complex.I)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS.1), zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_sub_rev]
  rw [e, Real.log_mul (inv_ne_zero hS.1.ne') hne, Real.log_inv]
  ring

theorem kernelCorrection_zero (α : ℝ) :
    articleBoundaryPoleKernelSeriesCorrection α 0 = articleBoundaryPoleRegularSeriesCorrection α := by
  unfold articleBoundaryPoleKernelSeriesCorrection articleBoundaryPoleRegularSeriesCorrection
  refine tsum_congr fun n => ?_
  have h : circleCosine (2 * Real.pi) ((n + 1 : ℕ) : ℤ) 0 = 1 := by
    have := circleCosine_nat_real (n + 1) 0
    simpa using this
  rw [h, mul_one]

/-- **The regular constant of a half centre is the regular diagonal of the boundary pole.** -/
theorem logPoleOwnConstant_eq : logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c =
    filledDoublingC d / (2 * d) +
      (articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d - Real.sqrt (1 - filledDoublingC d ^ 2)) +
        articleBoundaryPoleRegularSeriesCorrection (filledDoublingC d + Real.sqrt (1 - filledDoublingC d ^ 2))) / 2 -
      Real.log (filledDoublingScale d (filledDoublingA d)) := by
  have hk := boundaryScale_pos hd0 hd
  obtain ⟨hl, hh⟩ := edge_exponents hd0 hd
  let K := logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c
  have l1 : Tendsto (fun S : ℝ => halfMonopoleLimit hd0 hd hα hα1 hδ hδ1 c (filledDoublingA d, c + S) - Real.log S) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (filledDoublingScale d (filledDoublingA d)) + K)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [halfMonopoleFamily_own_points hd0 hd hα hα1 hδ hδ1 c (show 0 < ε / 4 by positivity),
      halfMonopoleFamily_limit hd0 hd hα hα1 hδ hδ1 c (filledDoublingA d) (ε / 4) (by positivity), self_mem_nhdsWithin] with S h1 h2 hS
    have h3 := (h1 (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩).1
    have e : sidePoint (filledDoublingA d) c 1 (arcPoint S (Real.pi / 2)) = (filledDoublingA d, c + S) := by simp [sidePoint, arcPoint]
    rw [e, Real.log_mul (ne_of_gt hS) hk.ne'] at h3
    have h4 := h2 (filledDoublingA d, c + S) le_rfl le_rfl
    rw [Real.dist_eq]
    rw [abs_le] at h3 h4
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hexp : Tendsto (fun S : ℝ => Complex.exp ((S : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝[{z | ‖z‖ ≤ 1}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun S => (Complex.norm_exp_ofReal_mul_I S).le⟩
    have h : Tendsto (fun S : ℝ => Complex.exp ((S : ℂ) * Complex.I)) (𝓝 0) (𝓝 (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) :=
      (by fun_prop : Continuous fun S : ℝ => Complex.exp ((S : ℂ) * Complex.I)).tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcorr {β : ℝ} (hβ : -1 < β) : Tendsto (fun S : ℝ => (lerchCorrection β (Complex.exp ((S : ℂ) * Complex.I))).re) (𝓝[>] (0 : ℝ))
      (𝓝 (articleBoundaryPoleRegularSeriesCorrection β)) := by
    have h1 := (lerchCorrection_continuousOn hβ) 1 (by simp : (1 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 1})
    have h2 := (Complex.continuous_re.tendsto _).comp (h1.tendsto.comp hexp)
    have h3 := lerchCorrection_re_angle β 0 hβ
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, AddCircle.coe_zero, kernelCorrection_zero] at h3
    rw [h3] at h2
    exact h2
  have l2 := (tendsto_log_edge.const_add (filledDoublingC d / (2 * d))).add (((hcorr hl).add (hcorr hh)).div_const 2)
  rw [add_zero] at l2
  have l3 := l1.congr' (f₂ := fun S : ℝ => filledDoublingC d / (2 * d) +
      (Real.log ‖1 - Complex.exp ((S : ℂ) * Complex.I)‖ - Real.log S) +
      ((lerchCorrection (filledDoublingC d - Real.sqrt (1 - filledDoublingC d ^ 2)) (Complex.exp ((S : ℂ) * Complex.I))).re +
        (lerchCorrection (filledDoublingC d + Real.sqrt (1 - filledDoublingC d ^ 2)) (Complex.exp ((S : ℂ) * Complex.I))).re) / 2) (by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with S hS
    have hcos : Real.cos S ≠ 1 := by
      have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hS.2.le hS.1
      rw [Real.cos_zero] at h4
      exact h4.ne
    have hpos : 0 < holeDist (filledDoublingA d) c (filledDoublingA d, c + S) := by
      rw [holeDist_of_abs_lt (by simpa [abs_of_pos hS.1] using hS.2)]
      exact Real.sqrt_pos.mpr (by simpa using pow_pos hS.1 2)
    rw [halfMonopoleLimit_eq hd0 hd hα hα1 hδ hδ1 c _ le_rfl hpos, filledDoublingArticleOmega_boundary hd0.le hd, one_mul]
    simp only [add_sub_cancel_left]
    rw [extension_edge hd0 hd hcos]
    ring)
  have h := tendsto_nhds_unique l3 l2
  change K = _
  linarith

end

/-- **Entries between half centres**, with any number of full centres (also none). -/
theorem mixGreen_half_half {γ β : ℕ} (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β)
    {α : ℝ≥0} {d δ g R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd1 : 0 < d) {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} (pF : Fin γ → ℝ × ℝ → ℝ) (K : Fin γ → ℝ)
    (hg : 0 < g) (hG : SheetGeometry g d tF θF θH) (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) (i j : Fin β) :
    mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K (.inr j) (.inr i) =
      (if (Sum.inr j : Fin γ ⊕ Fin β) = .inr i then Real.log R else 0) +
        articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix Q d j i := by
  by_cases hij : i = j
  · subst hij
    simp only [mixGreen, halfSheetGreenEntry, if_true,
      articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix, articleDoublingHalfBoundaryPhysicalRegularMatrixEntry]
    rw [logPoleOwnConstant_eq, filledDoublingArticleOmega_boundary hd0.le hd, Q.diagonal.regularDiagonal_eq d hd1 hd, one_mul]
  · have hji : ¬ (Sum.inr j : Fin γ ⊕ Fin β) = .inr i := fun h => hij (Sum.inr_injective h).symm
    have hne : (θH j : AddCircle (2 * Real.pi)) ≠ (θH i : AddCircle (2 * Real.pi)) := fun h => by
      have h1 := hG.half_half i j hij
      rw [h, dist_self] at h1
      linarith
    have hpos : 0 < holeDist (filledDoublingA d) (θH i) (filledDoublingA d, θH j) := holeDist_pos_of_ne hne
    have h := halfMonopoleLimit_eq hd0 hd hα hα1 hδ hδ1 (θH i) (filledDoublingA d, θH j) le_rfl hpos
    obtain ⟨hl, hh⟩ := edge_exponents hd0 hd
    rw [filledDoublingArticleOmega_boundary hd0.le hd, one_mul, extension_edge hd0 hd (cos_ne_one_of_holeDist hpos),
      lerchCorrection_re_angle _ _ hl, lerchCorrection_re_angle _ _ hh] at h
    have e1 : halfLineRetraction (filledDoublingA d) (filledDoublingA d) =
        (⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)) := Subtype.ext (halfLineRetraction_eq le_rfl)
    unfold halfMonopoleLimit at h
    rw [e1] at h
    have hlog : filledGreenLogSingularOnCircle 0 0 (Q.angle d j - Q.angle d i) =
        Real.log ‖1 - Complex.exp (((θH j - θH i : ℝ) : ℂ) * Complex.I)‖ := by
      rw [← hθH j, ← hθH i, ← AddCircle.coe_sub, filledGreenLogSingularOnCircle_coe]
      unfold filledGreenLogSingularReal
      congr 4
      apply Complex.ext <;> simp
    simp only [mixGreen, halfSheetGreenEntry, if_neg hij, if_neg hji, zero_add, logPoleCrossConstant,
        articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix,
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry, if_neg (Ne.symm hij)]
    rw [h, filledDoublingArticleOmega_boundary hd0.le hd, one_mul, Q.regularValue_eq_offDiagonal_kernel d hd1 hd j i (Ne.symm hij),
      hlog, ← hθH j, ← hθH i, ← AddCircle.coe_sub]

/-- **Columns of half centres.** For a half source centre `i` and any receiving centre `j`,
`𝒢_{ji} = (log R) δ_{ji} + 𝒦_{ji}`, where `𝒦` is the matrix of the pole fields. -/
theorem mixGreen_half_column {γ β : ℕ} (P : ExactDoublingFullPoleFieldFamily γ) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β)
    {α : ℝ≥0} {d δ g R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd1 : 0 < d) {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} (pF : Fin γ → ℝ × ℝ → ℝ) (K : Fin γ → ℝ)
    (hg : 0 < g) (hG : SheetGeometry g d tF θF θH) (htF : ∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) (i : Fin β) (j : Fin γ ⊕ Fin β) :
    mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j (.inr i) =
      (if j = .inr i then Real.log R else 0) + articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q d j (.inr i) := by
  match j with
  | .inl j =>
    have hfar := hG.far j
    have hlt : filledDoublingA d < (tF j).val := by linarith
    have hpos : 0 < holeDist (filledDoublingA d) (θH i) ((tF j).val, θF j) :=
      lt_of_lt_of_le (by linarith [le_abs_self ((tF j).val - filledDoublingA d)])
        (abs_height_le_holeDist (filledDoublingA d) (θH i) ((tF j).val, θF j))
    have h := halfMonopoleLimit_eq hd0 hd hα hα1 hδ hδ1 (θH i) ((tF j).val, θF j) hlt.le hpos
    have e1 : halfLineRetraction (filledDoublingA d) (tF j).val = tF j := Subtype.ext (halfLineRetraction_eq hlt.le)
    unfold halfMonopoleLimit at h
    rw [logPolePhysicalPeriodizedSeed_far hd0.le hd (boundaryHeight d) (θH i) ((tF j).val, θF j)
      (by change filledDoublingA d + 4 ≤ (tF j).val; linarith), zero_sub, e1, extension_eq_field hd0 hd hlt] at h
    simp only [mixGreen, reduceCtorEq, if_false, zero_add]
    rw [h]
    simp only [articleDoublingOmegaConjugatedPoleFieldRegularMatrix, articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix,
      articleDoublingOmegaConjugatedBoundaryPoleField]
    rw [← htF j, ← hθF j, ← hθH i, AddCircle.coe_sub, filledDoublingArticleOmega_angle_independent hd0.le hd (tF j).val (θF j) 0]
  | .inr j => exact mixGreen_half_half Q hα hα1 hδ hδ1 hd1 pF K hg hG hθH i j

/-- **`𝒢 = (log R) Id + 𝒦`** with the matrix `𝒦` of the pole fields, for full and half centres. -/
theorem mixGreen_eq {γ β : ℕ} (P : ExactDoublingFullPoleFieldFamily γ) (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β)
    {α : ℝ≥0} {d δ g D B R : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hd1 : 0 < d) {tF : Fin γ → Ici (filledDoublingA d)} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {pF : Fin γ → ℝ × ℝ → ℝ} {K : Fin γ → ℝ}
    (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B (pF i) (K i)) (hg : 0 < g) (hD : 0 < D)
    (hG : SheetGeometry g d tF θF θH) (htF : ∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) (hgap : ∀ j, filledDoublingA d + 11 ≤ (tF j).val)
    (j i : Fin γ ⊕ Fin β) :
    mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i =
      (if j = i then Real.log R else 0) + articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q d j i := by
  rcases i with i | i
  · exact mixGreen_full_column P Q hα hα1 hδ hδ1 hd1 hF hg hD hG htF hθF hθH hgap i j
  · exact mixGreen_half_column P Q hα hα1 hδ hδ1 hd1 pF K hg hG htF hθF hθH i j


end Steklov.Realization.Analytic
