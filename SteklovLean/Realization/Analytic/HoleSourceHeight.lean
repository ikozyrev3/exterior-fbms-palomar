module

public import SteklovLean.Realization.Analytic.MixedHoleSource
public import SteklovLean.Realization.Analytic.ValueDriftSchauder

@[expose] public section

/-! For lem:sheet: the height norm of the solution on the filled sheet with a source `O(M/r²)` near one hole. The three parts
(annuli around the hole, compact part, end) are at most `B (1 + |log R|)^n M`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_ade0b38a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- First derivatives at `(t, θ)` from the unit size around the centre `(t + e^{-x₀}, θ)`. -/
theorem abs_first_le_of_reflectedDisk {b a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet b α) (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (ha : 0 ≤ a) (x : Ici a)
    (t : Ici b) (θ : ℝ) {M : ℝ}
    (hS : filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x.val)) θ a).jet ha hα1) x Real.pi ≤ M) :
    |values (J.val 1) (t, (θ : AddCircle (2 * Real.pi)))| ≤ Real.exp x.val * M ∧
    |values (J.val 2) (t, (θ : AddCircle (2 * Real.pi)))| ≤ Real.exp x.val * M := by
  set r := Real.exp (-x.val) with hr
  have hr0 : 0 < r := Real.exp_pos _
  let w := reflectedDiskJet hα J hB (t.val + r) θ a
  let U := w.jet ha hα1
  have hw0 (j : Fin 6) : w.f j (-r, 0) = values (J.val j) (t, (θ : AddCircle (2 * Real.pi))) := by
    change values (filledNeumannReflectedCoordinates hα J hB j)
      (t.val + r + -r, ((θ + 0 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [add_neg_cancel_right, add_zero]
    exact filledNeumannReflectedCoordinates_restrict hα J hB j t _
  have hz : ((r * Real.cos Real.pi, r * Real.sin Real.pi) : ℝ × ℝ) = (-r, 0) := by
    rw [Real.cos_pi, Real.sin_pi]
    ext <;> simp
  have hc := w.coordinates_real ha hα1 x Real.pi
  dsimp only at hc
  rw [← hr] at hc
  have e1 : values (U.val 1) (x, (Real.pi : AddCircle (2 * Real.pi))) =
      r * values (J.val 1) (t, (θ : AddCircle (2 * Real.pi))) := by
    refine hc.2.1.trans ?_
    rw [hz, hw0, hw0, Real.cos_pi, Real.sin_pi]
    ring
  have e2 : values (U.val 2) (x, (Real.pi : AddCircle (2 * Real.pi))) =
      -(r * values (J.val 2) (t, (θ : AddCircle (2 * Real.pi)))) := by
    refine hc.2.2.1.trans ?_
    rw [hz, hw0, hw0, Real.cos_pi, Real.sin_pi]
    ring
  obtain ⟨f1, f2⟩ := abs_first_le_filledUnitC2Size U x Real.pi
  rw [e1, abs_mul, abs_of_pos hr0] at f1
  rw [e2, abs_neg, abs_mul, abs_of_pos hr0] at f2
  have hE : Real.exp x.val * r = 1 := by rw [hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key {y : ℝ} (h : r * y ≤ M) : y ≤ Real.exp x.val * M := by
    calc y = Real.exp x.val * (r * y) := by rw [← mul_assoc, hE, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  exact ⟨key (f1.trans hS), key (f2.trans hS)⟩

/-- `compact_patch_norm_le` with a bound for the values only. -/
theorem compact_patch_norm_le_of_values {b : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet b α) (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) {ρ h Λ T : ℝ} (hρ : 0 < ρ)
    (ha : 0 ≤ Real.log ρ⁻¹) (hh : 0 ≤ h) (hΛ : 1 ≤ Λ) (hT : 0 ≤ T) (k : ℕ) (D : Set (FilledCylinder b))
    (hsize : ∀ (t : Ici b) (θ : ℝ), (t, (θ : AddCircle (2 * Real.pi))) ∈ D →
      ∀ x : Ici (Real.log ρ⁻¹), Real.log ρ⁻¹ + 5 * k ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2))) θ
        (Real.log ρ⁻¹)).jet ha hα1) x φ ≤ Λ * T)
    (hvalue : ∀ p ∈ D, |values (J.val 0) p| ≤ T) :
    filledScaledPatchC2Norm h D J ≤
      9 * (132 * Λ * Real.exp 6) * (max 1 h ^ 3 * ((ρ⁻¹) ^ 3 * Real.exp (15 * k) * T)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let x0 : Ici (Real.log ρ⁻¹) := ⟨Real.log ρ⁻¹ + 5 * k + 2, by simp only [mem_Ici]; linarith⟩
  have hx0 : 0 ≤ x0.val := ha.trans x0.property
  have hΛT : 0 ≤ Λ * T := by positivity
  have hsec := second_derivatives_on_set hα hα1 J hB ha x0 (l := Real.log ρ⁻¹ + 5 * k) (by linarith) le_rfl D
    hΛT hsize
  have hEe : Real.exp (3 * x0.val) = (ρ⁻¹) ^ 3 * Real.exp (15 * k) * Real.exp 6 := by
    have e1 : (ρ⁻¹) ^ 3 = Real.exp (3 * Real.log ρ⁻¹) := by
      rw [show 3 * Real.log ρ⁻¹ = (3 : ℕ) * Real.log ρ⁻¹ by norm_num, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr hρ)]
    rw [e1, ← Real.exp_add, ← Real.exp_add]
    congr 1
    change 3 * (Real.log ρ⁻¹ + 5 * (k : ℝ) + 2) = _
    ring
  have hE1 : 1 ≤ Real.exp (3 * x0.val) := Real.one_le_exp (by linarith)
  have hE3 : Real.exp x0.val ≤ Real.exp (3 * x0.val) := Real.exp_le_exp.mpr (by linarith)
  rw [hEe] at hsec hE1 hE3
  set E := (ρ⁻¹) ^ 3 * Real.exp (15 * k) * Real.exp 6 with hE
  have hΛTE : 0 ≤ Λ * T * E := mul_nonneg hΛT (by linarith)
  have hbd (p : FilledCylinder b) (hp : p ∈ D) (i : Fin 6) : |values (J.val i) p| ≤ 132 * (Λ * T) * E := by
    by_cases hi : i = 3 ∨ i = 4 ∨ i = 5
    · refine ((hsec i hi).1 p hp).trans ?_
      linarith
    · have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have f0 : |values (J.val 0) p| ≤ 132 * (Λ * T) * E := by
        have h1 : T ≤ Λ * T := le_mul_of_one_le_left hT hΛ
        have h2 : Λ * T ≤ Λ * T * E := le_mul_of_one_le_right hΛT hE1
        linarith [hvalue p hp]
      obtain ⟨t, ψ⟩ := p
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
      obtain ⟨f1, f2⟩ := abs_first_le_of_reflectedDisk hα hα1 J hB ha x0 t θ
        (hsize t θ hp x0 (by change _ ≤ Real.log ρ⁻¹ + 5 * (k : ℝ) + 2; linarith) Real.pi)
      have h3 : Real.exp x0.val * (Λ * T) ≤ 132 * (Λ * T) * E := by
        have := mul_le_mul_of_nonneg_right hE3 hΛT
        linarith
      rcases hcase with rfl | rfl | rfl
      · exact f0
      · exact f1.trans h3
      · exact f2.trans h3
  refine (scaledPatchC2Norm_le_of_bounds J D hh hα1 (by linarith) hbd
    (fun i hi => (hsec i hi).2)).trans (le_of_eq ?_)
  rw [hE]; ring

/-- The scaled norm at scale one bounds every component. -/
theorem abs_le_filledScaledPatchC2Norm_one {a : ℝ} {α : ℝ≥0} (D : Set (FilledCylinder a)) (E : FilledC2HolderJet a α)
    {p : FilledCylinder a} (hp : p ∈ D) (i : Fin 6) : |values (E.val i) p| ≤ filledScaledPatchC2Norm 1 D E := by
  have hv := (values (sourceRestriction D (E.val i))).norm_coe_le_norm ⟨p, hp⟩
  refine le_trans hv ?_
  unfold filledScaledPatchC2Norm
  simp only [one_pow, one_smul, Real.one_rpow, one_mul]
  have n (i : Fin 6) := norm_nonneg (values (sourceRestriction D (E.val i)))
  have q (i : Fin 6) := norm_nonneg (quotient (sourceRestriction D (E.val i)))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [n 0, n 1, n 2, n 3, n 4, n 5, q 3, q 4, q 5]

/-- The scaled norm bounds the values. -/
theorem abs_value_le_filledScaledPatchC2Norm {a h : ℝ} {α : ℝ≥0} (hh : 0 ≤ h) (D : Set (FilledCylinder a))
    (E : FilledC2HolderJet a α) {p : FilledCylinder a} (hp : p ∈ D) :
    |values (E.val 0) p| ≤ filledScaledPatchC2Norm h D E := by
  have hv := (values (sourceRestriction D (E.val 0))).norm_coe_le_norm ⟨p, hp⟩
  refine le_trans hv ?_
  unfold filledScaledPatchC2Norm
  simp only [pow_zero, one_smul]
  have n (i : Fin 6) (m : ℕ) := norm_nonneg (h ^ m • values (sourceRestriction D (E.val i)))
  have q (i : Fin 6) : 0 ≤ h ^ 2 * h ^ (α : ℝ) * ‖quotient (sourceRestriction D (E.val i))‖ := by positivity
  linarith [n 1 1, n 2 1, n 3 2, n 4 2, n 5 2, q 3, q 4, q 5]

section
variable {d δ R M : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) (hM : 0 ≤ M)
  (q : CompactFourSource α)

/-- `holeSourceField` as a jet on the closed sheet. -/
def holeSourceJet : FilledC2HolderJet (filledDoublingA d) α :=
  let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
  filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2

theorem holeSourceJet_value (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) :
    values ((holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q).val 0) (cylinderPoint (filledDoublingA d) p) =
      holeSourceField hd0 hd hα hα1 hδ hδ1 t θ0 q p :=
  filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le _ _ p hp

theorem holeSourceJet_neumann (θ : AddCircle (2 * Real.pi)) :
    filledJetRobinValue 0 (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q) θ = 0 :=
  filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _
    (filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q).2.1 θ

variable {q}
variable (h : IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R M q)
include hR hR1 hM h

/-- Values of the solution on `t ≤ b`. -/
theorem holeSourceJet_value_le {L b : ℝ} (ht : t.val ≤ filledDoublingT d + L) (p : FilledCylinder (filledDoublingA d))
    (hp : p.1.val ≤ b) : |values ((holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q).val 0) p| ≤
      |holeGlobalNativeStripPatchBound α δ L d t.val b R (holeSourceDataNorm α R M)| := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
  have hb := holeSource_scaled hd0 hd t θ0 hR hR1 hα hM h.toIsHoleSource
  have hglobal := holeSource_global_value_bound hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM h.toIsHoleSource
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have h1 := filledPeriodizedCorrection_global_native_strip_C2_bound_of_norm hd0 hd hδ hδ1 hα hα1 t θ0 hN hR hR1 ht q.val
    q.property (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) _ hc.2.2.2 hb hglobal
    {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b} (fun p hp => hp) (h := R / 4) (by positivity) le_rfl
  exact (abs_value_le_filledScaledPatchC2Norm (by positivity) _ _ (show p ∈ {p | p.1.val ≤ b} from hp)).trans
    (h1.trans (le_abs_self _))

/-- The crude bound of the norm. -/
theorem holeSourceJet_norm_le {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) :
    ‖holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q‖ ≤
      128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 * (M / R ^ 2) / R ^ (α : ℝ)) := by
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hΩ := filledOmegaC2JetBound_nonneg
  have hP := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have h1 := filledPeriodizedCorrection_polynomial_norm_bound hd0 hd hδ hδ1 hα1.le t ht θ0 hR hR1 q.val q.property
    (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) _ hc.2.2.2
  have h2 := norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le
    (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).1 (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).2
  have h3 : filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 * sourceScaledHolderNorm R q.val / R ^ (α : ℝ) ≤
      filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 * (M / R ^ 2) / R ^ (α : ℝ) := by
    have := h.scaled
    gcongr
  refine h2.trans ?_
  have h4 : |(filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).1| +
      16 * ‖(filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).2‖ ≤
      16 * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 * (M / R ^ 2) / R ^ (α : ℝ)) := by
    have := abs_nonneg (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).1
    linarith
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

/-- `r²` times the source on strips around the hole itself. -/
theorem holeSourceJet_own_strip (hcase : t.val = filledDoublingA d ∨ filledDoublingA d + 1 ≤ t.val) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip (Real.log (centreScale d t.val)) l l')
      (sourceProduct (logPolarSquare (log_centreScale_nonneg d t.val) hα1.le)
        (centrePull (filledDoublingA d) t.val θ0 (log_centreScale_nonneg d t.val)
          (nativeCorrectionSource hd0.le hd hα1.le (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q))))‖ ≤ 8064 * M := by
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hg := nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1
  have hglob : R ^ 2 * sourceScaledHolderNorm R q.val ≤ M := by
    have := mul_le_mul_of_nonneg_left h.scaled (sq_nonneg R)
    rwa [mul_div_cancel₀ _ (pow_pos hR 2).ne'] at this
  have ha0 := log_centreScale_nonneg d t.val
  rcases hcase with e | hfar
  · have e' : t = ⟨filledDoublingA d, mem_Ici.mpr le_rfl⟩ := Subtype.ext e
    subst e'
    exact periodizedSource_strip_bound hd0.le hd _ rfl θ0 hα1.le hR q.val h.far hglob h.annuli _ hg ha0 l l'
  · refine periodizedSource_interior_strip_bound hd0.le hd t θ0 hα1.le hR q.val h.far hglob h.annuli _ hg ha0
      (scale_mul_exp_centreScale d t.val) ?_ l l'
    have : Real.exp (-Real.log (centreScale d t.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith

/-- `r²` times the source on strips around a point at distance at least `2ρ + e^{-a}` from the hole. -/
theorem holeSourceJet_far_strip {ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (s : Ici (filledDoublingA d)) (θ : ℝ)
    (hfar : 2 * ρ + Real.exp (-a) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
      FilledCylinder (filledDoublingA d)) (t, (θ0 : AddCircle (2 * Real.pi)))) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l') (sourceProduct (logPolarSquare ha hα1.le)
      (centrePull (filledDoublingA d) s.val θ ha
        (nativeCorrectionSource hd0.le hd hα1.le (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q))))‖ ≤
      41472 * (filledDoublingScale d (s.val + 1) ^ 2 *
        (M * max 1 (filledDoublingScale d t.val) / (ρ ^ 2 * ρ ^ (α : ℝ)))) := by
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hglob : R ^ 2 * sourceScaledHolderNorm R q.val ≤ M := by
    have := mul_le_mul_of_nonneg_left h.scaled (sq_nonneg R)
    rwa [mul_div_cancel₀ _ (pow_pos hR 2).ne'] at this
  exact periodizedSource_far_strip_bound_general hd0.le hd t θ0 hα1.le hR q.val h.far hglob h.annuli hM hρ hρ1 _
    (nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1) ha s θ hfar l l'

end

/-- **Compact part**, with abstract parameters `T`, `K`, `k`. -/
theorem holeSourceJet_compact {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R M ρ b : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ),
      0 < R → R ≤ 1 → ∀ (hδ : 0 < δ) (hδ1 : δ < 1), 0 ≤ M → 0 < ρ → ρ ≤ 1 → ∀ q : CompactFourSource α,
      IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R M q →
      ∀ {T K : ℝ}, 0 < T → T ≤ K →
      (∀ p : FilledCylinder (filledDoublingA d), p.1.val ≤ b + 2 →
        |values ((holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q).val 0) p| ≤ T) →
      41472 * (filledDoublingScale d (b + 2) ^ 2 *
        (M * max 1 (filledDoublingScale d t.val) / (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T →
      129600 * ‖holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q‖ ≤ K →
      ∀ k : ℕ, ((1 + (α : ℝ)) / 2) ^ k * Real.log (K / T) ≤ 1 →
      filledScaledPatchC2Norm 1 {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b ∧
          4 * ρ ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))} (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q) ≤
        Λ * ((ρ⁻¹) ^ 3 * Real.exp (15 * k) * T) := by
  obtain ⟨Λ, hΛ, hS⟩ := nativeCorrection_value_schauder hα hα1
  refine ⟨9 * (132 * Λ * Real.exp 6), ?_, ?_⟩
  · nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
  intro d δ R M ρ b hd0 hd t θ0 hR hR1 hδ hδ1 hM hρ hρ1 q hq T K hT hTK hv hsrc hK k hk
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg ((one_le_inv₀ hρ).mpr hρ1)
  have hea : Real.exp (-Real.log ρ⁻¹) = ρ := by
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hρ), inv_inv]
  have hr0 := Real.exp_pos (-(Real.log ρ⁻¹ + 5 * k + 2))
  have hrρ : Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) ≤ ρ :=
    (Real.exp_le_exp.mpr (by linarith)).trans hea.le
  have hM1 : 0 ≤ M * max 1 (filledDoublingScale d t.val) := mul_nonneg hM (zero_le_one.trans (le_max_left _ _))
  have hfin := compact_patch_norm_le_of_values hα hα1.le (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q)
    (holeSourceJet_neumann hd0 hd t θ0 hα hα1 hδ hδ1 q) (h := 1) hρ ha zero_le_one hΛ hT.le k
    {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b ∧ 4 * ρ ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
    (fun u θ hp x hx φ => ?_) (fun p hp => hv p (by linarith [hp.1]))
  · rwa [max_self, one_pow, one_mul] at hfin
  have hu : filledDoublingA d ≤ u.val := u.property
  have hub : u.val ≤ b := hp.1
  let s : Ici (filledDoublingA d) :=
    ⟨u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)), by simp only [mem_Ici]; linarith⟩
  have hs : s.val + 1 ≤ b + 2 := by
    change u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) + 1 ≤ b + 2
    linarith
  have hsa : filledDoublingA d ≤ s.val := s.property
  have h1 : dist ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
      (s, (θ : AddCircle (2 * Real.pi))) ≤ ρ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    change |u.val - (u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)))| ≤ ρ
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hr0]
    exact hrρ
  have h2 := dist_triangle ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
    (s, (θ : AddCircle (2 * Real.pi))) (t, (θ0 : AddCircle (2 * Real.pi)))
  exact hS hd0.le hd hδ.le hδ1.le _ _ hc.2.1 s.val θ s.property ha hT hTK hK
    (fun p hp => hv p (hp.trans hs))
    (fun x _ => (holeSourceJet_far_strip hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM hq hρ hρ1 ha s θ
      (by rw [hea]; linarith [hp.2]) _ _).trans
        (scale_source_monotone_of_le hd0.le hd α hM1 hρ (by linarith) hs hsrc)) k hk x hx φ

/-- **End**: the limit and the weighted norm for `t > t₁ + 10`, from the bounds on `t₁ + 8 ≤ t ≤ t₁ + 11`. -/
theorem holeSourceJet_end {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A : ℝ, ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ) (q : CompactFourSource α)
      {M : ℝ}, 0 ≤ M →
      (∀ p ∈ filledRadialStrip (filledDoublingA d) (t.val + 8) (t.val + 8 + 3),
        ∀ i : Fin 6, |values ((holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q).val i) p| ≤ M) →
      let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
      |z.1| ≤ A * (1 + |d|⁻¹) * Real.exp (δ * t.val) * M ∧
      ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | t.val + 8 + 2 < p.1.val} (z.2.val i)‖ ≤
        A * (1 + |d|⁻¹) * Real.exp (δ * t.val) * M := by
  refine ⟨endCutoffConstant α δ * (Real.exp (δ * 8) * (2 * omegaDivisionConstant 11 ^ 3)), ?_⟩
  intro d hd0 hd t θ0 q M hM hstrip z
  obtain ⟨n0, n1⟩ := norm_end_strip_le_global hd0 hd hα1.le hδ.le hδ1.le z.1 z.2 hM
    (fun p hp i _ => hstrip p hp i)
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hzero (p : FilledCylinder (filledDoublingA d)) (hp : t.val + 8 < p.1.val) :
      filledWeightedEndJacobi δ z.1 z.2 p = 0 := by
    rw [hc.1 p, filledPhysicalPeriodizedForcing_zero_far hd0.le hd t θ0 _ q.property p hp.le, mul_zero]
  obtain ⟨r0, r1⟩ := filledEnd_cutoff_estimate hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)
    hd hd0.ne' (filledDoublingA_nonneg hd) hδ hδ1 (zeroField_filledDoublingA hd0.le hd)
    (filledDoubling_critical_relation hd) z.1 z.2 (by linarith [show filledDoublingA d ≤ t.val from t.property]) hzero n0 n1
  have hfin : endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * (t.val + 8)) *
      (2 * (omegaDivisionConstant 11 ^ 3 * M))) =
      endCutoffConstant α δ * (Real.exp (δ * 8) * (2 * omegaDivisionConstant 11 ^ 3)) * (1 + |d|⁻¹) *
        Real.exp (δ * t.val) * M := by
    rw [show δ * (t.val + 8) = δ * t.val + δ * 8 by ring, Real.exp_add]; ring
  exact ⟨r0.trans_eq hfin, fun i => (r1 i).trans_eq hfin⟩

set_option maxHeartbeats 800000 in
/-- The choice of `T`, `K` for a source of size `M` near a hole and every admissible number `k` of strips. -/
theorem exists_hole_parameters {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E0 : ℝ}, 1 ≤ E0 → ∀ m' : ℕ,
    ∃ (B0 : ℝ) (n : ℕ), 1 ≤ B0 ∧ ∀ {d R M t : ℝ}, FilledPole d → d ≤ 1 / 2 → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < M → filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E0 * (1 + |Real.log R|) ^ m' →
      ∃ (T K : ℝ), 0 < T ∧ T ≤ K ∧ ((1 + (α : ℝ)) / 2) ^ k * Real.log (K / T) ≤ 1 ∧
        |holeGlobalNativeStripPatchBound α δ L d t (filledDoublingT d + L + 2) R (holeSourceDataNorm α R M)| ≤ T ∧
        8064 * M ≤ T ∧
        41472 * (filledDoublingScale d (filledDoublingT d + L + 2) ^ 2 * (M * max 1 (filledDoublingScale d t) /
          ((Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ 2 *
            (Real.exp (-(Real.log (centreScale d t) + 5 * k)) / 6) ^ (α : ℝ)))) ≤ T ∧
        129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 * (M / R ^ 2) /
          R ^ (α : ℝ))) ≤ K ∧
        Real.exp (5 * k) ≤ B0 * (1 + |Real.log R|) ^ n ∧ T ≤ B0 * (1 + |Real.log R|) ^ n * M := by
  have hG := holeGlobalMetricResidualConstant_pos hα
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hF := receivingValueConormalTraceFactor_pos
  have hΩ := filledOmegaC2JetBound_nonneg
  have hPc := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  obtain ⟨B, hB, hrate⟩ := receiving_trace_bound_rate (L := L) hα hδ hδ1 hL hC
  set β := (1 + (α : ℝ)) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by linarith
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hβ1
  set P := B / holeGlobalMetricResidualConstant α / (receivingValueConormalTraceFactor * 1024) with hP
  have hP0 : 0 ≤ P := by positivity
  set Q := 129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * C ^ 41)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set B2 := 1 + Q with hB2
  have hB21 : 1 ≤ B2 := by linarith
  have hsc := one_le_stripCountConstant β hB21
  refine ⟨Real.exp (5 * (m0 : ℝ)) * stripCountConstant β B2, 5 * ⌈1 / Real.log β⁻¹⌉₊,
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hsc, fun {E0} hE01 m' => ?_⟩
  set c2 := 41472 * (3 * Real.exp (L + 2)) ^ 6 * 216 * C ^ 60 with hc2
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨E0 + (P + 8064 + c2 * E0 ^ 3), 104 + 3 * m', by have := mul_nonneg hc20 (pow_nonneg (zero_le_one.trans hE01) 3); linarith, ?_⟩
  intro d R M t hd0 hd hR hR1 hdY hM ht0 ht k hklo hE
  obtain ⟨k0, hX1, hk1, hek⟩ := exists_strip_count hβ0 hβ1 hB21 hR hR1
  set Y := 1 + |Real.log R| with hY
  have hY1 : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hY0 : 0 < Y := by linarith
  set X := B2 * Y ^ 41 * (R ^ 2)⁻¹ with hX
  have hX0 : 0 < X := by linarith
  have hkk : k0 + m0 ≤ k := by
    have h1 : Real.exp (5 * ((k0 + m0 : ℕ) : ℝ)) ≤ Real.exp (5 * k) := by
      refine le_trans ?_ hklo
      have e : Real.exp (5 * ((k0 + m0 : ℕ) : ℝ)) = Real.exp (5 * (m0 : ℝ)) * Real.exp (5 * k0) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left hek (Real.exp_pos _).le
    have h2 := Real.exp_le_exp.mp h1
    exact_mod_cast (by linarith : ((k0 + m0 : ℕ) : ℝ) ≤ k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkk
  have hEn : 0 ≤ E0 * Y ^ m' := by positivity
  set T := (P + 8064) * Y ^ 44 * M + c2 * Y ^ 60 * (E0 * Y ^ m') ^ 3 * M with hT
  have hY44 : 1 ≤ Y ^ 44 := one_le_pow₀ hY1
  have ht2 : 0 ≤ c2 * Y ^ 60 * (E0 * Y ^ m') ^ 3 * M := by positivity
  have ht3 : 0 ≤ P * Y ^ 44 * M := by positivity
  have ht4 : 8064 * M ≤ 8064 * Y ^ 44 * M :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hY44) hM.le
  have hTe : T = P * Y ^ 44 * M + 8064 * Y ^ 44 * M + c2 * Y ^ 60 * (E0 * Y ^ m') ^ 3 * M := by rw [hT]; ring
  have hTM : 8064 * M ≤ T := by linarith
  have hMT : M ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  refine ⟨T, max (X ^ 2 * M) T, hT0, le_max_right _ _, ?_, ?_, hTM, ?_, ?_, ?_, ?_⟩
  · -- the number of strips
    have h1 : max (X ^ 2 * M) T / T ≤ X ^ 2 := by
      rw [div_le_iff₀ hT0]
      have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
      exact max_le (mul_le_mul_of_nonneg_left hMT (by positivity)) (le_mul_of_one_le_left hT0.le hX2)
    have h2 : 0 < max (X ^ 2 * M) T / T := div_pos (hT0.trans_le (le_max_right _ _)) hT0
    have h3 : Real.log (max (X ^ 2 * M) T / T) ≤ 2 * Real.log X := by
      refine (Real.log_le_log h2 h1).trans_eq ?_
      rw [Real.log_pow]
      norm_num
    have h4 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h5 : β ^ k ≤ 1 / 2 * β ^ k0 := by
      rw [hm, pow_add, pow_add, mul_assoc, mul_comm]
      have h6 : β ^ m0 * β ^ m ≤ 1 / 2 * 1 := mul_le_mul hm0.le (pow_le_one₀ hβ0.le hβ1.le) (by positivity) (by norm_num)
      rw [mul_one] at h6
      exact mul_le_mul_of_nonneg_right h6 (by positivity)
    calc _ ≤ β ^ k * (2 * Real.log X) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 1 / 2 * β ^ k0 * (2 * Real.log X) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = β ^ k0 * Real.log X := by ring
      _ ≤ 1 := hk1
  · -- the values
    have hN : 0 ≤ holeSourceDataNorm α R M := by unfold holeSourceDataNorm; positivity
    have h1 := hrate hd0 hd ht0 ht (b := filledDoublingT d + L + 2)
      ⟨by have := doublingA_le_T hd0 hd; linarith, le_rfl⟩ hR hdY hN
    have e : B * R * Y ^ 44 * holeSourceDataNorm α R M =
        receivingValueConormalTraceFactor * (1024 * (P * Y ^ 44 * M)) := by
      unfold holeSourceDataNorm
      rw [hP]
      field_simp
    rw [e] at h1
    have h2 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hF) (by norm_num)
    have h3 : 0 ≤ 8064 * Y ^ 44 * M := by positivity
    linarith
  · -- the source away from the hole
    have hSG : 0 < holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α := by linarith
    have h1 := far_source_le_full (R := 1) (N := M / (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α))
      hα hα1 hL hC hY1 hd0 hd hdY one_pos le_rfl (by positivity) ht0 ht k hE
    have e1 : (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 1 *
        (M / (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α)) = M := by field_simp
    rw [e1] at h1
    refine h1.trans ?_
    have e2 : 41472 * (3 * Real.exp (L + 2)) ^ 6 *
        (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * 216 * C ^ 60 * Y ^ 60 *
          (E0 * Y ^ m') ^ 3 * (M / (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α)) =
        c2 * Y ^ 60 * (E0 * Y ^ m') ^ 3 * M := by
      rw [hc2]
      field_simp
    rw [e2]
    have h3 : 0 ≤ 8064 * Y ^ 44 * M := by positivity
    linarith
  · -- the crude norm
    refine le_trans ?_ (le_max_left _ _)
    have h1 : (1 / |d|) ^ 41 ≤ (C * Y) ^ 41 := pow_le_pow_left₀ (by positivity) hdY 41
    have hRα : R ≤ R ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hR.le hR1 α.coe_nonneg hα1.le
    have hY41 : 1 ≤ Y ^ 41 := one_le_pow₀ hY1
    calc _ ≤ 129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (C * Y) ^ 41 * (M / R ^ 2) /
          R)) := by gcongr
      _ = Q * Y ^ 41 * M / R ^ 3 := by rw [hQ]; field_simp
      _ ≤ B2 ^ 2 * (Y ^ 41) ^ 2 * M / R ^ 4 := by
        have h2 : Q ≤ B2 ^ 2 := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hB21 two_ne_zero)
        have h3 : Y ^ 41 ≤ (Y ^ 41) ^ 2 := le_self_pow₀ hY41 (by norm_num)
        have h4 : R ^ 4 ≤ R ^ 3 := pow_le_pow_of_le_one hR.le hR1 (by norm_num)
        gcongr
      _ = _ := by rw [hX]; field_simp
  · refine hE.trans ?_
    have h1 : Y ^ m' ≤ Y ^ (104 + 3 * m') := pow_le_pow_right₀ hY1 (by omega)
    have h2 : E0 ≤ E0 + (P + 8064 + c2 * E0 ^ 3) := by
      have : 0 ≤ c2 * E0 ^ 3 := by positivity
      linarith
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  · have h1 : Y ^ 44 ≤ Y ^ (104 + 3 * m') := pow_le_pow_right₀ hY1 (by omega)
    have h2 : Y ^ (60 + 3 * m') ≤ Y ^ (104 + 3 * m') := pow_le_pow_right₀ hY1 (by omega)
    have h3 : 0 ≤ E0 * Y ^ (104 + 3 * m') * M := by positivity
    calc T = (P + 8064) * Y ^ 44 * M + c2 * E0 ^ 3 * Y ^ (60 + 3 * m') * M := by rw [hT]; ring
      _ ≤ (P + 8064) * Y ^ (104 + 3 * m') * M + c2 * E0 ^ 3 * Y ^ (104 + 3 * m') * M := by gcongr
      _ ≤ _ := by linarith

/-- **The height norm of the solution with a source near one hole, for every admissible number `k` of strips.** There are
`B₁`, `n₁` and, for all `E`, `e`, constants `B` and `n` such that for `1/|d| ≤ C (1 + |log R|)`, `Y = 1 + |log R|`,
every centre `(t₁, θ₀)`, half or at distance at least one from the boundary, with `t₁ + 11 ≤ T_d + L`, and every source of size
`M > 0` around a hole of radius `R`, with `x₁ = log (max 1 k(t₁)) + 5k` for every `k` with `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`: the unit `C^{2,α}` size
in log-polar coordinates around the centre is at most `B (1 + |log R|)^n M` for all `-log r ≥ x₁`, the `C^{2,α}` norm at distance
at least `(2/3) e^{-x₁}` on `t ≤ T_d + L` is at most `B (1 + |log R|)^n M`, and so are the limit at the end and the weighted norm
for `t > t₁ + 10`. -/
theorem holeSource_height_norm_at {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 0 ≤ L) (hC : 1 ≤ C) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {d R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ),
      (t.val = filledDoublingA d ∨ filledDoublingA d + 1 ≤ t.val) → t.val + 11 ≤ filledDoublingT d + L → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < M → ∀ q : CompactFourSource α,
      IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)) R M q →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
      ∀ x1 : ℝ, x1 = Real.log (centreScale d t.val) + 5 * k → Real.exp x1 ≤ B * (1 + |Real.log R|) ^ n ∧
        (∀ x : Ici (Real.log (centreScale d t.val)), x1 ≤ x.val → ∀ φ : ℝ,
          filledUnitC2Size ((reflectedDiskJet hα (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q)
            (holeSourceJet_neumann hd0 hd t θ0 hα hα1 hδ hδ1 q) t.val θ0 (Real.log (centreScale d t.val))).jet
              (log_centreScale_nonneg d t.val) hα1.le) x φ ≤ B * (1 + |Real.log R|) ^ n * M) ∧
        filledScaledPatchC2Norm 1 {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ filledDoublingT d + L ∧
          4 * (Real.exp (-x1) / 6) ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
          (holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q) ≤ B * (1 + |Real.log R|) ^ n * M ∧
        |(filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).1| ≤ B * (1 + |Real.log R|) ^ n * M ∧
        ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | t.val + 8 + 2 < p.1.val}
          ((filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q).2.val i)‖ ≤ B * (1 + |Real.log R|) ^ n * M := by
  obtain ⟨Λ1, hΛ1, h1⟩ := nativeCorrection_value_schauder hα hα1
  obtain ⟨Λ2, hΛ2, h2⟩ := holeSourceJet_compact hα hα1
  obtain ⟨A, h3⟩ := holeSourceJet_end hα hα1 hδ hδ1
  obtain ⟨Bs, ns, hBs, hpar⟩ := exists_hole_parameters hα hα1 hδ hδ1 hL hC
  refine ⟨Bs, ns, hBs, fun {E} hE e => ?_⟩
  obtain ⟨B0', n0', hB0', hpar⟩ := hpar hE e
  -- one constant for `e^{5k}` and `T`
  obtain ⟨B0, hB0d⟩ : ∃ B0, B0 = B0' + E := ⟨_, rfl⟩
  obtain ⟨n0, hn0d⟩ : ∃ n0, n0 = n0' + e := ⟨_, rfl⟩
  have hB0 : 1 ≤ B0 := by linarith
  obtain ⟨B1, n1, hB1, hc1⟩ := full_height_constants (A := A) hΛ1 hΛ2 hC hB0 hL n0
  obtain ⟨B2, n2, hB2, hc2⟩ := full_height_constants (A := A) hΛ1 hΛ2 hC hB1 hL n1
  refine ⟨B1 * B2, n1 + n2, one_le_mul_of_one_le_of_one_le hB1 hB2, ?_⟩
  intro d R M hd0 hd t θ0 hcase ht hR hR1 hdY hM q hq k hklo hkE x1 hx1
  have hta : filledDoublingA d ≤ t.val := t.property
  have ht' : t.val ≤ filledDoublingT d + L := by linarith
  obtain ⟨T, K, hT, hTK, hk, hV, hTM, hsrc, hK, hek, hTB⟩ := hpar hd0 hd hR hR1 hdY hM hta ht' k hklo hkE
  set Y := 1 + |Real.log R| with hY
  have hY1 : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hBY : B0' * Y ^ n0' ≤ B0 * Y ^ n0 := mul_le_mul (by linarith) (pow_le_pow_right₀ hY1 (by omega)) (by positivity)
    (by linarith)
  replace hek := hek.trans hBY
  replace hTB := hTB.trans (mul_le_mul_of_nonneg_right hBY hM.le)
  obtain ⟨c1, c2, c3, -⟩ := hc1 hY1 hM.le hT.le hd0 hd hδ hδ1 hdY hta ht' hek hTB
  have hκ := log_centreScale_nonneg d t.val
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← hx1] at c1 c3 hsrc
  have hb1 : B1 * Y ^ n1 * M ≤ B1 * B2 * Y ^ (n1 + n2) * M := by
    have h4 : 1 ≤ B2 * Y ^ n2 := one_le_mul_of_one_le_of_one_le hB2 (one_le_pow₀ hY1)
    calc _ ≤ B1 * Y ^ n1 * M * (B2 * Y ^ n2) := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring
  have hb1' : B1 * Y ^ n1 ≤ B1 * B2 * Y ^ (n1 + n2) := by
    have h4 : 1 ≤ B2 * Y ^ n2 := one_le_mul_of_one_le_of_one_le hB2 (one_le_pow₀ hY1)
    calc _ ≤ B1 * Y ^ n1 * (B2 * Y ^ n2) := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring
  have hval (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ filledDoublingT d + L + 2) :
      |values ((holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q).val 0) p| ≤ T :=
    (holeSourceJet_value_le hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM.le hq ht' p hp).trans hV
  have hnorm : 129600 * ‖holeSourceJet hd0 hd t θ0 hα hα1 hδ hδ1 q‖ ≤ K :=
    (mul_le_mul_of_nonneg_left (holeSourceJet_norm_le hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM.le hq ht') (by norm_num)).trans hK
  have hρ : 0 < Real.exp (-x1) / 6 := by positivity
  have hρ1 : Real.exp (-x1) / 6 ≤ 1 / 6 := by
    have : Real.exp (-x1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hcomp := (h2 hd0 hd t θ0 hR hR1 hδ hδ1 hM.le hρ (by linarith) q hq (b := filledDoublingT d + L) hT hTK hval hsrc
    hnorm k hk).trans c3
  have hend := h3 hd0 hd t θ0 q (M := B1 * Y ^ n1 * M) (by positivity) fun p hp i => by
    refine (abs_le_filledScaledPatchC2Norm_one _ _ ?_ i).trans hcomp
    refine ⟨hp.2.trans (by linarith), ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    change _ ≤ dist p.1.val t.val
    rw [Real.dist_eq]
    have := hp.1
    exact le_trans (by linarith) (le_abs_self _)
  have hend2 : A * (1 + |d|⁻¹) * Real.exp (δ * t.val) * (B1 * Y ^ n1 * M) ≤ B1 * B2 * Y ^ (n1 + n2) * M := by
    have h5 := (hc2 (k := 0) (T := B1 * Y ^ n1 * M) hY1 hM.le (by positivity) hd0 hd hδ hδ1 hdY hta ht'
      (by
        rw [Nat.cast_zero, mul_zero, Real.exp_zero]
        exact one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hY1)) le_rfl).2.2.2
    rw [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h5
    refine h5.trans ?_
    have h4 : 1 ≤ B1 * Y ^ n1 := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hY1)
    calc _ ≤ B2 * Y ^ n2 * M * (B1 * Y ^ n1) := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring
  refine ⟨c1.trans hb1', fun x hx φ => ?_, hcomp.trans hb1, hend.1.trans hend2, fun i => (hend.2 i).trans hend2⟩
  · have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
    exact ((h1 hd0.le hd hδ.le hδ1.le _ _ hc.2.1 t.val θ0 hta hκ hT hTK hnorm (fun p hp => hval p (by linarith))
      (fun x _ => (holeSourceJet_own_strip hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hM.le hq hcase _ _).trans hTM)
      k hk x (hx1 ▸ hx) φ).trans c2).trans hb1


end Steklov.Realization.Analytic
