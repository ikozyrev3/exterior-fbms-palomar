module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Analytic.CollarMap
public import SteklovLean.Realization.Analytic.GraphNeck
public import SteklovLean.Realization.Analytic.SheetDisplacement

@[expose] public section

/-! **prop:operator, coordinate changes near the cuts.** `near_inverse`: the inverse of a map `id + ψ` with `ψ` of size `ε` in `C³` is `id + ξ` with `ξ` of size `C ε` in `C³`.
`collar_shift`: on a patch of the sheet the collar map of a cut is a change of coordinates `v + η v` with `η` bounded in `C³` by the size of the collar displacement. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem near_equiv {T : E →L[ℝ] E} (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 3 / 4) : ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let t : E →L[ℝ] E := 1 - T
  have ht : ‖t‖ < 1 := by
    have e : t = -(T - ContinuousLinearMap.id ℝ E) := (neg_sub _ _).symm
    rw [e, norm_neg]; linarith
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub t ht), ContinuousLinearMap.ext fun z => ?_⟩
  change (1 - t) z = _
  simp only [t, sub_sub_cancel]

theorem near_inverse_jets (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : E →L[ℝ] E, ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 3 / 4 →
    ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) T ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) T‖ ≤ K := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have inv (T : E →L[ℝ] E) (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 3 / 4) : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) T := by
    obtain ⟨L, rfl⟩ := near_equiv hT
    exact contDiffAt_map_inverse L
  have (j : ℕ) : ∃ D : ℝ, ∀ T ∈ closedBall (ContinuousLinearMap.id ℝ E) (3 / 4), ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) T‖ ≤ D :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun T hT => ((inv T (mem_closedBall_iff_norm.mp hT)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose D hD using this
  refine ⟨∑ j ∈ Finset.range (n + 1), |D j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun T hT => ⟨inv T hT, fun j hj => ?_⟩⟩
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
  linarith [hD j T (mem_closedBall_iff_norm.mpr hT), le_abs_self (D j)]

/-- The derivatives of a local inverse `f` of `Q`, where `DQ` is close to the identity. -/
theorem local_inverse_jets (n : ℕ) (hn : n ≤ 3) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (U W : Set E) (Q f : E → E), IsOpen U → IsOpen W → ContDiffOn ℝ 3 Q U → (∀ x ∈ U, ‖fderiv ℝ Q x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) →
    (∀ j, 1 ≤ j → j ≤ 3 → ∀ x ∈ U, ‖iteratedFDeriv ℝ j Q x‖ ≤ 2) → ContDiffOn ℝ 3 f W → MapsTo f W U → (∀ p ∈ W, Q (f p) = p) →
    ∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ W, ‖iteratedFDeriv ℝ j f p‖ ≤ K := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ j h1 hj => by omega⟩
  | succ n ih =>
    obtain ⟨K, hK, main⟩ := ih (by omega)
    obtain ⟨I, hI, inv⟩ := near_inverse_jets (E := E) n
    let K₁ := 1 + (n.factorial : ℝ) * 2 * K ^ n
    have k0 : 0 ≤ (n.factorial : ℝ) * 2 * K ^ n := by positivity
    have hK₁ : 1 ≤ K₁ := by simp only [K₁]; linarith
    have p0 : 0 ≤ (n.factorial : ℝ) * I * K₁ ^ n := by positivity
    refine ⟨K + (n.factorial : ℝ) * I * K₁ ^ n, by linarith, ?_⟩
    intro U W Q f hU hW sQ dQ bQ sf mf hf j h1 hj p hp
    have low := main U W Q f hU hW sQ dQ bQ sf mf hf
    rcases Nat.lt_or_ge n j with h | h
    swap
    · exact (low j h1 h p hp).trans (by linarith)
    obtain rfl : j = n + 1 := by omega
    have cn : (n : WithTop ℕ∞) + 1 ≤ 3 := by
      have : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hn
      simpa using this
    have s1 : ContDiffOn ℝ n (fderiv ℝ Q) U := sQ.fderiv_of_isOpen hU cn
    have s2 : ContDiffOn ℝ n (fun y => fderiv ℝ Q (f y)) W := s1.comp (sf.of_le ((self_le_add_right _ _).trans cn)) mf
    let B : Set (E →L[ℝ] E) := ball (ContinuousLinearMap.id ℝ E) (3 / 4)
    have b2 (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (fun y => fderiv ℝ Q (f y)) W p‖ ≤ (n.factorial : ℝ) * 2 * K ^ n := by
      have h := norm_iteratedFDerivWithin_comp_le (n := i) (N := n) s1 (sf.of_le ((self_le_add_right _ _).trans cn)) (by exact_mod_cast hi) hU.uniqueDiffOn hW.uniqueDiffOn mf hp (C := 2) (D := K)
        (fun a ha => by
          rw [iteratedFDerivWithin_of_isOpen a hU (mf hp), norm_iteratedFDeriv_fderiv]
          exact bQ (a + 1) (by omega) (by omega) _ (mf hp))
        (fun a h1 ha => by
          rw [iteratedFDerivWithin_of_isOpen a hW hp]
          exact (low a h1 (ha.trans hi) p hp).trans (le_self_pow₀ hK (by omega)))
      refine h.trans ?_
      have f : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
      exact mul_le_mul (mul_le_mul_of_nonneg_right f (by norm_num)) (pow_le_pow_right₀ hK hi) (by positivity) (by positivity)
    have e : EqOn (fderiv ℝ f) ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) ∘ fun y => fderiv ℝ Q (f y)) W := by
      intro y hy
      obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hy)).trans (by norm_num))
      have d1 : HasFDerivAt Q (L : E →L[ℝ] E) (f y) := by
        rw [hL]; exact ((sQ.contDiffAt (hU.mem_nhds (mf hy))).differentiableAt (by norm_num)).hasFDerivAt
      have d2 : HasFDerivAt f (fderiv ℝ f y) y := ((sf.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have d3 : HasFDerivAt (Q ∘ f) (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy) hf)
      have d4 := (d1.comp y d2).unique d3
      rw [Function.comp_apply, ← hL, ContinuousLinearMap.inverse_equiv]
      refine ContinuousLinearMap.ext fun z => ?_
      have := congrArg (fun T : E →L[ℝ] E => T z) d4
      exact (L.symm_apply_eq.mpr this.symm).symm
    have mO : MapsTo (fun y => fderiv ℝ Q (f y)) W B := fun y hy => by
      rw [mem_ball, dist_eq_norm]; exact (dQ _ (mf hy)).trans_lt (by norm_num)
    have sm (T : E →L[ℝ] E) (hT : T ∈ B) := inv T (mem_ball_iff_norm.mp hT).le
    rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen n hW hp, iteratedFDerivWithin_congr e hp]
    have h := norm_iteratedFDerivWithin_comp_le (n := n) (N := n) (g := (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E))
      (fun T hT => ((sm T hT).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt) s2 le_rfl isOpen_ball.uniqueDiffOn hW.uniqueDiffOn mO hp (C := I) (D := K₁)
      (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a isOpen_ball (mO hp)]; exact (sm _ (mO hp)).2 a ha)
      (fun a h1 ha => (b2 a ha).trans ((by simp only [K₁]; linarith : (n.factorial : ℝ) * 2 * K ^ n ≤ K₁).trans (le_self_pow₀ hK₁ (by omega))))
    exact h.trans (by linarith)

/-- **The inverse of a map near the identity.** A continuous inverse `p + ξ p` of `x + ψ x`, with `ψ` of size `ε ≤ 1/2` with three derivatives, has `ξ` of size `C ε` with three
derivatives. -/
theorem near_inverse : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U W : Set E) (ψ ξ : E → E) (ε : ℝ), IsOpen U → IsOpen W → 0 ≤ ε → ε ≤ 1 / 2 → ContDiffOn ℝ 3 ψ U → (∀ j ≤ 3, ∀ x ∈ U, ‖iteratedFDeriv ℝ j ψ x‖ ≤ ε) →
    ContinuousOn ξ W → (∀ p ∈ W, p + ξ p ∈ U ∧ (p + ξ p) + ψ (p + ξ p) = p) → ContDiffOn ℝ 3 ξ W ∧ ∀ j ≤ 3, ∀ p ∈ W, ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, main⟩ := local_inverse_jets (E := E) 3 le_rfl
  refine ⟨6 * K ^ 3, by positivity, fun U W ψ ξ ε hU hW hε hε1 sψ bψ cξ hξ => ?_⟩
  let Q : E → E := fun x => x + ψ x
  let f : E → E := fun p => p + ξ p
  have sQ : ContDiffOn ℝ 3 Q U := contDiffOn_id.add sψ
  have cψ (x) (hx : x ∈ U) : ContDiffAt ℝ 3 ψ x := sψ.contDiffAt (hU.mem_nhds hx)
  have dψ (x) (hx : x ∈ U) : HasFDerivAt Q (ContinuousLinearMap.id ℝ E + fderiv ℝ ψ x) x := (hasFDerivAt_id x).add ((cψ x hx).differentiableAt (by norm_num)).hasFDerivAt
  have dQ (x) (hx : x ∈ U) : ‖fderiv ℝ Q x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    rw [(dψ x hx).fderiv, add_sub_cancel_left, ← norm_iteratedFDeriv_one]
    exact (bψ 1 (by norm_num) x hx).trans hε1
  have bQ (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ 3) (x) (hx : x ∈ U) : ‖iteratedFDeriv ℝ j Q x‖ ≤ 2 := by
    have e : iteratedFDeriv ℝ j Q x = _ := iteratedFDeriv_add_apply (f := fun x : E => x) (g := ψ) contDiffAt_id ((cψ x hx).of_le (by exact_mod_cast hj))
    have b1 : ‖iteratedFDeriv ℝ j (fun x : E => x) x‖ ≤ 1 := by
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · obtain rfl : j = 1 := by omega
        rw [norm_iteratedFDeriv_one, fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have e : fderiv ℝ (fun x : E => x) = fun _ => ContinuousLinearMap.id ℝ E := funext fun _ => fderiv_fun_id
        rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [bψ j hj x hx])
  have cf : ContinuousOn f W := continuousOn_id.add cξ
  have mf : MapsTo f W U := fun p hp => (hξ p hp).1
  have Qf (p) (hp : p ∈ W) : Q (f p) = p := (hξ p hp).2
  have sf : ContDiffOn ℝ 3 f W := fun p hp => by
    obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hp)).trans (by norm_num))
    have cQ : ContDiffAt ℝ 3 Q (f p) := sQ.contDiffAt (hU.mem_nhds (mf hp))
    have dL : HasFDerivAt Q (L : E →L[ℝ] E) (f p) := by rw [hL]; exact (cQ.differentiableAt (by norm_num)).hasFDerivAt
    have cl := cQ.to_localInverse dL (by norm_num)
    rw [Qf p hp] at cl
    have hs := cQ.hasStrictFDerivAt' dL (by norm_num)
    have ev := (cf.continuousAt (hW.mem_nhds hp)).eventually hs.eventually_left_inverse
    refine (cl.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ev, hW.mem_nhds hp] with q h1 h2
    rw [Qf q h2] at h1
    exact h1.symm
  have bf := main U W Q f hU hW sQ dQ bQ sf mf Qf
  have eξ (p) (hp : p ∈ W) : ξ p = -ψ (f p) := by
    have := (hξ p hp).2
    have h2 : p + ξ p + ψ (p + ξ p) - p = 0 := sub_eq_zero.mpr this
    have h3 : ξ p + ψ (p + ξ p) = 0 := by rw [← h2]; abel
    exact eq_neg_of_add_eq_zero_left h3
  have pt (p) (hp : p ∈ W) : ContDiffAt ℝ 3 ξ p ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j ξ p‖ ≤ 6 * K ^ 3 * ε := by
    have ev : ξ =ᶠ[𝓝 p] -(ψ ∘ f) := Filter.eventuallyEq_of_mem (hW.mem_nhds hp) eξ
    obtain ⟨c1, c2⟩ := comp_jet (g := ψ) (f := f) (x := p) (cψ _ (mf hp)) (sf.contDiffAt (hW.mem_nhds hp)) hK (fun j hj => bψ j hj _ (mf hp)) fun j h1 hj => bf j h1 hj p hp
    refine ⟨c1.neg.congr_of_eventuallyEq ev, fun j hj => ?_⟩
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
    exact (c2 j hj).trans (le_of_eq (by ring))
  exact ⟨fun p hp => (pt p hp).1.contDiffWithinAt, fun j hj p hp => (pt p hp).2 j hj⟩
end

/-- The derivatives of an affine map with linear part of norm at most one. -/
theorem affine_jets_one {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] (L : X →L[ℝ] H) (hL : ‖L‖ ≤ 1) (z : H) (x : X) :
    ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun y => z + L y) x‖ ≤ 1 := fun j h1 => by
  have d : fderiv ℝ (fun y => z + L y) = fun _ => L := funext fun y => (L.hasFDerivAt.const_add z).fderiv
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, d]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDeriv_zero]; exact hL
  · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one

/-- The complex coordinate of a patch. -/
def planeC : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

theorem planeC_apply (v : ℝ × ℝ) : planeC v = ⟨v.1, v.2⟩ := rfl

theorem planeC_norm : ‖planeC‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := norm_fst_le v
  have h2 := norm_snd_le v
  rw [Real.norm_eq_abs] at h1 h2
  change |v.1| + |v.2| ≤ 2 * ‖v‖
  linarith

/-- **The collar map on a patch of the sheet.** Let `Φ` be a map of the plane or half plane with `Φ (R w) = R (w + ψ w)`, where `ψ` is bounded by `ε` with its derivatives. In the
coordinate `z = z₀ + s v` with `s ≤ R/2`, the map is `v + η v` with `η` bounded by `6 ε R / s` with three derivatives. -/
theorem collar_shift {half : Bool} {Φ : ℂ → ℂ} {R s ε : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R / 2)
    (cΦ : ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side half)) (bΦ : ∀ j ≤ 4, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ ε)
    (z₀ : ℂ) {D : Set (ℝ × ℝ)} (hD : IsOpen D) (mD : ∀ v ∈ D, z₀ + s • planeC v ∈ side half) :
    let η := fun v => Complex.equivRealProdCLM (s⁻¹ • (Φ (z₀ + s • planeC v) - (z₀ + s • planeC v)))
    C3Bound D (6 * ε * (R / s)) η ∧ ∀ v, z₀ + s • planeC (v + η v) = Φ (z₀ + s • planeC v) := by
  intro η
  let ψ : ℂ → ℂ := fun w => R⁻¹ • Φ (R • w) - w
  let L : ℝ × ℝ →L[ℝ] ℂ := (s / R) • planeC
  let A : ℝ × ℝ → ℂ := fun v => R⁻¹ • z₀ + L v
  have hL : ‖L‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : s / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
    calc s / R * ‖planeC‖ ≤ 1 / 2 * 2 := mul_le_mul this planeC_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have RA (v) : R • A v = z₀ + s • planeC v := by
    change R • (R⁻¹ • z₀ + (s / R) • planeC v) = _
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, mul_div_cancel₀ _ hR.ne']
  have mA (v) (hv : v ∈ D) : A v ∈ side half := by
    have e : A v = ((R⁻¹ : ℝ) : ℂ) * (z₀ + s • planeC v) := by rw [← RA, ← Complex.real_smul, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [e]; exact side_smul (inv_nonneg.mpr hR.le) (mD v hv)
  have oA : IsOpen (A '' D) := by
    have sL : Function.Surjective L := fun w => ⟨(R / s) • Complex.equivRealProdCLM w, by
      change (s / R) • planeC ((R / s) • Complex.equivRealProdCLM w) = w
      rw [map_smul, smul_smul, div_mul_div_cancel₀ hR.ne', div_self hs.ne', one_smul]
      exact Complex.equivRealProdCLM.symm_apply_apply w⟩
    have o1 : IsOpenMap A := (Homeomorph.addLeft (R⁻¹ • z₀)).isOpenMap.comp (L.isOpenMap sL)
    exact o1 _ hD
  have nA (v) (hv : v ∈ D) : side half ∈ 𝓝 (A v) := mem_of_superset (oA.mem_nhds ⟨v, hv, rfl⟩) (by rintro _ ⟨v, hv, rfl⟩; exact mA v hv)
  have pt (v) (hv : v ∈ D) : ContDiffAt ℝ 3 (ψ ∘ A) v ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (ψ ∘ A) v‖ ≤ 6 * ε * 1 ^ 3 := by
    have c1 : ContDiffAt ℝ 4 ψ (A v) := cΦ.contDiffAt (nA v hv)
    refine comp_jet (c1.of_le (by norm_num)) (contDiff_const.add L.contDiff).contDiffAt le_rfl (fun j hj => ?_) fun j h1 _ => affine_jets_one L hL _ v j h1
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (side_unique half) (c1.of_le (by exact_mod_cast (by omega : j ≤ 4))) (mA v hv)]
    exact bΦ j (by omega) _ (mA v hv)
  have b1 : C3Bound D (6 * ε) (ψ ∘ A) := ⟨fun v hv => (pt v hv).1.contDiffWithinAt, fun j hj v hv => ((pt v hv).2 j hj).trans_eq (by ring)⟩
  have eη (v) : η v = (R / s) • Complex.equivRealProdCLM ((ψ ∘ A) v) := by
    change Complex.equivRealProdCLM (s⁻¹ • (Φ (z₀ + s • planeC v) - (z₀ + s • planeC v))) = _
    refine Eq.trans (congrArg Complex.equivRealProdCLM ?_) (map_smul Complex.equivRealProdCLM (R / s) ((ψ ∘ A) v))
    change _ = (R / s) • (R⁻¹ • Φ (R • A v) - A v)
    have e : A v = R⁻¹ • (z₀ + s • planeC v) := by rw [← RA, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have k : R / s * R⁻¹ = s⁻¹ := by field_simp
    rw [RA, e, ← smul_sub, smul_smul, k]
  have nE : ‖((Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ) : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  refine ⟨(((b1.clm hD _ nE).smul hD (by positivity : 0 ≤ R / s)).congr hD fun v _ => eη v).mono (le_of_eq (by ring)), fun v => ?_⟩
  have e : planeC (η v) = s⁻¹ • (Φ (z₀ + s • planeC v) - (z₀ + s • planeC v)) := Complex.equivRealProdCLM.symm_apply_apply _
  rw [map_add, e, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  abel


end Steklov.Realization.Analytic.Jets
