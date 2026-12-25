module

public import SteklovLean.Realization.Analytic.NeckTransition

@[expose] public section

/-! **prop:operator, the rectification of the neck ends.** The horizontal part of the forced bridge at `(σ, φ)` is `ϱ(σ, φ) e^{iφ}` with an explicit radius `ϱ`. The change from the
bridge parametrization to the one of the matching ring therefore moves only `σ`, by the explicit function `± arcosh (ϱ / a) - σ` of size `C 𝔯`. Cut off in a unit collar, it
rectifies the end of the neck, leaves the core fixed, and preserves the edges `φ = ±π/2` and their normal lines. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false

/-- The horizontal radius of the forced bridge. -/
def neckRadius (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (v : ℝ × ℝ) : ℝ := rawRadius half a k v.1 v.2 - forceHeight χ a b c v.1 v.2 / Real.cosh v.1

/-- The displacement of `σ` between the bridge and the ring. -/
def neckTurn (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (v : ℝ × ℝ) : ℝ := SignType.sign v.1 * Real.arcosh (neckRadius half χ a k b c v / a) - v.1

theorem horizontal_bridge (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    horizontal (preBridge half χ a k b c B v) = ⟨neckRadius half χ a k b c v * Real.cos v.2, neckRadius half χ a k b c v * Real.sin v.2⟩ := by
  obtain ⟨h0, h1⟩ := forced_horizontal half χ a k b c (fun u v => B (u, v)) v.1 v.2
  rw [horizontal_apply]
  exact Complex.ext h0 h1

/-- A small displacement that carries `(σ, φ)` to a point on the same ray is a displacement of `σ` alone. -/
theorem turn_unique {a ρ : ℝ} (ha : 0 < a) {v η : ℝ × ℝ} (hv : 1 ≤ |v.1|) (hη : ‖η‖ ≤ 1 / 2) (h : ringC a (v + η) = ⟨ρ * Real.cos v.2, ρ * Real.sin v.2⟩) :
    η = (SignType.sign v.1 * Real.arcosh (ρ / a) - v.1, 0) ∧ ρ = a * Real.cosh (v.1 + η.1) := by
  have e1 : |η.1| ≤ 1 / 2 := (norm_fst_le η).trans hη
  have e2 : |η.2| ≤ 1 / 2 := (norm_snd_le η).trans hη
  have h0 : a * (Real.cosh (v.1 + η.1) * Real.cos (v.2 + η.2)) = ρ * Real.cos v.2 := congrArg Complex.re h
  have h1 : a * (Real.cosh (v.1 + η.1) * Real.sin (v.2 + η.2)) = ρ * Real.sin v.2 := congrArg Complex.im h
  have hc := Real.cosh_pos (v.1 + η.1)
  have s0 : Real.sin η.2 = 0 := by
    have e : Real.sin η.2 = Real.sin (v.2 + η.2) * Real.cos v.2 - Real.cos (v.2 + η.2) * Real.sin v.2 := by
      rw [← Real.sin_sub]; congr 1; ring
    have : a * Real.cosh (v.1 + η.1) * Real.sin η.2 = 0 := by rw [e]; linear_combination Real.cos v.2 * h1 - Real.sin v.2 * h0
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have z : η.2 = 0 := by
    have p := Real.pi_gt_three
    obtain ⟨p1, p2⟩ := abs_le.mp e2
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp s0
  rw [z, add_zero] at h0 h1
  have r : ρ = a * Real.cosh (v.1 + η.1) := by linear_combination -Real.cos v.2 * h0 - Real.sin v.2 * h1 + (a * Real.cosh (v.1 + η.1) - ρ) * Real.sin_sq_add_cos_sq v.2
  refine ⟨Prod.ext ?_ z, r⟩
  change η.1 = SignType.sign v.1 * Real.arcosh (ρ / a) - v.1
  rw [r, mul_div_cancel_left₀ _ ha.ne']
  obtain ⟨p1, p2⟩ := abs_le.mp e1
  rcases le_abs.mp hv with q | q
  · rw [Real.arcosh_cosh (by linarith), sign_pos (by linarith)]; simp
  · rw [← Real.cosh_neg, Real.arcosh_cosh (by linarith), sign_neg (by linarith)]; simp

/-- The radius of a half bridge without force in the direction of the axis has zero normal derivative at the edges. -/
theorem neckRadius_edge (χ : ℝ → ℝ) (a k c σ : ℝ) {φ : ℝ} (hφ : Real.cos φ = 0) (hs : φ ^ 2 = Real.pi ^ 2 / 4) :
    HasDerivAt (fun t => neckRadius true χ a k 0 c (σ, t)) 0 φ := by
  have c1 := Real.hasDerivAt_cos φ
  have s1 := Real.hasDerivAt_sin φ
  have i1 := hasDerivAt_id φ
  have dA : HasDerivAt articleBridgeHalfA 0 φ := by
    have h := c1.neg.sub (i1.mul s1)
    refine h.congr_deriv ?_
    simp [hφ]
  have dE : HasDerivAt articleBridgeHalfE 0 φ := by
    have h := (((i1.pow 2).div_const 2).const_sub (3 / 2 + Real.pi ^ 2 / 8)).mul c1 |>.add ((i1.const_mul (3 / 2)).mul s1)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, id, hφ, hs]; ring
  have dC : HasDerivAt (fun t => Real.cos (2 * t)) 0 φ := by
    have h := (Real.hasDerivAt_cos (2 * φ)).comp φ (i1.const_mul 2)
    refine h.congr_deriv ?_
    rw [Real.sin_two_mul, hφ]; ring
  have dF : HasDerivAt (fun t => forceHeight χ a 0 c σ t) 0 φ := by
    have h := ((c1.const_mul 0).add (s1.const_mul c)).const_mul (4 * Real.pi * a) |>.const_mul (SteklovLean.Realization.Finite.BridgeScale.forceW χ σ)
    refine h.congr_deriv ?_
    rw [hφ]; ring
  have h := ((((dA.mul_const (Real.cosh σ)).add (dE.div_const (Real.cosh σ))).add (dC.const_mul (1 / 4 * k * Real.tanh σ))).const_mul (a ^ 2 * (Real.cosh σ)⁻¹)).const_sub
    (a * Real.cosh σ) |>.sub (dF.div_const (Real.cosh σ))
  refine h.congr_deriv ?_
  ring

/-- **The transition moves only `σ`.** `bridge_transition` with the explicit displacement `neckTurn`. -/
theorem bridge_turn {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ)
    (half : Bool) {α K r₀ U : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η a b c : ℝ), MiddleGraph half α K r₀ k t η B → 0 < a → |b| + |c| ≤ U * a →
      ∀ x₀ : ℝ × ℝ, 2 ≤ |x₀.1| → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
        C3Bound (ball x₀ 1) (C * (a * Real.cosh x₀.1)) (fun v => ((neckTurn half χ a k b c v, 0) : ℝ × ℝ)) ∧
        ∀ v ∈ ball x₀ 1, 1 ≤ |v.1| ∧ |neckTurn half χ a k b c v| ≤ 1 / 2 ∧ neckRadius half χ a k b c v = a * Real.cosh (v.1 + neckTurn half χ a k b c v) ∧
          ∀ X : ℂ → ℝ, preBridge half χ a k b c B v 2 = X (horizontal (preBridge half χ a k b c B v)) →
            forcedBridge half χ a k b c B v = ringSurface half a X (v + (neckTurn half χ a k b c v, 0)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := bridge_transition hc he hs hm half (α := α) hK hr₀ hU
  refine ⟨min ε (1 / (2 * (C + 1))), C, by positivity, hC, fun B k t η a b c hB apos hbc x₀ hσ hφ small => ?_⟩
  obtain ⟨s1, s2⟩ := le_min_iff.mp small
  obtain ⟨θ, bθ, eθ, gθ⟩ := h B k t η a b c hB apos hbc x₀ hσ hφ s1
  have hr : 0 < a * Real.cosh x₀.1 := mul_pos apos (Real.cosh_pos _)
  have half1 : C * (a * Real.cosh x₀.1) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at s2
    nlinarith
  have far (v) (hv : v ∈ ball x₀ 1) : 1 ≤ |v.1| := by
    have h3 : |v.1 - x₀.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt hv)
    have := abs_sub_abs_le_abs_sub x₀.1 v.1
    rw [abs_sub_comm] at this
    linarith
  have sz (v) (hv : v ∈ ball x₀ 1) : ‖θ v‖ ≤ 1 / 2 := by
    have := bθ.bound 0 (by norm_num) v hv
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans half1
  have key (v) (hv : v ∈ ball x₀ 1) := turn_unique apos (far v hv) (sz v hv) ((eθ v hv).symm.trans (horizontal_bridge half χ a k b c B v))
  have eq (v) (hv : v ∈ ball x₀ 1) : ((neckTurn half χ a k b c v, 0) : ℝ × ℝ) = θ v := (key v hv).1.symm
  have eq1 (v) (hv : v ∈ ball x₀ 1) : neckTurn half χ a k b c v = (θ v).1 := congrArg Prod.fst (eq v hv)
  refine ⟨bθ.congr isOpen_ball eq, fun v hv => ⟨far v hv, ?_, ?_, fun X hX => ?_⟩⟩
  · rw [eq1 v hv]; exact (norm_fst_le _).trans (sz v hv)
  · rw [eq1 v hv]; exact (key v hv).2
  · rw [eq v hv]; exact gθ X v hv hX

/-- The displacement has zero normal derivative at the edges of a half neck. -/
theorem neckTurn_edge {χ : ℝ → ℝ} {a k c σ φ : ℝ} (ha : 0 < a) (hφ : Real.cos φ = 0) (hs : φ ^ 2 = Real.pi ^ 2 / 4) (h1 : 1 < neckRadius true χ a k 0 c (σ, φ) / a) :
    HasDerivAt (fun t => neckTurn true χ a k 0 c (σ, t)) 0 φ := by
  have h := (((Real.hasDerivAt_arcosh h1).comp φ ((neckRadius_edge χ a k c σ hφ hs).div_const a)).const_mul (SignType.sign σ : ℝ)).sub_const σ
  refine h.congr_deriv ?_
  simp

/-- The cutoff in the collar of the neck end, read on both sides. -/
theorem cut_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (S : ℝ) (D : Set (ℝ × ℝ)) :
    C3Bound D M fun v => ψ (L v - S) := by
  have sm : ContDiff ℝ ∞ fun x => ψ (x - S) := hψ.comp (contDiff_id.sub contDiff_const)
  refine ⟨((sm.comp L.contDiff).of_le (by simp)).contDiffOn, fun j hj v _ => ?_⟩
  have h := L.iteratedFDeriv_comp_right (f := fun x => ψ (x - S)) sm v (i := j) (by exact_mod_cast le_top)
  change iteratedFDeriv ℝ j (fun v => ψ (L v - S)) v = _ at h
  rw [h, iteratedFDeriv_comp_sub]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hM j hj _)
  rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL

theorem C3Bound.mul_smul {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ × ℝ} {M N : ℝ} (hf : C3Bound D M f) (hg : C3Bound D N g) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    C3Bound D (8 * M * N) fun v => f v • g v := by
  refine ⟨hf.smooth.smul hg.smooth, fun j hj v hv => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hD hv]
  refine (norm_iteratedFDerivWithin_smul_le (N := 3) hf.smooth hg.smooth hD.uniqueDiffOn hv (by exact_mod_cast hj)).trans ?_
  have t : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f D v‖ * ‖iteratedFDerivWithin ℝ (j - i) g D v‖ ≤ j.choose i * (M * N) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [iteratedFDerivWithin_of_isOpen i hD hv, iteratedFDerivWithin_of_isOpen (j - i) hD hv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.bound i (by omega) v hv) (hg.bound (j - i) (by omega) v hv) (norm_nonneg _) hM) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM hN)
  have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hj
  exact_mod_cast this

/-- The displacement of the rectified neck: that of the bridge in the core, zero at the end `|σ| = S`. -/
def endShift (half : Bool) (χ ψ : ℝ → ℝ) (S a k b c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := ((1 - ψ (|v.1| - S)) * neckTurn half χ a k b c v, 0)

/-- **The rectification of the neck ends.** `ψ` is a cutoff that is `0` on `(-∞, -1]` and `1` on `[-1/2, ∞)`. On a unit patch away from the waist, with the end at `|σ| = S`, the
parametrization `Y(v) = ringSurface (v + endShift v)` of the bridge, where the bridge is the graph of `X`, has the following properties. The displacement has size `C 𝔯` with three
derivatives and does not move `φ`, so the edges `φ = ±π/2` of a half neck are preserved, and there its normal derivative vanishes, so the normal lines are preserved. For
`|σ| ≤ S - 1` it is the parametrization of the bridge; for `|σ| ≥ S - 1/2` it is that of the ring, so the circle `|σ| = S` lies over the cut `|x| = a cosh S`. -/
theorem neck_end {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    (half : Bool) {α K r₀ U : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η a b c S : ℝ), MiddleGraph half α K r₀ k t η B → 0 < a → |b| + |c| ≤ U * a →
      ∀ x₀ : ℝ × ℝ, 2 ≤ |x₀.1| → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
        C3Bound (ball x₀ 1) (C * (a * Real.cosh x₀.1)) (endShift half χ ψ S a k b c) ∧
        ∀ v ∈ ball x₀ 1,
          (half = true → b = 0 → (v.2 = Real.pi / 2 ∨ v.2 = -(Real.pi / 2)) → HasDerivAt (fun s => (endShift half χ ψ S a k b c (v.1, s)).1) 0 v.2) ∧
          (∀ X : ℂ → ℝ, preBridge half χ a k b c B v 2 = X (horizontal (preBridge half χ a k b c B v)) → |v.1| ≤ S - 1 →
            ringSurface half a X (v + endShift half χ ψ S a k b c v) = forcedBridge half χ a k b c B v) ∧
          (S - 1 / 2 ≤ |v.1| → endShift half χ ψ S a k b c v = 0) ∧ (|v.1| = S → ‖ringC a (v + endShift half χ ψ S a k b c v)‖ = a * Real.cosh S) := by
  obtain ⟨ε, C, hε, hC, h⟩ := bridge_turn hc he hs hm half (α := α) hK hr₀ hU
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num) 0)
  refine ⟨ε, 8 * (1 + M) * C, hε, by positivity, fun B k t η a b c S hB apos hbc x₀ hσ hφ small => ?_⟩
  obtain ⟨bT, pT⟩ := h B k t η a b c hB apos hbc x₀ hσ hφ small
  have hr : 0 < a * Real.cosh x₀.1 := mul_pos apos (Real.cosh_pos _)
  -- the modulus is linear on the patch
  obtain ⟨L, hL, eL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ ∀ v ∈ ball x₀ 1, L v = |v.1| := by
    have near (v) (hv : v ∈ ball x₀ 1) : |v.1 - x₀.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt hv)
    rcases le_abs.mp hσ with q | q
    · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, fun v hv => ?_⟩
      have := (abs_le.mp (near v hv)).1
      change v.1 = |v.1|
      exact (abs_of_nonneg (by linarith)).symm
    · refine ⟨-ContinuousLinearMap.fst ℝ ℝ ℝ, by rw [norm_neg]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, fun v hv => ?_⟩
      have := (abs_le.mp (near v hv)).2
      change -v.1 = |v.1|
      exact (abs_of_nonpos (by linarith)).symm
  have b1 : C3Bound (ball x₀ 1) (1 + M) fun v => 1 - ψ (L v - S) := by
    have hψ' : ContDiff ℝ ∞ fun x => 1 - ψ x := contDiff_const.sub hψ
    refine cut_bound hψ' (fun j hj x => ?_) L hL S _
    have e : iteratedFDeriv ℝ j (fun x => 1 - ψ x) x = iteratedFDeriv ℝ j (fun _ : ℝ => (1 : ℝ)) x - iteratedFDeriv ℝ j ψ x :=
      iteratedFDeriv_sub_apply contDiff_const.contDiffAt (hψ.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hM j hj x))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [iteratedFDeriv_const_of_ne hj0.ne']; simp
  have zero (v : ℝ × ℝ) (h : S - 1 / 2 ≤ |v.1|) : endShift half χ ψ S a k b c v = 0 := by
    simp only [endShift, h1 _ (by linarith : -(1 / 2) ≤ |v.1| - S), sub_self, zero_mul]; rfl
  refine ⟨((b1.mul_smul isOpen_ball bT (by linarith) (by positivity)).mono (le_of_eq (by ring))).congr isOpen_ball fun v hv => ?_, fun v hv => ⟨?_, fun X hX hv1 => ?_, zero v, fun e => ?_⟩⟩
  · simp only [endShift, eL v hv, Prod.smul_mk, smul_eq_mul, mul_zero]
  · rintro rfl rfl hv2
    obtain ⟨f1, f2, f3, -⟩ := pT v hv
    have q1 : Real.cos v.2 = 0 := by rcases hv2 with e | e <;> rw [e] <;> simp
    have q2 : v.2 ^ 2 = Real.pi ^ 2 / 4 := by rcases hv2 with e | e <;> rw [e] <;> ring
    have q3 : 1 < neckRadius true χ a k 0 c (v.1, v.2) / a := by
      change 1 < neckRadius true χ a k 0 c v / a
      rw [f3, mul_div_cancel_left₀ _ apos.ne', Real.one_lt_cosh]
      intro z
      have := abs_neg v.1
      rw [show -v.1 = neckTurn true χ a k 0 c v by linarith] at this
      linarith
    exact ((neckTurn_edge apos q1 q2 q3).const_mul (1 - ψ (|v.1| - S))).congr_deriv (mul_zero _)
  · rw [(pT v hv).2.2.2 X hX]
    simp only [endShift, h0 _ (by linarith : |v.1| - S ≤ -1), sub_zero, one_mul]
  · rw [zero v (by linarith), add_zero, ringC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg apos.le (Real.cosh_pos _).le), ← Real.cosh_abs v.1, e,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I, mul_one]


end Steklov.Realization.Analytic.Jets
