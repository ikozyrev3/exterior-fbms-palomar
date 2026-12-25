module

public import SteklovLean.Realization.Analytic.FullCutJetTraces
public import SteklovLean.Realization.Analytic.FullPoleField

@[expose] public section

/-! **(eq:monopole) at the full cuts.** At its own cut the monopole of a full centre is `log R - log λ(t₀) + K`, and its scaled
conormal derivative is `-1`; at another full cut it is its value at that centre, and the derivative is zero; the errors are
`O(R (1 + |log R|))` in the trace norms, with explicit dependence on the size of the source. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_cbec59f5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem FullCutTraces.smul_congr {α : ℝ≥0} {d t1 θ1 S M b : ℝ} {u p : ℝ × ℝ → ℝ} {v w : AddCircle (2 * Real.pi) → ℝ}
    (h : FullCutTraces α d t1 θ1 S u v w M) (he : ∀ θ, ∀ᶠ q in 𝓝 (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ S),
      p q = b * u q) :
    FullCutTraces α d t1 θ1 S p (fun θ => b * v θ) (fun θ => b * w θ) (|b| * M) := by
  obtain ⟨V, W, h1, h2⟩ := h
  refine ⟨b • V, b • W, ?_, fun θ => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  · refine (he θ).self_of_nhds.trans ?_
    rw [(h2 θ).1]
    change _ = b * v θ + b * V.val.1 θ
    ring
  · have hc : Continuous (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ) :=
      (contDiff_filledPhysicalRadialCurve _ _ θ).continuous
    have h3 : (fun r => p (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ r)) =ᶠ[𝓝 S]
        fun r => b * u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) θ r) := hc.continuousAt.eventually (he θ)
    have h4 := (h2 θ).2
    unfold filledPhysicalCutScaledConormalTrace at h4 ⊢
    rw [(h3.filter_mono nhdsWithin_le_nhds).derivWithin_eq h3.self_of_nhds, derivWithin_const_mul_field]
    change _ = b * w θ + b * values W.val.1 θ
    rw [← mul_add, ← h4]
    ring

section
variable {t0 c k r : ℝ}

theorem holeDist_curve (hk : 0 < k) (hr : 0 ≤ r) (hrk : r / k < Real.pi) (θ : AddCircle (2 * Real.pi)) :
    holeDist t0 c (filledPhysicalRadialCurve k (t0, c) θ r) = r / k := by
  have hrk0 : 0 ≤ r / k := div_nonneg hr hk.le
  have hs := abs_circleSine_le_one (2 * Real.pi) 1 θ
  have e1 : (filledPhysicalRadialCurve k (t0, c) θ r).1 - t0 = r / k * circleCosine (2 * Real.pi) 1 θ := by
    change t0 + r * 1 * circleCosine (2 * Real.pi) 1 θ / k - t0 = _
    ring
  have e2 : (filledPhysicalRadialCurve k (t0, c) θ r).2 - c = r / k * circleSine (2 * Real.pi) 1 θ := by
    change c + r * 1 * circleSine (2 * Real.pi) 1 θ / k - c = _
    ring
  have h3 : |r / k * circleSine (2 * Real.pi) 1 θ| < Real.pi := by
    rw [abs_mul, abs_of_nonneg hrk0]
    exact (mul_le_of_le_one_right hrk0 hs).trans_lt hrk
  unfold holeDist
  rw [e1, e2, wrap_of_abs_lt h3]
  have h4 := circleCosine_sq_add_circleSine_sq θ
  rw [show (r / k * circleCosine (2 * Real.pi) 1 θ) ^ 2 + (r / k * circleSine (2 * Real.pi) 1 θ) ^ 2 =
    (r / k) ^ 2 * (circleCosine (2 * Real.pi) 1 θ ^ 2 + circleSine (2 * Real.pi) 1 θ ^ 2) by ring, h4, mul_one, Real.sqrt_sq hrk0]

/-- The seed near its centre. -/
theorem poleSeed_curve {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) (hk : 0 < k) (hr : 0 ≤ r) (hrk : r / k ≤ r0)
    (θ : AddCircle (2 * Real.pi)) :
    poleSeed r0 t0 c (filledPhysicalRadialCurve k (t0, c) θ r) =
      Real.log (r / k) * (1 - polePotential t0 / 4 * (r / k) ^ 2) := by
  have h0 : 0 ≤ r / k := div_nonneg hr hk.le
  unfold poleSeed poleProfile
  rw [holeDist_curve hk hr (by linarith [Real.pi_gt_three]) θ, poleCut_one hr0 (sq_nonneg _) (pow_le_pow_left₀ h0 hrk 2),
    Real.log_pow]
  push_cast
  ring

end

theorem filledNativeOmegaCorrection_one {d δ : ℝ} {α : ℝ≥0} (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : ℝ × ℝ) : filledNativeOmegaCorrection hd hα1 hδ hδ1 1 (0 : FilledC2HolderJet (filledDoublingA d) α) p =
      filledDoublingArticleOmega d p := by
  unfold filledNativeOmegaCorrection filledUnitCoordinateLift
  rw [filledCylinderEndC2Jet_value]
  change _ * (1 + _ * (0 : ℝ)) = _
  ring

/-- The scalar bounds at the own cut; `s = S/k` is the radius in the coordinates `(t, θ)`. -/
theorem fullPole_scalar_bounds {κ s : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hs : 0 < s) (hs1 : s ≤ 1) :
    |Real.log s * (1 - κ * s ^ 2) - Real.log s| ≤ s ∧ |Real.log s * (1 - κ * s ^ 2)| ≤ |Real.log s| ∧
      |1 - (1 - κ * s ^ 2 - 2 * κ * s ^ 2 * Real.log s)| ≤ 2 * s ∧ |1 - κ * s ^ 2 - 2 * κ * s ^ 2 * Real.log s| ≤ 3 := by
  have h1 := (Real.abs_log_mul_self_lt s hs hs1).le
  have hsq : s ^ 2 ≤ s := by nlinarith
  have h0 : 0 ≤ κ * s ^ 2 := by positivity
  have h2 : κ * s ^ 2 ≤ 1 / 2 * s := mul_le_mul hκ hsq (sq_nonneg s) (by norm_num)
  have h3 : |κ * s ^ 2 * Real.log s| ≤ 1 / 2 * s := by
    rw [show κ * s ^ 2 * Real.log s = κ * s * (Real.log s * s) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc κ * s * |Real.log s * s| ≤ κ * s * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hκ hs.le
  have h4 : |1 - (1 - κ * s ^ 2 - 2 * κ * s ^ 2 * Real.log s)| ≤ 2 * s := by
    rw [show 1 - (1 - κ * s ^ 2 - 2 * κ * s ^ 2 * Real.log s) = κ * s ^ 2 + 2 * (κ * s ^ 2 * Real.log s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h0, abs_mul, abs_two]
    linarith
  refine ⟨?_, ?_, h4, ?_⟩
  · rw [show Real.log s * (1 - κ * s ^ 2) - Real.log s = -(κ * s ^ 2 * Real.log s) by ring, abs_neg]
    linarith
  · rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h5 := abs_sub_abs_le_abs_sub (1 - κ * s ^ 2 - 2 * κ * s ^ 2 * Real.log s) 1
    rw [abs_sub_comm _ (1 : ℝ), abs_one] at h5
    linarith

/-- The sum of the errors at the own cut. -/
theorem fullPole_error_sum {v1 w1 v2 w2 Y S P A Q O N : ℝ} (a2 : 0 ≤ w1) (hY0 : 0 ≤ Y) (hS : 0 < S)
    (hP0 : 0 ≤ P) (hA0 : 0 ≤ A) (hQ0 : 0 < Q) (hQ1 : 1 ≤ Q) (hO0 : 0 ≤ O) (hN0 : 0 ≤ N) (hn1' : v1 + w1 ≤ Q * (S * O))
    (hn2' : v2 + w2 ≤ Q * (S * N)) :
    3 * Y * v1 + 3 * v2 + 2 * S + (3 * Y * w1 + 3 * w2 + P * (4 * S) + 3 * (A * S + 3 * (P * v1) + 3 * (4 * A * (P * v1)))) ≤
      S * ((100 + 1000 * (P + 1) * (A + 1) * Q * (O + 1)) * ((1 + Y) * (1 + N))) := by
  have hv1 : v1 ≤ Q * (S * O) := by linarith
  have f1 : 3 * Y * (v1 + w1) ≤ 3 * Y * (Q * (S * O)) := mul_le_mul_of_nonneg_left hn1' (by positivity)
  have f2 : P * v1 ≤ P * (Q * (S * O)) := mul_le_mul_of_nonneg_left hv1 hP0
  have f3 : A * (P * v1) ≤ A * (P * (Q * (S * O))) := mul_le_mul_of_nonneg_left f2 hA0
  calc _ = 3 * Y * (v1 + w1) + 3 * (v2 + w2) + 2 * S + P * (4 * S) + 3 * (A * S) + 9 * (P * v1) +
        36 * (A * (P * v1)) := by ring
    _ ≤ 3 * Y * (Q * (S * O)) + 3 * (Q * (S * N)) + 2 * S + P * (4 * S) + 3 * (A * S) + 9 * (P * (Q * (S * O))) +
        36 * (A * (P * (Q * (S * O)))) := by linarith
    _ = S * (3 * (Y * (Q * O)) + 3 * (Q * N) + 2 + 4 * P + 3 * A + 9 * (P * (Q * O)) + 36 * (A * (P * (Q * O)))) := by ring
    _ ≤ S * ((100 + 1000 * (P + 1) * (A + 1) * Q * (O + 1)) * ((1 + Y) * (1 + N))) := by
      refine mul_le_mul_of_nonneg_left ?_ hS.le
      have hZ : 1 ≤ (1 + Y) * (1 + N) := by nlinarith [mul_nonneg hY0 hN0]
      have hZY : Y ≤ (1 + Y) * (1 + N) := by nlinarith [mul_nonneg hY0 hN0]
      have hZN : N ≤ (1 + Y) * (1 + N) := by nlinarith [mul_nonneg hY0 hN0]
      set Z := (1 + Y) * (1 + N) with hZdef
      have hZ0 : 0 ≤ Z := by linarith
      set T := (P + 1) * (A + 1) * Q * (O + 1) with hT
      have g1 : Q * O ≤ T := by
        have : 1 * 1 * Q * O ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have g2 : Q ≤ T := by
        have : 1 * 1 * Q * 1 ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have g3 : P ≤ T := by
        have : P * 1 * 1 * 1 ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have g4 : A ≤ T := by
        have : 1 * A * 1 * 1 ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have g5 : P * (Q * O) ≤ T := by
        have : P * 1 * Q * O ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have g6 : A * (P * (Q * O)) ≤ T := by
        have : P * A * Q * O ≤ (P + 1) * (A + 1) * Q * (O + 1) := by gcongr <;> linarith
        linarith
      have hT0 : 0 ≤ T := hQ0.le.trans g2
      have i1 : Y * (Q * O) ≤ Z * T := mul_le_mul hZY g1 (by positivity) hZ0
      have i2 : Q * N ≤ T * Z := mul_le_mul g2 hZN hN0 hT0
      have i3 : T ≤ T * Z := le_mul_of_one_le_right hT0 hZ
      have e : (100 + 1000 * (P + 1) * (A + 1) * Q * (O + 1)) * Z = 100 * Z + 1000 * (T * Z) := by rw [hT]; ring
      rw [e]
      linarith

/-- The norms of the error jets at the own cut. -/
theorem fullPole_error_norm {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (V1 V2 : CircleC2Jet α) (W1 W2 D : CircleC1Jet α)
    {l b m x y Y S A : ℝ} (hA0 : 0 ≤ A) (hS : 0 < S) (hS1 : S ≤ 1) (hlb : |l * b| ≤ 3 * Y) (hbb : |b| ≤ 3) (hm : |m| ≤ 3)
    (hx : |x| ≤ 2 * S) (hy : |y| ≤ 4 * S) (hD : ‖D‖ ≤ A * S) :
    ‖(l * b) • V1 - b • V2 + circleC2ConstantJet α x‖ + ‖(l * b) • W1 - b • W2 + circleC2ToC1Jet hα1 (circleC2ConstantJet α y) -
        m • (D + b • circleC2ToC1Jet hα1 V1 + b • circleC1JetProduct D (circleC2ToC1Jet hα1 V1))‖ ≤
      3 * Y * ‖V1‖ + 3 * ‖V2‖ + 2 * S + (3 * Y * ‖W1‖ + 3 * ‖W2‖ + firstHolderProjectionConstant α * (4 * S) +
        3 * (A * S + 3 * (firstHolderProjectionConstant α * ‖V1‖) +
          3 * (4 * A * (firstHolderProjectionConstant α * ‖V1‖)))) := by
  have hP0 : 0 ≤ firstHolderProjectionConstant α := firstHolderProjectionConstant_nonneg α
  have h1 := norm_circleC2ToC1Jet_le hα1 V1
  have h2 : ‖circleC1JetProduct D (circleC2ToC1Jet hα1 V1)‖ ≤ 4 * A * (firstHolderProjectionConstant α * ‖V1‖) :=
    (norm_circleC1JetProduct_le D _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hD.trans (mul_le_of_le_one_right hA0 hS1)) (by norm_num)) h1 (norm_nonneg _) (by positivity))
  have e2 := (norm_circleC2ToC1Jet_le hα1 (circleC2ConstantJet α y)).trans (mul_le_mul_of_nonneg_left
    ((norm_circleC2ConstantJet_le α y).trans hy) hP0)
  have s1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a B : ℝ) (v : E) (C : ℝ) (ha : |a| ≤ B) (hv : ‖v‖ ≤ C)
      (hB : 0 ≤ B) : ‖a • v‖ ≤ B * C := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ha hv (norm_nonneg _) hB
  have h3Y : 0 ≤ 3 * Y := (abs_nonneg _).trans hlb
  have e3 := (norm_add_le (D + b • circleC2ToC1Jet hα1 V1) (b • circleC1JetProduct D (circleC2ToC1Jet hα1 V1))).trans
    (add_le_add ((norm_add_le D (b • circleC2ToC1Jet hα1 V1)).trans (add_le_add hD (s1 b 3 _ _ hbb h1 (by norm_num))))
      (s1 b 3 _ _ hbb h2 (by norm_num)))
  refine add_le_add ?_ ?_
  · refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact s1 _ _ V1 _ hlb le_rfl h3Y
    · exact s1 _ _ V2 _ hbb le_rfl (by norm_num)
    · exact (norm_circleC2ConstantJet_le α x).trans hx
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ ?_)) e2)) ?_)
    · exact s1 _ _ W1 _ hlb le_rfl h3Y
    · exact s1 _ _ W2 _ hbb le_rfl (by norm_num)
    · exact s1 _ _ _ _ hm e3 (by norm_num)

/-- The constant in the errors at the own cut. -/
def fullPoleTraceConstant (α : ℝ≥0) : ℝ :=
  100 + 1000 * (firstHolderProjectionConstant α + 1) * (64 * (1 + 2 * Real.exp 2) + 1) * fullCutJetConstant *
    (8 * filledOmegaC2JetBound + 1)

theorem fullPole_error_total {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (V1 V2 : CircleC2Jet α) (W1 W2 D : CircleC1Jet α)
    {l b m x y Y S N NΩ : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) (hY0 : 0 ≤ Y) (hl : |l| ≤ Y) (hb0 : 0 < b) (hb : b ≤ 3) (hm : |m| ≤ 3)
    (hx : |x| ≤ 2 * S) (hy : |y| ≤ 4 * S) (hD : ‖D‖ ≤ 64 * (1 + 2 * Real.exp 2) * S) (hN0 : 0 ≤ N) (hNΩ0 : 0 ≤ NΩ)
    (hNΩ : NΩ ≤ 8 * filledOmegaC2JetBound) (hn1 : ‖V1‖ + ‖W1‖ ≤ fullCutJetConstant * (S * NΩ))
    (hn2 : ‖V2‖ + ‖W2‖ ≤ fullCutJetConstant * (S * N)) :
    ‖(l * b) • V1 - b • V2 + circleC2ConstantJet α x‖ + ‖(l * b) • W1 - b • W2 + circleC2ToC1Jet hα1 (circleC2ConstantJet α y) -
        m • (D + b • circleC2ToC1Jet hα1 V1 + b • circleC1JetProduct D (circleC2ToC1Jet hα1 V1))‖ ≤
      fullPoleTraceConstant α * (S * (1 + Y) * (1 + N)) := by
  have hQ1 : 1 ≤ fullCutJetConstant := by
    unfold fullCutJetConstant
    have : 0 ≤ 256 * (1 + 2 * Real.exp 2) := by positivity
    nlinarith
  have hlb : |l * b| ≤ 3 * Y := by
    rw [abs_mul, abs_of_pos hb0]
    exact (mul_le_mul hl hb hb0.le hY0).trans_eq (by ring)
  refine (fullPole_error_norm hα1 V1 V2 W1 W2 D (by positivity) hS hS1 hlb (by rwa [abs_of_pos hb0]) hm hx hy hD).trans ?_
  refine (fullPole_error_sum (norm_nonneg W1) hY0 hS (firstHolderProjectionConstant_nonneg α) (by positivity)
    fullCutJetConstant_pos hQ1 (hNΩ0.trans hNΩ) hN0
    (hn1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNΩ hS.le) fullCutJetConstant_pos.le)) hn2).trans_eq ?_
  unfold fullPoleTraceConstant
  ring

/-- The conormal derivative of `b (ω ℓ - f)`. -/
theorem fullPole_conormal {ω f ℓ g : ℝ → ℝ} {b m S q : ℝ} (hS : 0 < S) (hω : DifferentiableAt ℝ ω S) (hf : DifferentiableAt ℝ f S)
    (hℓ : HasDerivAt ℓ (m / S) S) (hg : g =ᶠ[𝓝 S] fun r => b * (ω r * ℓ r - f r)) :
    -(S * q) * derivWithin g (Ici S) S = ℓ S * b * (-(S * q) * derivWithin ω (Ici S) S) -
      b * (-(S * q) * derivWithin f (Ici S) S) - q * (b * ω S) * m := by
  have hder := (((hω.hasDerivAt.mul hℓ).sub hf.hasDerivAt).const_mul b).congr_of_eventuallyEq hg
  rw [hder.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici S), hω.derivWithin (uniqueDiffWithinAt_Ici S),
    hf.derivWithin (uniqueDiffWithinAt_Ici S)]
  field_simp
  ring

theorem fullPole_conormal_reading {X l b m W1 W2 ωS ω0 V1 q D x1 x2 : ℝ} (h : X = l * b * x1 - b * x2 - q * (b * ωS) * m)
    (h0 : ωS = ω0 + V1) (h1 : x1 = 0 + W1) (h2 : x2 = 0 + W2) (hD : D = q - 1) (hb : b * ω0 = 1) :
    X = -1 + (l * b * W1 - b * W2 + (1 - m) - m * (D + b * V1 + b * (D * V1))) := by
  subst h0 h1 h2 hD
  rw [h]
  linear_combination -q * m * hb

/-- The derivative of the logarithmic factor. -/
theorem fullPole_log_deriv {k S κ : ℝ} (hk : 0 < k) (hS : 0 < S) :
    HasDerivAt (fun r => Real.log (r / k) * (1 - κ * (r / k) ^ 2))
      ((1 - κ * (S / k) ^ 2 - 2 * κ * (S / k) ^ 2 * Real.log (S / k)) / S) S := by
  have h1 : HasDerivAt (fun r : ℝ => r / k) (1 / k) S := (hasDerivAt_id S).div_const k
  have h2 := (h1.log (div_pos hS hk).ne').mul (((h1.pow 2).const_mul κ).const_sub 1)
  refine h2.congr_deriv ?_
  have hk' := hk.ne'
  have hS' := hS.ne'
  change 1 / k / (S / k) * (1 - κ * (S / k) ^ 2) + Real.log (S / k) * -(κ * (((2 : ℕ) : ℝ) * (S / k) ^ (2 - 1) * (1 / k))) = _
  norm_num
  field_simp
  ring

section
set_option hygiene false in
local notation "K₁" => filledDoublingScale d t.val

/-- The traces of `b (ω ℓ - f)` at a full cut, where `ℓ` is the logarithm with its correction, from those of `ω` and `f`. -/
theorem fullPole_own_traces_of {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (t : Ici (filledDoublingA d)) {c S b κ ω0 f0 N NΩ : ℝ} {ω f p : ℝ × ℝ → ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hs1 : S / filledDoublingScale d t.val ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hb0 : 0 < b) (hb : b ≤ 3) (hbω : b * ω0 = 1)
    (hN0 : 0 ≤ N) (hNΩ0 : 0 ≤ NΩ) (hNΩ : NΩ ≤ 8 * filledOmegaC2JetBound)
    (hω : FullCutTraces α d t.val c S ω (fun _ => ω0) (fun _ => 0) (fullCutJetConstant * (S * NΩ)))
    (hf : FullCutTraces α d t.val c S f (fun _ => f0) (fun _ => 0) (fullCutJetConstant * (S * N)))
    (hωd : ∀ θ, DifferentiableAt ℝ (fun r => ω (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ r)) S)
    (hfd : ∀ θ, DifferentiableAt ℝ (fun r => f (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ r)) S)
    (hp : ∀ θ, ∀ᶠ r in 𝓝 S, p (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ r) =
      b * (ω (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ r) *
        (Real.log (r / filledDoublingScale d t.val) * (1 - κ * (r / filledDoublingScale d t.val) ^ 2)) -
          f (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ r))) :
    FullCutTraces α d t.val c S p (fun _ => Real.log S + (-Real.log (filledDoublingScale d t.val) - b * f0)) (fun _ => -1)
      (fullPoleTraceConstant α * (S * (1 + |Real.log (S / filledDoublingScale d t.val)|) * (1 + N))) := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hklo := filledDoublingScale_ge_half hd0 hd t.property
  refine hω.elim fun V1 h => h.elim fun W1 h1 => hf.elim fun V2 h => h.elim fun W2 h2 => ?_
  have hDn := norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t hS.le hS1 hα1
  have hDv : ∀ θ, values (filledConormalMultiplierDifferenceC1Jet hd0 hd t hS.le hS1 hα1).val.1 θ =
      filledDoublingScale d t.val / filledDoublingScale d
        (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, c) θ S).1 - 1 := by
    intro θ
    change filledDoublingScale d t.val / filledDoublingScale d (t.val + S * circleCosine (2 * Real.pi) 1 θ /
        filledDoublingScale d t.val) - 1 = filledDoublingScale d t.val / filledDoublingScale d
          (t.val + S * 1 * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t.val) - 1
    rw [mul_one]
  generalize filledConormalMultiplierDifferenceC1Jet hd0 hd t hS.le hS1 hα1 = D at hDn hDv
  have hs0 : 0 < S / K₁ := div_pos hS hk
  have hs2 : S / K₁ ≤ 2 * S := by rw [div_le_iff₀ hk]; nlinarith
  have hsc := fullPole_scalar_bounds hκ0 hκ hs0 hs1
  have hlog : Real.log (S / K₁) = Real.log S - Real.log K₁ := Real.log_div hS.ne' hk.ne'
  refine ⟨_, _, fullPole_error_total hα1 V1 V2 W1 W2 D hS hS1 (abs_nonneg (Real.log (S / K₁))) hsc.2.1 hb0 hb hsc.2.2.2
    (hsc.1.trans hs2) (hsc.2.2.1.trans (by linarith)) hDn hN0 hNΩ0 hNΩ h1.1 h2.1, fun θ => ⟨?_, ?_⟩⟩
  · rw [(hp θ).self_of_nhds, (h1.2 θ).1, (h2.2 θ).1]
    change b * ((ω0 + V1.val.1 θ) * _ - (f0 + V2.val.1 θ)) = Real.log S + (-Real.log K₁ - b * f0) +
      (Real.log (S / K₁) * (1 - κ * (S / K₁) ^ 2) * b * V1.val.1 θ - b * V2.val.1 θ +
        (Real.log (S / K₁) * (1 - κ * (S / K₁) ^ 2) - Real.log (S / K₁)))
    linear_combination Real.log (S / K₁) * (1 - κ * (S / K₁) ^ 2) * hbω + hlog
  · have hcon := fullPole_conormal (q := K₁ / filledDoublingScale d (filledPhysicalRadialCurve K₁ (t.val, c) θ S).1) hS (hωd θ)
      (hfd θ) (fullPole_log_deriv (κ := κ) hk hS) (hp θ)
    have h5 := h1.2 θ
    have h6 := h2.2 θ
    unfold filledPhysicalCutScaledConormalTrace at h5 h6 ⊢
    simp only [mul_div_assoc] at h5 h6 ⊢
    refine fullPole_conormal_reading hcon h5.1 h5.2 h6.2 (hDv θ) hbω

end

section
variable {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
  (hδ1 : δ < 1)

/-- The norm of the jet of the solution of lem:filled, with the conjugation factor. -/
def farJetNorm (G : FilledCylinderSource (filledDoublingA d) α) : ℝ :=
  ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1
    (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2‖

theorem farJetNorm_le (G : FilledCylinderSource (filledDoublingA d) α) : farJetNorm hd0 hd hα hα1 hδ hδ1 G ≤
    128 * filledOmegaC2JetBound * (filledCylinderCompleteC2Constant α δ * (1 + |d|⁻¹) * ‖G‖) := by
  have hc := (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 G).2.2.2.1
  have hΩ : 0 ≤ filledOmegaC2JetBound := (norm_nonneg _).trans (norm_filledOmegaC2Jet_le hd0.le hd hα1.le)
  have h1 := norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le
    (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1 (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2
  have h2 : |(filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1| + 16 * ‖(filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2‖ ≤
      16 * (filledCylinderCompleteC2Constant α δ * (1 + |d|⁻¹) * ‖G‖) := by
    have h0 := abs_nonneg (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1
    linarith
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

include hd0 hd in
theorem inv_omega_mem {t0 : ℝ} (ht0 : filledDoublingA d ≤ t0) :
    0 < (filledDoublingArticleOmega d (t0, 0))⁻¹ ∧ (filledDoublingArticleOmega d (t0, 0))⁻¹ ≤ 3 := by
  have h := filledDoublingArticleOmega_uniform_bounds hd0.le hd (t0, 0) ht0
  have h0 : 0 < filledDoublingArticleOmega d (t0, 0) := by linarith [h.1]
  exact ⟨inv_pos.mpr h0, inv_le_of_inv_le₀ (by norm_num) (by linarith [h.1])⟩

variable {r0 t0 c : ℝ} {G : FilledCylinderSource (filledDoublingA d) α} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2)
include hr0

/-- **(eq:monopole) at another full cut.** -/
theorem fullPoleField_cross_traces (ht0 : filledDoublingA d ≤ t0) (t1 : Ici (filledDoublingA d)) (θ1 : ℝ) {S : ℝ} (hS : 0 < S)
    (hS1 : S ≤ 1) (hgap : S / filledDoublingScale d t1.val < t1.val - filledDoublingA d) (hcentre : 2 * r0 < holeDist t0 c (t1.val, θ1))
    (hsep : ∀ θ, 2 * r0 < holeDist t0 c (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ S)) :
    FullCutTraces α d t1.val θ1 S (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G)
      (fun _ => fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G (t1.val, θ1)) (fun _ => 0)
      (3 * fullCutJetConstant * (S * farJetNorm hd0 hd hα hα1 hδ hδ1 G)) := by
  have hb := inv_omega_mem hd0 hd ht0
  have hp {q : ℝ × ℝ} (hq : 2 * r0 < holeDist t0 c q) : ∀ᶠ x in 𝓝 q, fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G x =
      -(filledDoublingArticleOmega d (t0, 0))⁻¹ * farSourceField hd0 hd hα hα1 hδ hδ1 G x := by
    filter_upwards [poleSeed_zero hr0 hq] with x hx
    unfold fullPoleField
    rw [hx]
    ring
  have h1 := (correction_full_cut_traces hd0.le hd hα1.le hδ.le hδ1.le _ (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2 t1 θ1
    hS hS1 hgap).smul_congr (p := fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G) fun θ => hp (hsep θ)
  have e1 := (hp hcentre).self_of_nhds
  have h2 := h1.mono (M' := 3 * fullCutJetConstant * (S * farJetNorm hd0 hd hα hα1 hδ hδ1 G)) (by
    rw [abs_neg, abs_of_pos hb.1, mul_assoc]
    exact mul_le_mul_of_nonneg_right hb.2 (mul_nonneg fullCutJetConstant_pos.le (mul_nonneg hS.le (norm_nonneg _))))
  simp only [mul_zero] at h2
  rw [e1]
  exact h2

/-- The regular constant of the monopole at its own centre, in the physical coordinate: `K_jj`, with the term `-log λ(t₀)`. -/
def fullPoleOwnConstant (t0 c : ℝ) (G : FilledCylinderSource (filledDoublingA d) α) : ℝ :=
  -Real.log (filledDoublingScale d t0) -
    (filledDoublingArticleOmega d (t0, 0))⁻¹ * farSourceField hd0 hd hα hα1 hδ hδ1 G (t0, c)

include hr1

/-- **(eq:monopole) at the own cut.** -/
theorem fullPoleField_own_traces (t : Ici (filledDoublingA d)) {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hgap : S / filledDoublingScale d t.val < t.val - filledDoublingA d) (hSr : S / filledDoublingScale d t.val < r0) :
    FullCutTraces α d t.val c S (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t.val c G)
      (fun _ => Real.log S + fullPoleOwnConstant hd0 hd hα hα1 hδ hδ1 t.val c G) (fun _ => -1)
      (fullPoleTraceConstant α * (S * (1 + |Real.log (S / filledDoublingScale d t.val)|) *
        (1 + farJetNorm hd0 hd hα hα1 hδ hδ1 G))) := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hb := inv_omega_mem hd0 hd t.property
  have hV := polePotential_mem t.val
  have hbΩ : (filledDoublingArticleOmega d (t.val, 0))⁻¹ * filledDoublingArticleOmega d (t.val, c) = 1 := by
    have e : filledDoublingArticleOmega d (t.val, c) = filledDoublingArticleOmega d (t.val, 0) := by
      rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0.le hd,
        filledDoublingArticleOmega_eq_exp_globalLogWeight hd0.le hd (t.val, 0)]
    rw [e]
    exact inv_mul_cancel₀ (filledDoublingArticleOmega_pos hd0.le hd _).ne'
  have hNΩ : ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le 1 (0 : FilledC2HolderJet (filledDoublingA d) α)‖ ≤
      8 * filledOmegaC2JetBound := by
    refine (norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le 1 _).trans_eq ?_
    rw [abs_one, norm_zero, mul_zero, add_zero, mul_one]
  have hT1 := correction_full_cut_traces hd0.le hd hα1.le hδ.le hδ1.le 1
    (0 : FilledC2HolderJet (filledDoublingA d) α) t c hS hS1 hgap
  have he : filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le 1 (0 : FilledC2HolderJet (filledDoublingA d) α) =
      filledDoublingArticleOmega d := funext fun q => filledNativeOmegaCorrection_one hd hα1.le hδ.le hδ1.le q
  rw [he] at hT1
  have hT2 := correction_full_cut_traces hd0.le hd hα1.le hδ.le hδ1.le
    (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).1 (filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 G).2 t c hS hS1 hgap
  refine fullPole_own_traces_of hd0.le hd hα1.le t (κ := polePotential t.val / 4) (N := farJetNorm hd0 hd hα hα1 hδ hδ1 G) hS hS1
    (by linarith) (by linarith [hV.1]) (by linarith [hV.2]) hb.1 hb.2 hbΩ (norm_nonneg _) (norm_nonneg _) hNΩ hT1 hT2
    (fun θ => ?_) (fun θ => ?_) (fun θ => ?_)
  · exact (((contDiff_filledDoublingArticleOmega hd0.le hd).differentiable (by simp)).comp
      ((contDiff_filledPhysicalRadialCurve _ (t.val, c) θ).differentiable (by norm_num))).differentiableAt
  · exact differentiableAt_filledNativeCorrectionRadialTrace hd0.le hd hα1.le hδ.le hδ1.le t c _ _ θ
      (filled_receiving_circle_strict_interior_of_centre_gap d hk hS.le hgap c θ)
  · have h1 : ∀ᶠ r in 𝓝 S, r / filledDoublingScale d t.val < r0 :=
      (continuous_id.div_const _).continuousAt.eventually (gt_mem_nhds hSr)
    filter_upwards [h1, lt_mem_nhds hS] with r hr hr'
    unfold fullPoleField
    rw [poleSeed_curve hr0 hr1 hk (le_of_lt hr') (le_of_lt hr) θ, add_zero]
    rfl

end


end Steklov.Realization.Analytic
