module

public import SteklovLean.Realization.Analytic.BlendHeight
public import SteklovLean.Realization.Analytic.NeckActual
public import SteklovLean.Realization.Analytic.NeckEnd
public import SteklovLean.Realization.Analytic.ShiftedGraph

@[expose] public section

/-! **prop:operator, the actual neck up to the cut.** One parametrization of the neck of a bridge over `|σ| ≤ S`, `a cosh S = (5/2) √τ`: the forced bridge for `|σ| ≤ S - 1`, and the
interpolated graph in the rectified coordinates of `neck_end` beyond. On every unit patch, also across the beginning `r = √τ` of the interpolation, it differs from the reference
neck by `C 𝔯`, with three derivatives and as an operator. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-- The scales in the collar of the neck end. -/
theorem end_range {S : ℝ} (hS : 0 < S) (h : 100 ≤ Real.cosh S) (w : ℝ) :
    4 < S ∧ (S - 37 / 32 ≤ |w| → 1 / 5 * Real.cosh S < Real.cosh w) ∧ (|w| ≤ S + 5 / 32 → Real.cosh w < 6 / 5 * Real.cosh S) ∧
      (|w| ≤ S - 31 / 32 → Real.cosh w ≤ 2 / 5 * Real.cosh S) := by
  have hE := Real.exp_pos S
  have hI : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hI0 := Real.exp_pos (-S)
  have cS := Real.cosh_eq S
  have E1 : 199 ≤ Real.exp S := by linarith
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have small (c : ℝ) (hc : c < 1) : Real.exp c ≤ 1 / (1 - c) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := Real.add_one_le_exp (-c)
    have h2 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos c]
  have s5 := small (5 / 32) (by norm_num)
  have s1 := small (1 / 32) (by norm_num)
  norm_num at s5 s1
  have S4 : 4 < S := by
    by_contra q
    have h1 : Real.exp S ≤ Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have h2 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le e2.le 4
    have h3 : (2.7182818286 : ℝ) ^ 4 ≤ 100 := by norm_num
    linarith
  refine ⟨S4, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · have h1 : Real.cosh (S - 37 / 32) ≤ Real.cosh w := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith)]; exact hw)
    refine lt_of_lt_of_le ?_ h1
    have h2 : Real.exp S = Real.exp (S - 37 / 32) * (Real.exp 1 * Real.exp (5 / 32)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp 1 * Real.exp (5 / 32) ≤ 2.7182818286 * (32 / 27) := mul_le_mul e2.le s5 (Real.exp_pos _).le (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (S - 37 / 32)).le
    rw [← h2] at h4
    have h5 := Real.exp_pos (-(S - 37 / 32))
    rw [Real.cosh_eq (S - 37 / 32), cS]
    linarith
  · have h1 : Real.cosh w ≤ Real.cosh (S + 5 / 32) := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S + 5 / 32)]; exact hw)
    refine h1.trans_lt ?_
    have h2 : Real.exp (S + 5 / 32) ≤ Real.exp S * (32 / 27) := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left s5 hE.le
    have h3 : Real.exp (-(S + 5 / 32)) ≤ Real.exp (-S) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.cosh_eq (S + 5 / 32), cS]
    linarith
  · have h1 : Real.cosh w ≤ Real.cosh (S - 31 / 32) := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S - 31 / 32)]; exact hw)
    refine h1.trans ?_
    have h2 : Real.exp (S - 31 / 32) * Real.exp 1 = Real.exp S * Real.exp (1 / 32) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left s1 hE.le
    have h4 := mul_le_mul_of_nonneg_left e1.le (Real.exp_pos (S - 31 / 32)).le
    have h5 : Real.exp (-(S - 31 / 32)) ≤ 3 := by
      refine (Real.exp_le_exp.mpr (by linarith : -(S - 31 / 32) ≤ 1)).trans (by linarith)
    rw [Real.cosh_eq (S - 31 / 32), cS]
    linarith

/-- The bridge depends on the angle modulo `2π` at a full centre. -/
theorem preBridge_angle (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (σ : ℝ) {φ φ' : ℝ} (h : (φ : Real.Angle) = φ') :
    preBridge false χ a k b c B (σ, φ) = preBridge false χ a k b c B (σ, φ') ∧ neckRadius false χ a k b c (σ, φ) = neckRadius false χ a k b c (σ, φ') := by
  have hcos : Real.cos φ = Real.cos φ' := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
  have hsin : Real.sin φ = Real.sin φ' := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
  have hf : forceHeight χ a b c σ φ = forceHeight χ a b c σ φ' := by simp only [forceHeight, forceAngle, hcos, hsin]
  constructor
  · simp only [preBridge, rawPoint, forceVector, hf, h, Bool.false_eq_true, ite_false]
  · simp only [neckRadius, rawRadius, hf, h, Bool.false_eq_true, ite_false]

/-- Over the ring of a bridge tail, the bridge is the graph of the tail. -/
theorem tail_graph {half : Bool} {χ : ℝ → ℝ} {R a k b c sign : ℝ} {B : ℝ × ℝ → ℝ} {F : ℂ → ℝ} (T : IsBridgeTail half χ R a k b c sign B F) (hR : 0 < R) {v : ℝ × ℝ}
    (h1 : R ≤ neckRadius half χ a k b c v) (h2 : neckRadius half χ a k b c v ≤ 4 * R) (hv : 0 ≤ sign * v.1) (hh : half = true → |v.2| < Real.pi / 2) :
    preBridge half χ a k b c B v 2 = F (horizontal (preBridge half χ a k b c B v)) := by
  have r0 : 0 < neckRadius half χ a k b c v := hR.trans_le h1
  let x := horizontal (preBridge half χ a k b c B v)
  have ex : x = ((neckRadius half χ a k b c v : ℝ) : ℂ) * (Complex.cos v.2 + Complex.sin v.2 * Complex.I) := by
    simp only [x, horizontal_bridge]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have nx : ‖x‖ = neckRadius half χ a k b c v := by rw [ex, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have mem : x ∈ matchingRing half R := by
    cases half
    · exact ⟨by rw [nx]; exact h1, by rw [nx]; exact h2⟩
    · refine ⟨⟨by rw [nx]; exact h1, by rw [nx]; exact h2⟩, ?_⟩
      change 0 ≤ x.re
      simp only [x, horizontal_bridge]
      exact mul_nonneg r0.le (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hh rfl))).le
  obtain ⟨σ, e1, e2, e3, e4, e5, e6⟩ := T x mem
  have same : preBridge half χ a k b c B (v.1, x.arg) = preBridge half χ a k b c B v ∧ neckRadius half χ a k b c (v.1, x.arg) = neckRadius half χ a k b c v := by
    cases half
    · refine preBridge_angle χ a k b c B v.1 ?_
      rw [ex]
      have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle r0 (v.2 : Real.Angle)
      simpa using this
    · have : x.arg = v.2 := by
        obtain ⟨p1, p2⟩ := abs_lt.mp (hh rfl)
        have hp := Real.pi_pos
        rw [ex]
        exact Complex.arg_mul_cos_add_sin_mul_I r0 ⟨by linarith, by linarith⟩
      rw [this]; exact ⟨rfl, rfl⟩
  have s : v.1 = σ := e3 v.1 hv (same.2.trans nx.symm)
  calc preBridge half χ a k b c B v 2 = preBridge half χ a k b c B (v.1, x.arg) 2 := by rw [same.1]
    _ = preBridge half χ a k b c B (σ, x.arg) 2 := by rw [s]
    _ = F x := e6

/-- The neck of a bridge up to the cut `|σ| = S`, in rectified coordinates. `X ±1` are the graphs on the two sides. -/
def neckPiece (half : Bool) (χ ψ : ℝ → ℝ) (S a k b c : ℝ) (B : ℝ × ℝ → ℝ) (X : ℝ → ℂ → ℝ) (v : ℝ × ℝ) : ExteriorAmbient :=
  if |v.1| ≤ S - 1 then forcedBridge half χ a k b c B v else ringSurface half a (X (SignType.sign v.1)) (v + endShift half χ ψ S a k b c v)

/-- **The actual neck is close to the reference neck**, up to and slightly beyond the cut. -/
theorem neck_piece_close {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t →
      ∃ F : ℝ → ℂ → ℝ, (∀ sign, |sign| = 1 → IsBridgeTail half χ (Real.sqrt t) a k b c sign B (F sign) ∧ IsBridgeTail half χ (Real.sqrt t / 2) a k b c sign B (F sign)) ∧
        let X := fun sign => physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) (F sign) (fun x => pull B x + sign * v x)
        ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → D ⊆ ball x₀ 1 → (∀ x ∈ D, |x.1| < S + 1 / 8 ∧ (half = true → |x.2| < Real.pi / 2)) →
          (C3Bound D (C * (a * Real.cosh x₀.1)) fun x =>
            (a * Real.cosh x₀.1)⁻¹ • (neckPiece half χ ψ S a k b c B X x - (bridgeCentre half + a • cat x.1 x.2))) ∧
          ∀ x ∈ D, S - 1 < |x.1| → Real.sqrt t / 2 < ‖ringC a (x + endShift half χ ψ S a k b c x)‖ ∧ ‖ringC a (x + endShift half χ ψ S a k b c x)‖ < 3 * Real.sqrt t := by
  have K0 : 0 < K := by linarith
  obtain ⟨C₀, hC₀, height⟩ := blend_height hc he hs hn hm hK hr₀ half ha ha1
  obtain ⟨ε₁, C₁, hε₁, hC₁, core⟩ := forced_neck hc he hs hm half ha ha1 K0 hr₀ K0
  obtain ⟨ε₂, C₂, hε₂, hC₂, turn⟩ := bridge_turn hc he hs hm half (α := α) K0 hr₀ K0
  obtain ⟨ε₃, C₃, hε₃, hC₃, ends⟩ := neck_end hc he hs hm hψ h0 h1 hM half (α := α) K0 hr₀ K0
  obtain ⟨ε₄, C₄, hε₄, hC₄, shift⟩ := shift_close half hC₀ hC₃
  refine ⟨C₁ + 16 * C₄, by positivity, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [height, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min (min (min (ε₁ / 16) (ε₂ / 4)) (min (ε₃ / 4) (ε₄ / 4)))
    (min (min (1 / (128 * (C₂ + 1))) (1 / (128 * (C₃ + 1)))) (1 / (40 * K))) by positivity))] with t height ht small
  intro a b c k s η S B v hp hat hbc mid mQ nQ hS hcut
  change 0 < t at ht
  simp only [lt_min_iff] at small
  obtain ⟨⟨⟨s1, s2⟩, s3, s4⟩, ⟨s5, s6⟩, s7⟩ := small
  have R2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  generalize Real.sqrt t = R at *
  rw [lt_div_iff₀ (by positivity)] at s5 s6 s7
  have cS : 100 ≤ Real.cosh S := by
    have e : R * (K * R) * Real.cosh S ≥ 5 / 2 * R := by
      have := mul_le_mul_of_nonneg_right hat (Real.cosh_pos S).le
      rw [hcut, ← R2] at this; linarith
    have e' : K * R * Real.cosh S ≥ 5 / 2 := by
      by_contra q
      have := mul_lt_mul_of_pos_left (not_le.mp q) hR
      linarith
    have := Real.cosh_pos S
    nlinarith
  have S4 := (end_range hS cS 0).1
  have G (sign : ℝ) (hsg : |sign| = 1) := height a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  choose! F tail tail2 gr using G
  refine ⟨F, fun sign h => ⟨tail sign h, tail2 sign h⟩, ?_⟩
  intro X x₀ D hx₀ hD hDb hDR
  -- scales of the patch
  have scale (x) (hx : x ∈ D) : a * Real.cosh x.1 ≤ 4 * (a * Real.cosh x₀.1) ∧ a * Real.cosh x₀.1 ≤ 4 * (a * Real.cosh x.1) ∧ a * Real.cosh x.1 < 4 * R := by
    have h3 : |x.1 - x₀.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt (hDb hx))
    have h4 := (end_range hS cS x.1).2.2.1 (by linarith [(hDR x hx).1])
    refine ⟨?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (cosh_near h3) hp.le; linarith
    · rw [abs_sub_comm] at h3
      have := mul_le_mul_of_nonneg_left (cosh_near h3) hp.le; linarith
    · have := mul_lt_mul_of_pos_left h4 hp; linarith
  have hρ0 : 0 < a * Real.cosh x₀.1 := mul_pos hp (Real.cosh_pos _)
  set ρ₀ := a * Real.cosh x₀.1 with hρ₀
  let W := fun x : ℝ × ℝ => neckPiece half χ ψ S a k b c B X x - (bridgeCentre half + a • cat x.1 x.2)
  -- the local statement
  suffices loc : ∀ x ∈ D, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ x ∈ N ∧ C3Bound N ((C₁ + 16 * C₄) * ρ₀) (fun x => ρ₀⁻¹ • W x) ∧
      (S - 1 < |x.1| → R / 2 < ‖ringC a (x + endShift half χ ψ S a k b c x)‖ ∧ ‖ringC a (x + endShift half χ ψ S a k b c x)‖ < 3 * R) by
    refine ⟨⟨fun x hx => ?_, fun j hj x hx => ?_⟩, fun x hx => (loc x hx).choose_spec.2.2.2⟩
    · obtain ⟨N, oN, mN, b, -⟩ := loc x hx
      exact (b.smooth.contDiffAt (oN.mem_nhds mN)).contDiffWithinAt
    · obtain ⟨N, oN, mN, b, -⟩ := loc x hx
      exact b.bound j hj x mN
  intro x hx
  obtain ⟨c1, c2, c3⟩ := scale x hx
  rcases lt_or_ge |x.1| (S - 1) with q | q
  · -- the core
    obtain ⟨m1, n1⟩ := core B k s η a b c mid hp hbc x₀ hx₀ (show a * Real.cosh x₀.1 ≤ ε₁ by rw [← hρ₀]; linarith)
    have cb := C3Bound.of_scaled isOpen_ball m1 n1
    refine ⟨ball x₀ 1 ∩ {y | |y.1| < S - 1}, isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const), ⟨hDb hx, q⟩, ?_, fun h => absurd h (not_lt.mpr q.le)⟩
    have oN : IsOpen (ball x₀ 1 ∩ {y : ℝ × ℝ | |y.1| < S - 1}) := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
    have cb' : C3Bound (ball x₀ 1 ∩ {y : ℝ × ℝ | |y.1| < S - 1}) (C₁ * ρ₀) _ := ⟨cb.smooth.mono inter_subset_left, fun j hj y hy => cb.bound j hj y hy.1⟩
    refine (cb'.mono (mul_le_mul_of_nonneg_right (by linarith) hρ0.le)).congr oN fun y hy => ?_
    have : |y.1| ≤ S - 1 := le_of_lt hy.2
    simp only [W, neckPiece, ite_eq_left this]
    rfl
  -- the collar and the graph
  have hx1 : 3 < |x.1| := by linarith
  let sign : ℝ := SignType.sign x.1
  have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at hx1; linarith
  have hsg : |sign| = 1 := by
    rcases lt_or_gt_of_ne x0 with h | h
    · simp [sign, sign_neg h]
    · simp [sign, sign_pos h]
  have sgx : sign * x.1 = |x.1| := by
    rcases lt_or_gt_of_ne x0 with h | h
    · simp [sign, sign_neg h, abs_of_neg h]
    · simp [sign, sign_pos h, abs_of_pos h]
  let x₁ : ℝ × ℝ := (x.1, x₀.2)
  have hx₁ : |x₁.2| ≤ 4 := hx₀
  set ρ₁ := a * Real.cosh x₁.1 with hρ₁
  have hρ1 : 0 < ρ₁ := mul_pos hp (Real.cosh_pos _)
  have c3' : ρ₁ < 4 * R := c3
  have c1' : ρ₁ ≤ 4 * ρ₀ := c1
  let D' : Set (ℝ × ℝ) := ball x₁ 1 ∩ {y | S - 37 / 32 < |y.1| ∧ |y.1| < S + 5 / 32 ∧ 0 < sign * y.1} ∩ {y | half = true → |y.2| < Real.pi / 2}
  let N : Set (ℝ × ℝ) := D ∩ {y | |y.1 - x.1| < 1 / 2 ∧ S - 9 / 8 < |y.1| ∧ 0 < sign * y.1}
  have oh : IsOpen {y : ℝ × ℝ | half = true → |y.2| < Real.pi / 2} := by
    cases half
    · have e : {y : ℝ × ℝ | false = true → |y.2| < Real.pi / 2} = univ := eq_univ_of_forall fun y h => absurd h (by decide)
      rw [e]; exact isOpen_univ
    · have e : {y : ℝ × ℝ | true = true → |y.2| < Real.pi / 2} = {y | |y.2| < Real.pi / 2} := Set.ext fun y => ⟨fun h => h rfl, fun h _ => h⟩
      rw [e]; exact isOpen_lt (by fun_prop) continuous_const
  have op1 : Continuous fun y : ℝ × ℝ => |y.1| := by fun_prop
  have op2 : Continuous fun y : ℝ × ℝ => sign * y.1 := by fun_prop
  have op3 : Continuous fun y : ℝ × ℝ => |y.1 - x.1| := by fun_prop
  have oD' : IsOpen D' := (isOpen_ball.inter ((isOpen_lt continuous_const op1).inter ((isOpen_lt op1 continuous_const).inter (isOpen_lt continuous_const op2)))).inter oh
  have oN : IsOpen N := hD.inter ((isOpen_lt op3 continuous_const).inter ((isOpen_lt continuous_const op1).inter (isOpen_lt continuous_const op2)))
  have snd (y) (hy : y ∈ D) : |y.2 - x₀.2| < 1 := by rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) (hDb hy)
  have inb (y : ℝ × ℝ) (h1 : |y.1 - x.1| < 1) (h2 : |y.2 - x₀.2| < 1) : y ∈ ball x₁ 1 := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨h1, h2⟩
  have ND' : N ⊆ D' := fun y hy => ⟨⟨inb y (by linarith [hy.2.1]) (snd y hy.1), by linarith [hy.2.2.1], by linarith [(hDR y hy.1).1], hy.2.2.2⟩, (hDR y hy.1).2⟩
  have D'b : D' ⊆ ball x₁ 1 := fun y hy => hy.1.1
  have x₁2 : 2 ≤ |x₁.1| := by change 2 ≤ |x.1|; linarith
  obtain ⟨bE, pE⟩ := ends B k s η a b c S mid hp hbc x₁ x₁2 hx₁ (by rw [← hρ₁]; linarith)
  obtain ⟨bT, pT⟩ := turn B k s η a b c mid hp hbc x₁ x₁2 hx₁ (by rw [← hρ₁]; linarith)
  rw [← hρ₁] at bE bT
  have szE (y) (hy : y ∈ ball x₁ 1) : |(endShift half χ ψ S a k b c y).1| ≤ 1 / 32 := by
    have h := bE.bound 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero] at h
    refine ((norm_fst_le _).trans h).trans ?_
    nlinarith
  have szT (y) (hy : y ∈ ball x₁ 1) : |neckTurn half χ a k b c y| ≤ 1 / 32 := by
    have h := bT.bound 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero] at h
    refine ((norm_fst_le ((neckTurn half χ a k b c y, 0) : ℝ × ℝ)).trans h).trans ?_
    nlinarith
  -- shifting a point changes the distance to the waist by at most the shift
  have ab {u e : ℝ} (h1 : 0 < sign * u) (h2 : 1 < |u|) (h3 : |e| ≤ 1 / 32) : 0 < sign * (u + e) ∧ |(|u + e| - |u|)| ≤ 1 / 32 := by
    refine ⟨?_, (abs_abs_sub_abs_le_abs_sub (u + e) u).trans (by rwa [add_sub_cancel_left])⟩
    have e1 : |sign * e| ≤ 1 / 32 := by rw [abs_mul, hsg, one_mul]; exact h3
    have e2 : sign * u = |u| := by rw [← abs_of_pos h1, abs_mul, hsg, one_mul]
    rw [mul_add, e2]
    linarith [(abs_le.mp e1).1]
  have mE : ∀ y ∈ N, y + endShift half χ ψ S a k b c y ∈ D' := by
    intro y hy
    have hyD := ND' hy
    obtain ⟨p1, p2⟩ := ab hy.2.2.2 (by linarith [hy.2.2.1]) (szE y (D'b hyD))
    obtain ⟨p3, p4⟩ := abs_le.mp p2
    have p5 := szE y (D'b hyD)
    have f2 : (y + endShift half χ ψ S a k b c y).2 = y.2 := add_zero y.2
    refine ⟨⟨inb _ ?_ (by rw [f2]; exact snd y hy.1), ?_, ?_, p1⟩, ?_⟩
    · have : (y + endShift half χ ψ S a k b c y).1 - x.1 = (y.1 - x.1) + (endShift half χ ψ S a k b c y).1 := by simp only [Prod.fst_add]; ring
      rw [this]
      exact (abs_add_le _ _).trans_lt (by linarith [hy.2.1])
    · change S - 37 / 32 < |y.1 + (endShift half χ ψ S a k b c y).1|; linarith [hy.2.2.1]
    · change |y.1 + (endShift half χ ψ S a k b c y).1| < S + 5 / 32; linarith [(hDR y hy.1).1]
    · intro hh; change |(y + endShift half χ ψ S a k b c y).2| < _; rw [f2]; exact (hDR y hy.1).2 hh
  have hh := gr sign hsg x₁ D' hx₁ oD' D'b (by rw [← hρ₁]; linarith) fun y hy => by
    obtain ⟨-, r2, r3, -⟩ := end_range hS cS y.1
    have r2 := mul_lt_mul_of_pos_left (r2 hy.1.2.1.le) hp
    have r3 := mul_lt_mul_of_pos_left (r3 hy.1.2.2.1.le) hp
    exact ⟨by linarith, by linarith, hy.1.2.2.2, hy.2⟩
  have fin := shift a x₁ N D' _ (endShift half χ ψ S a k b c) oN oD' ND' D'b hp hx₁ (by rw [← hρ₁]; linarith) hh
    ⟨bE.smooth.mono (ND'.trans D'b), fun j hj y hy => bE.bound j hj y (D'b (ND' hy))⟩ mE
  rw [← hρ₁] at fin
  have xN : x ∈ N := ⟨hx, by simp, by linarith, by rw [sgx]; linarith⟩
  refine ⟨N, oN, xN, ?_, fun _ => ?_⟩
  rotate_left
  · have h := mE x xN
    obtain ⟨-, r2, r3, -⟩ := end_range hS cS (x + endShift half χ ψ S a k b c x).1
    have r2 := mul_lt_mul_of_pos_left (r2 h.1.2.1.le) hp
    have r3 := mul_lt_mul_of_pos_left (r3 h.1.2.2.1.le) hp
    rw [norm_ringC hp]
    exact ⟨by linarith, by linarith⟩
  -- the piece is the shifted graph on `N`
  have key : ∀ y ∈ N, neckPiece half χ ψ S a k b c B X y = neckGraph half a (fun x => X sign (ringC a x) - a * x.1) (y + endShift half χ ψ S a k b c y) := by
    intro y hy
    have sy : (SignType.sign y.1 : ℝ) = sign := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsg with h | h
      · have := hy.2.2.2; rw [h] at this ⊢; rw [sign_pos (by linarith)]; simp
      · have := hy.2.2.2; rw [h] at this ⊢; rw [sign_neg (by linarith)]; simp
    have rg : neckGraph half a (fun x => X sign (ringC a x) - a * x.1) = ringSurface half a (X sign) := (ringSurface_eq half a (X sign)).symm
    rw [rg]
    by_cases q1 : |y.1| ≤ S - 1
    · simp only [neckPiece, ite_eq_left q1]
      have yb := D'b (ND' hy)
      obtain ⟨-, -, e3, -⟩ := pT y yb
      obtain ⟨p1, p2⟩ := ab hy.2.2.2 (by linarith [hy.2.2.1]) (szT y yb)
      obtain ⟨p3, p4⟩ := abs_le.mp p2
      obtain ⟨-, r2, -, r4⟩ := end_range hS cS (y.1 + neckTurn half χ a k b c y)
      have r2 := mul_lt_mul_of_pos_left (r2 (by linarith [hy.2.2.1])) hp
      have r4 := mul_le_mul_of_nonneg_left (r4 (by linarith)) hp.le
      rw [← e3] at r2 r4
      have nr : ‖horizontal (preBridge half χ a k b c B y)‖ ≤ R := by
        rw [horizontal_bridge]
        have e : (⟨neckRadius half χ a k b c y * Real.cos y.2, neckRadius half χ a k b c y * Real.sin y.2⟩ : ℂ) = ringC a (y + (neckTurn half χ a k b c y, 0)) := by
          rw [e3]; apply Complex.ext <;> simp [ringC, mul_assoc]
        rw [e, norm_ringC hp]
        change a * Real.cosh (y.1 + neckTurn half χ a k b c y) ≤ R
        rw [← e3]; linarith
      refine ((pE y yb).2.1 (X sign) ?_ q1).symm
      rw [tail_graph (tail2 sign hsg) (half_pos hR) (by linarith) (by linarith) hy.2.2.2.le (hDR y hy.1).2]
      have w1 : physicalPregluingWeight R (2 * R) (horizontal (preBridge half χ a k b c B y)) = 1 := by
        refine articlePregluingRadialWeight_eq_one_of_radiusSq_le hR.le (by linarith) _ ?_
        have (x : ℂ) : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [articlePregluingRadiusSq, sq]
        rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) nr 2
      simp only [X, physicalPregluingBlend, w1]; ring
    · simp only [neckPiece, ite_eq_right q1, sy]
  have fin2 := fin.smul oN (show 0 ≤ ρ₀⁻¹ * ρ₁ by positivity)
  refine (fin2.mono ?_).congr oN fun y hy => ?_
  · have z1 : ρ₀⁻¹ * ρ₁ ≤ 4 := by rw [inv_mul_le_iff₀ hρ0]; linarith
    calc ρ₀⁻¹ * ρ₁ * (C₄ * ρ₁) ≤ 4 * (C₄ * (4 * ρ₀)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC₁ hρ0.le]
  · simp only [W, key y hy, smul_smul]
    congr 1
    field_simp


end Steklov.Realization.Analytic.Jets
