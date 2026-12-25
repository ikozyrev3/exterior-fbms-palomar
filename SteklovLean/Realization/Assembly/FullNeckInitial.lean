module

public import SteklovLean.Realization.Assembly.FullNeckScale
public import SteklovLean.Realization.Nonlinear.FullNeckCharts
public import SteklovLean.Realization.Nonlinear.HalfNeckInitial
public import SteklovLean.Realization.Nonlinear.SheetPatchError

@[expose] public section

/-! **The initial error on a full neck.** `full_neck_source`: if `Ω R² H` is bounded by `B` in the scaled norm of the surface on a full bridge, then `Ω 𝔯² H` in the coordinates `(σ, φ)` of the neck, `𝔯 = a cosh σ`, is an element of the
source space of the cylinder with norm at most `C B`. The analogue of `half_neck_source`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_a161b1c9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The full neck of a full bridge. -/
def fullBridgeNeck (ψ : ℝ → ℝ) (S : ℝ) (T : FullBridge) : Pl → ExteriorAmbient :=
  neckPiece false T.χ ψ S T.a T.k T.b T.c (uncurry T.B) (fun sign z => T.f sign (z.re, z.im))

/-- The data of a full neck: the hypotheses of `full_neck_edgeChart`. -/
structure FullNeckInput (χ : ℝ → ℝ) (α K r₀ t : ℝ) (T : FullBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ) : Prop where
  cutoff : T.χ = χ
  valid : T.valid (Real.sqrt t)
  tailed : T.tailed (Real.sqrt t)
  waist : T.a ≤ K * t
  slope : |T.b| + |T.c| ≤ K * T.a
  middle : EqOn (uncurry T.B) B' (closedBall 0 (4 * Real.sqrt t))
  graph : MiddleGraph false α K r₀ T.k s η B'
  gapMem : MemScaledHolder (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
    (fun x => v x - (articleCatenoidLogTail T.a ‖x‖ + sphericalTail false T.a x + (T.b * x.re + T.c * x.im)))
  gapNorm : scaledHolderNorm (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
    (fun x => v x - (articleCatenoidLogTail T.a ‖x‖ + sphericalTail false T.a x + (T.b * x.re + T.c * x.im))) ≤ K * (T.a * |Real.log t| ^ 2 * t)
  collar : ∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail false χ (Real.sqrt t) T.a T.k T.b T.c sign B' F → IsBridgeTail false χ (Real.sqrt t / 2) T.a T.k T.b T.c sign B' F →
    ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (false = true → 0 < x.re) →
      T.f sign (x.re, x.im) = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x
  pos : 0 < S
  cut : T.a * Real.cosh S = 5 / 2 * Real.sqrt t

/-- Every angle is within `4` of `0` modulo the period. -/
theorem exists_turn (x : Pl) : ∃ n : ℤ, |(x + n • ((0 : ℝ), 2 * Real.pi)).2| ≤ 4 ∧ (x + n • ((0 : ℝ), 2 * Real.pi)).1 = x.1 := by
  have hp := Real.pi_pos
  refine ⟨-round (x.2 / (2 * Real.pi)), ?_, by simp⟩
  have h := abs_sub_round (x.2 / (2 * Real.pi))
  have e : (x + (-round (x.2 / (2 * Real.pi))) • ((0 : ℝ), 2 * Real.pi)).2 = (x.2 / (2 * Real.pi) - round (x.2 / (2 * Real.pi))) * (2 * Real.pi) := by
    change x.2 + (-round (x.2 / (2 * Real.pi))) • (2 * Real.pi) = _
    rw [zsmul_eq_mul, Int.cast_neg, sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * Real.pi)
  linarith [Real.pi_le_four]

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M₀ : ℝ}
  (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M₀) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1)
include hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1

/-- The full neck in one period: it lies in the bridge, is of class `C²`, and its derivative is comparable with the scale. -/
theorem full_neck_charts : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (T : FullBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), FullNeckInput χ α K r₀ t T s η S B' v → ∀ x : Pl, |x.1| ≤ S → |x.2| ≤ 4 →
    fullBridgeNeck ψ S T x ∈ T.patch (Real.sqrt t) ∧ ContDiffAt ℝ 2 (fullBridgeNeck ψ S T) x ∧
      ∀ w, T.a * Real.cosh x.1 / 2 * ‖w‖ ≤ ‖fderiv ℝ (fullBridgeNeck ψ S T) x w‖ ∧ ‖fderiv ℝ (fullBridgeNeck ψ S T) x w‖ ≤ 3 * (T.a * Real.cosh x.1) * ‖w‖ := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ false ha ha1
  filter_upwards [close, neck_ring_size hc he hs hm hψ h0 h1 hM false (α := α) hK hr₀, self_mem_nhdsWithin,
    sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / (5 * (C₁ + 1)) by positivity))] with t close size ht small
  intro T s η S B' v ⟨hχ, hv, tl, hat, hbc, eB, mid, mQ, nQ, hI, hS, hcut⟩ x x1 x2
  subst hχ
  change 0 < t at ht
  rw [lt_div_iff₀ (by positivity)] at small
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : 0 < T.a := hv.2.1.1
  obtain ⟨S4, a16, ring⟩ := size T.a T.b T.c T.k s η S B' hp hat hbc mid hS hcut
  obtain ⟨F, tail, bd⟩ := close T.a T.b T.c T.k s η S B' v hp hat hbc mid mQ nQ hS hcut
  let U : Set (ℝ × ℝ) := ball x 1 ∩ {y | |y.1| < S + 1 / 8}
  have oU : IsOpen U := isOpen_ball.inter (isOpen_lt (f := fun y : ℝ × ℝ => |y.1|) (by fun_prop) continuous_const)
  have xU : x ∈ U := ⟨mem_ball_self one_pos, by change |x.1| < _; linarith⟩
  obtain ⟨b1, b2⟩ := bd x U x2 oU inter_subset_left fun y hy => ⟨hy.2, fun h => absurd h (by decide)⟩
  have eq (y : ℝ × ℝ) (hy : y ∈ U) := neckPiece_actual_eq (I := fun sign z => T.f sign (z.re, z.im)) (ψ := ψ) hp hS (by linarith) hcut ht eB tail hI (fun h => absurd h (by decide)) (b2 y hy)
  have b1' := b1.congr oU (g := fun y => (T.a * Real.cosh x.1)⁻¹ • (fullBridgeNeck ψ S T y - (bridgeCentre false + T.a • cat y.1 y.2))) fun y hy => by simp only [fullBridgeNeck]; rw [eq y hy]
  have r0 : 0 < T.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
  have sY : ContDiffAt ℝ 2 (fullBridgeNeck ψ S T) x := by
    have sm := b1'.smooth.contDiffAt (oU.mem_nhds xU)
    have sW : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => cat y.1 y.2) x := cat_smooth.contDiffAt.of_le (by simp)
    have := (sm.const_smul (T.a * Real.cosh x.1)).add (contDiffAt_const (c := bridgeCentre false) |>.add (sW.const_smul T.a))
    refine (this.of_le (by norm_num)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [smul_smul]
    rw [mul_inv_cancel₀ r0.ne', one_smul]
    exact (sub_add_cancel _ _).symm
  refine ⟨full_neck_mem hv tl hR S4 hcut a16 ψ fun q => ring x x1 x2 q, sY, immersion_bound hp oU (subset_closure xU) sY (.of_forall fun _ _ => rfl) (bridgeCentre false) b1' ?_⟩
  have sc : T.a * Real.cosh x.1 ≤ 5 / 2 * Real.sqrt t := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; exact x1)) hp.le
  calc C₁ * (T.a * Real.cosh x.1) ≤ C₁ * (5 / 2 * Real.sqrt t) := mul_le_mul_of_nonneg_left sc hC₁
    _ ≤ 1 / 2 := by nlinarith

/-- **The initial error on the full necks.** -/
theorem full_neck_source {a : ℝ≥0} (ea : (a : ℝ) = α) {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (T : FullBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), FullNeckInput χ α K r₀ t T s η S B' v →
    ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (M : Set ExteriorAmbient), (∀ X ∈ T.patch (Real.sqrt t), P + Q X ∈ M) → ∀ {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η₀ V β →
      (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, 0 < R Y) → FullScale T (Real.sqrt t) (fun X => R (P + Q X)) → ∀ {B : ℝ}, 0 ≤ B →
      (∀ X ∈ T.patch (Real.sqrt t), sourceBoundAt M (R (P + Q X)) α κ B (fun Y => W Y * R Y ^ 2 * H Y) (P + Q X)) →
      ∃ g : AngularSource S a, (∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values g (p, (φ : AddCircle (2 * Real.pi))) = chartCurvature β (fun x => P + Q (fullBridgeNeck ψ S T x)) (T.a * Real.cosh p.1) (fun _ => 0) (p.1, φ)) ∧ ‖g‖ ≤ C * B := by
  obtain ⟨Λ, hΛ, ratio⟩ := full_neck_ratio (L := 9) (by norm_num)
  obtain ⟨C, hC, holder⟩ := chart_source_holder (L := 9) (K := 10) (κ₁ := 1 / 64) (by norm_num) (by norm_num) hΛ ha ha1.le hκ (by norm_num)
  refine ⟨512 * C, by positivity, ?_⟩
  filter_upwards [full_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, neck_ring_size hc he hs hm hψ h0 h1 hM false (α := α) hK hr₀, self_mem_nhdsWithin] with t main size ht
  intro T s η S B' v I P Q M hQ η₀ V β fl hV ν H R hν hH ext hR sc B hB src
  change 0 < t at ht
  have near := main T s η S B' v I
  have hp : 0 < T.a := I.valid.2.1.1
  have eχ := I.cutoff
  subst eχ
  obtain ⟨S4, a16, ring⟩ := size T.a T.b T.c T.k s η S B' hp I.waist I.slope I.graph I.pos I.cut
  let Y := fullBridgeNeck ψ S T
  let X : Pl → ExteriorAmbient := fun x => P + Q (Y x)
  have per : Periodic Y ((0 : ℝ), 2 * Real.pi) := fun x => neckPiece_periodic _ _ _ _ _ _ _ _ _ x
  have dper (n : ℤ) (x : Pl) : fderiv ℝ Y (x + n • ((0 : ℝ), 2 * Real.pi)) = fderiv ℝ Y x := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f => fderiv ℝ f x) (funext fun y => per.zsmul n y)
  have all (x : Pl) (hx : |x.1| ≤ S) : Y x ∈ T.patch (Real.sqrt t) ∧ ContDiffAt ℝ 2 Y x ∧ ∀ w, T.a * Real.cosh x.1 / 2 * ‖w‖ ≤ ‖fderiv ℝ Y x w‖ ∧ ‖fderiv ℝ Y x w‖ ≤ 3 * (T.a * Real.cosh x.1) * ‖w‖ := by
    obtain ⟨n, n1, n2⟩ := exists_turn x
    obtain ⟨a1, a2, a3⟩ := near (x + n • ((0 : ℝ), 2 * Real.pi)) (by rwa [n2]) n1
    refine ⟨?_, ?_, ?_⟩
    · have := per.zsmul n x
      rwa [show fullBridgeNeck ψ S T (x + n • ((0 : ℝ), 2 * Real.pi)) = Y x from this] at a1
    · have k : ContDiffAt ℝ 2 (fun y : Pl => Y (y + n • ((0 : ℝ), 2 * Real.pi))) x := ContDiffAt.comp x (f := fun y : Pl => y + n • ((0 : ℝ), 2 * Real.pi)) a2 (by fun_prop)
      rwa [show (fun y : Pl => Y (y + n • ((0 : ℝ), 2 * Real.pi))) = Y from funext fun y => per.zsmul n y] at k
    · intro w
      have k := a3 w
      rw [show fderiv ℝ (fullBridgeNeck ψ S T) (x + n • ((0 : ℝ), 2 * Real.pi)) = fderiv ℝ Y x from dper n x, n2] at k
      exact k
  have ringp (x : Pl) (hx : |x.1| ≤ S) (q : S - 1 < |x.1|) : Real.sqrt t / 2 ≤ ‖ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x)‖ ∧ ‖ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x)‖ ≤ 3 * Real.sqrt t := by
    have pr : Periodic (fun x : Pl => ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x)) ((0 : ℝ), 2 * Real.pi) := fun x => by
      have e1 : (x + (0, 2 * Real.pi)).1 = x.1 := add_zero x.1
      have e2 : (x + (0, 2 * Real.pi)).2 = x.2 + 2 * Real.pi := rfl
      have a1 : ((x.2 + 2 * Real.pi : ℝ) : Real.Angle) = (x.2 : Real.Angle) := by simp
      have s : endShift false T.χ ψ S T.a T.k T.b T.c (x + (0, 2 * Real.pi)) = endShift false T.χ ψ S T.a T.k T.b T.c x := by
        simp only [endShift, neckTurn, neckRadius, rawRadius, Bool.false_eq_true, ite_false, forceHeight, forceAngle, e1, e2, a1, Real.cos_add_two_pi, Real.sin_add_two_pi]
      change ringC T.a (x + (0, 2 * Real.pi) + _) = ringC T.a (x + _)
      rw [s]
      simp [ringC, endShift, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨n, n1, n2⟩ := exists_turn x
    have k := ring (x + n • ((0 : ℝ), 2 * Real.pi)) (by rwa [n2]) n1 (by rwa [n2])
    rwa [show ringC T.a (x + n • ((0 : ℝ), 2 * Real.pi) + endShift false T.χ ψ S T.a T.k T.b T.c (x + n • ((0 : ℝ), 2 * Real.pi))) = ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x) from pr.zsmul n x] at k
  have dX (x : Pl) (hx : |x.1| ≤ S) (w : Pl) : ‖fderiv ℝ X x w‖ = ‖fderiv ℝ Y x w‖ := by
    have : fderiv ℝ X x = Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ Y x) :=
      ((Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x ((all x hx).2.1.differentiableAt (by norm_num)).hasFDerivAt).const_add P).fderiv
    rw [this]
    exact Q.norm_map _
  have r0 (x : Pl) : 0 < T.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
  have cs {x y : Pl} (d : dist x y ≤ 1 / 64) : T.a * Real.cosh y.1 ≤ 3 * (T.a * Real.cosh x.1) := by
    have dd : |x.1 - y.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (d.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left (cosh_near dd) hp.le
    linarith
  have piece : SurfacePiece M X (neckInterior false S) (fun x => T.a * Real.cosh x.1) 9 (1 / 64) := by
    refine ⟨(neckInterior_open false S).1, (neckInterior_open false S).2, fun x hx => contDiffAt_const.add (Q.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (all x hx.1.le).2.1), fun x hx => ?_, fun x hx => hQ _ (all x hx.1.le).1, fun x _ => r0 x, fun x hx y hy d w => ?_⟩
    · refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
      have k := ((all x hx.1.le).2.2 w).1
      rw [← dX x hx.1.le, hw, norm_zero] at k
      have := r0 x
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k (by linarith))
    · rw [dX y hy.1.le]
      refine ((all y hy.1.le).2.2 w).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [cs d]
  obtain ⟨r1, r2⟩ := ratio ψ I.valid sc (Real.sqrt_pos.mpr ht) S4 I.cut a16 (fun x hx q => ringp x hx.1.le q) (fun x hx => ⟨(all x hx.1.le).2.1.continuousAt, (all x hx.1.le).1⟩)
    fun x hx y hy d => by
      have k := piece.lipschitz (by norm_num) hx hy d
      have e : X x - X y = Q (Y x - Y y) := by rw [map_sub]; exact add_sub_add_left_eq_sub _ _ _
      rw [e, Q.norm_map] at k
      exact k
  have key := holder fl hV hν hH ext hR piece hB (fun x hx => (r1 x hx).2) r2 fun x hx => src _ (all x hx.1.le).1
  obtain ⟨g, g1, g2⟩ := full_function_extension (S := S) I.pos (α := a) (by rw [← NNReal.coe_pos, ea]; exact ha) (by rw [← NNReal.coe_le_coe, ea]; exact ha1.le) (f := fun x => chartCurvature β X (T.a * Real.cosh x.1) (fun _ => 0) x)
    (fun σ φ => by
      have k (r : ℝ) : chartCurvature β X r (fun _ => 0) (σ, φ + 2 * Real.pi) = chartCurvature β X r (fun _ => 0) (σ, φ) := by
        have e (r : ℝ) (p : Pl) : chartCurvature β X r (fun _ => 0) p = r ^ 2 * chartCurvature β X 1 (fun _ => 0) p := by simp only [chartCurvature]; ring
        rw [e r, e r]
        exact congrArg _ (chartCurvature_periodic (fun u θ => congrArg (fun Z => P + Q Z) (by simpa using per (u, θ))) σ φ)
      exact k _) (B := C * B) (by positivity)
    fun x x1 _ => ⟨(key x ⟨x1, fun h => absurd h (by decide)⟩).1, fun y y1 d => by rw [ea]; exact (key x ⟨x1, fun h => absurd h (by decide)⟩).2 y ⟨y1, fun h => absurd h (by decide)⟩ d.le⟩
  exact ⟨g, g1, g2.trans_eq (by ring)⟩
end


end Steklov.Realization.Nonlinear
