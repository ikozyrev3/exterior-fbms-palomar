module

public import SteklovLean.Realization.Nonlinear.EdgeChart
public import SteklovLean.Realization.Nonlinear.NeckInitialError
public import SteklovLean.Realization.Nonlinear.NeckScale

@[expose] public section

/-! **The initial error on a half neck.** `half_neck_source`: if `Ω R² H` is bounded by `B` in the scaled norm of the surface on a half bridge, then `Ω 𝔯² H` in the coordinates `(σ, φ)` of the half neck, `𝔯 = a cosh σ`, is an element of the
source space of the half cylinder with norm at most `C B`. -/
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
local instance localInstance_c531342c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The half neck of a half bridge. -/
def bridgeNeck (ψ : ℝ → ℝ) (S ρ : ℝ) (D : StackHalfBridge) : Pl → ExteriorAmbient :=
  neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar ρ sign (z.re, z.im))

theorem cosh_near {x y : ℝ} (h : |x - y| ≤ 1) : Real.cosh y ≤ 3 * Real.cosh x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e := Real.exp_one_lt_d9
  have key (a b : ℝ) (q : b - a ≤ 1) : Real.exp b ≤ 3 * Real.exp a := by
    calc Real.exp b = Real.exp (b - a) * Real.exp a := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 3 * Real.exp a := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr q).trans (by linarith)) (Real.exp_pos _).le
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith [key x y (by linarith), key (-x) (-y) (by linarith)]

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M₀ : ℝ}
  (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M₀) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1)
include hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1

/-- The half necks are near the centre of the chart of the sphere. -/
theorem half_neck_near : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v → ∀ x ∈ neckInterior true S, ‖bridgeNeck ψ S (Real.sqrt t) D x - sphereChartXAxis‖ ≤ 1 / 4 := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ true ha ha1
  have K0 : 0 < K := by linarith
  filter_upwards [close, neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < min (1 / 100) (1 / (100 * (C₁ + 1))) by positivity))] with t close size ht small
  intro D s η S B' v H x hx
  change 0 < t at ht
  obtain ⟨s1, s2⟩ := lt_min_iff.mp small
  rw [lt_div_iff₀ (by positivity)] at s2
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : 0 < D.a := H.valid.2.1.1
  have eχ := H.cutoff
  subst eχ
  obtain ⟨S4, a16, -⟩ := size D.a 0 D.c D.k s η S B' hp H.waist H.slope H.graph H.pos H.cut
  obtain ⟨F, tail, bd⟩ := close D.a 0 D.c D.k s η S B' v hp H.waist H.slope H.graph H.gapMem H.gapNorm H.pos H.cut
  have x24 : |x.2| ≤ 4 := (hx.2 rfl).le.trans (by linarith [Real.pi_le_four])
  let U := ball x 1 ∩ neckInterior true S
  obtain ⟨b1, b2⟩ := bd x U x24 (isOpen_ball.inter (neckInterior_open true S).1) inter_subset_left fun y hy => ⟨by linarith [hy.2.1], hy.2.2⟩
  have xU : x ∈ U := ⟨mem_ball_self one_pos, hx⟩
  have e : bridgeNeck ψ S (Real.sqrt t) D x = _ := neckPiece_actual_eq (I := fun sign z => D.collar (Real.sqrt t) sign (z.re, z.im)) (ψ := ψ) hp H.pos (by linarith) H.cut ht H.middle tail H.collar (hx.2) (b2 x xU)
  rw [e]
  have b := b1.bound 0 (by norm_num) x xU
  rw [norm_iteratedFDeriv_zero, norm_smul, norm_inv, Real.norm_eq_abs] at b
  have r0 : 0 < D.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
  rw [abs_of_pos r0, inv_mul_le_iff₀ r0] at b
  have rs : D.a * Real.cosh x.1 ≤ 5 / 2 * Real.sqrt t := by
    rw [← H.cut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos H.pos]; exact hx.1.le)) hp.le
  have ca : ‖D.a • cat x.1 x.2‖ ≤ 2 * (D.a * Real.cosh x.1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (norm_cat_le _ _) hp.le).trans_eq (by ring)
  have ce : bridgeCentre true = sphereChartXAxis := by simp [bridgeCentre]
  rw [ce] at b
  generalize D.a * Real.cosh x.1 = r at *
  have tri (P : ExteriorAmbient) : ‖P - sphereChartXAxis‖ ≤ ‖P - (sphereChartXAxis + D.a • cat x.1 x.2)‖ + ‖D.a • cat x.1 x.2‖ := by
    refine (le_of_eq ?_).trans (norm_add_le _ _)
    congr 1; abel
  refine (tri _).trans ((add_le_add b ca).trans ?_)
  have r1 : r ≤ 1 := by linarith
  have h2 : r * (C₁ * r) ≤ C₁ * r := mul_le_of_le_one_left (by positivity) r1
  have h3 : C₁ * r ≤ C₁ * (5 / 2 * Real.sqrt t) := mul_le_mul_of_nonneg_left rs hC₁
  nlinarith

/-- The half necks are pieces of the surface. -/
theorem half_neck_piece : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (M : Set ExteriorAmbient),
    Q '' range (D.rectangle (Real.sqrt t)) ⊆ M → SurfacePiece M (fun x => Q (bridgeNeck ψ S (Real.sqrt t) D x)) (neckInterior true S) (fun x => D.a * Real.cosh x.1) 9 (1 / 64) := by
  filter_upwards [half_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1] with t main
  intro D s η S B' v H Q M hQ
  have hp : 0 < D.a := H.valid.2.1.1
  have eχ := H.cutoff
  subst eχ
  have all := main D s η S B' v rfl H.valid H.regular H.middleNeumann H.collarNeumann H.waist H.slope H.middle H.graph H.gapMem H.gapNorm H.collar H.pos H.cut
  have loc (x : Pl) (hx : x ∈ neckInterior true S) : ContDiffAt ℝ 2 (bridgeNeck ψ S (Real.sqrt t) D) x ∧ bridgeNeck ψ S (Real.sqrt t) D x ∈ range (D.rectangle (Real.sqrt t)) ∧
      ∀ w, D.a * Real.cosh x.1 / 2 * ‖w‖ ≤ ‖fderiv ℝ (bridgeNeck ψ S (Real.sqrt t) D) x w‖ ∧ ‖fderiv ℝ (bridgeNeck ψ S (Real.sqrt t) D) x w‖ ≤ 3 * (D.a * Real.cosh x.1) * ‖w‖ := by
    obtain ⟨m, E, a, b, c, -⟩ := all x hx.1.le (hx.2 rfl).le
    have nb : StackOuter.halfStrip ∈ 𝓝 x := by
      filter_upwards [(isOpen_lt (f := fun y : Pl => |y.2|) (by fun_prop) continuous_const).mem_nhds (hx.2 rfl)] with y hy using le_of_lt hy
    rw [nhdsWithin_eq_nhds.mpr nb] at b
    have b' : bridgeNeck ψ S (Real.sqrt t) D =ᶠ[𝓝 x] E := b
    exact ⟨a.congr_of_eventuallyEq b', m, fun w => by rw [b'.fderiv_eq]; exact c w⟩
  have dQ (x : Pl) (hx : x ∈ neckInterior true S) (w : Pl) : ‖fderiv ℝ (fun x => Q (bridgeNeck ψ S (Real.sqrt t) D x)) x w‖ = ‖fderiv ℝ (bridgeNeck ψ S (Real.sqrt t) D) x w‖ := by
    have : fderiv ℝ (fun x => Q (bridgeNeck ψ S (Real.sqrt t) D x)) x = Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (bridgeNeck ψ S (Real.sqrt t) D) x) :=
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x ((loc x hx).1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [this]
    exact Q.norm_map _
  have r0 (x : Pl) : 0 < D.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
  refine ⟨(neckInterior_open true S).1, (neckInterior_open true S).2, fun x hx => Q.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (loc x hx).1, fun x hx => ?_, fun x hx => hQ (mem_image_of_mem _ (loc x hx).2.1), fun x _ => r0 x, fun x hx y hy d w => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have k := ((loc x hx).2.2 w).1
    rw [← dQ x hx, hw, norm_zero] at k
    have := r0 x
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k (by linarith))
  · rw [dQ y hy]
    refine ((loc y hy).2.2 w).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have dd : |x.1 - y.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (d.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left (cosh_near dd) hp.le
    linarith

/-- **The initial error on the half necks.** -/
theorem half_neck_source {a : ℝ≥0} (ea : (a : ℝ) = α) {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (M : Set ExteriorAmbient),
    Q '' range (D.rectangle (Real.sqrt t)) ⊆ M → ∀ {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η₀ V β → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, 0 < R Y) → D.hasScale (Real.sqrt t) (R ∘ Q) → ∀ {B : ℝ}, 0 ≤ B →
      (∀ X ∈ Q '' range (D.rectangle (Real.sqrt t)), sourceBoundAt M (R X) α κ B (fun Y => W Y * R Y ^ 2 * H Y) X) →
      ∃ g : HalfAngularSource S a, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values g p = chartCurvature β (fun x => Q (bridgeNeck ψ S (Real.sqrt t) D x)) (D.a * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ C * B := by
  obtain ⟨Λ, hΛ, ratio⟩ := half_neck_ratio (L := 9) (by norm_num)
  obtain ⟨C, hC, holder⟩ := chart_source_holder (L := 9) (K := 10) (κ₁ := 1 / 64) (by norm_num) (by norm_num) hΛ ha ha1.le hκ (by norm_num)
  refine ⟨512 * C, by positivity, ?_⟩
  filter_upwards [half_neck_near hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, half_neck_piece hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, half_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1,
    neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / 4 by norm_num))] with t near₀ piece₀ main size ht small
  intro D s η S B' v I Q M hQ η₀ V β fl hV ν H R hν hH ext hR sc B hB src
  change 0 < t at ht
  have hp : 0 < D.a := I.valid.2.1.1
  have near := near₀ D s η S B' v I
  have piece₁ := piece₀ D s η S B' v I (.refl ℝ _) (range (D.rectangle (Real.sqrt t))) (by simp)
  have piece := piece₀ D s η S B' v I Q M hQ
  have eχ := I.cutoff
  subst eχ
  obtain ⟨S4, a16, ring⟩ := size D.a 0 D.c D.k s η S B' hp I.waist I.slope I.graph I.pos I.cut
  have x24 (x : Pl) (hx : x ∈ neckInterior true S) : |x.2| ≤ 4 := (hx.2 rfl).le.trans (by linarith [Real.pi_le_four])
  obtain ⟨r1, r2⟩ := ratio ψ I.valid sc (Real.sqrt_pos.mpr ht) (by linarith) S4 I.cut a16 (fun x hx q => ring x hx.1.le (x24 x hx) q) (fun x hx => ⟨(piece₁.smooth x hx).continuousAt, piece₁.mem x hx, near x hx⟩)
    fun x hx y hy d => piece₁.lipschitz (by norm_num) hx hy d
  have key := holder fl hV hν hH ext hR piece hB (fun x hx => (r1 x hx).2) r2 fun x hx => src _ (mem_image_of_mem _ (piece₁.mem x hx))
  obtain ⟨g, g1, g2⟩ := half_function_extension (S := S) I.pos (α := a) (by rw [← NNReal.coe_pos, ea]; exact ha) (by rw [← NNReal.coe_le_coe, ea]; exact ha1.le) (f := fun x => chartCurvature β (fun x => Q (bridgeNeck ψ S (Real.sqrt t) D x)) (D.a * Real.cosh x.1) (fun _ => 0) x) (B := C * B) (by positivity)
    fun x x1 x2 => ⟨(key x ⟨x1, fun _ => x2⟩).1, fun y y1 y2 d => by rw [ea]; exact (key x ⟨x1, fun _ => x2⟩).2 y ⟨y1, fun _ => y2⟩ d.le⟩
  exact ⟨g, g1, g2.trans_eq (by ring)⟩
end


end Steklov.Realization.Nonlinear
