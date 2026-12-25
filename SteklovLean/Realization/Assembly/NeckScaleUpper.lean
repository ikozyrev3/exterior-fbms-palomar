module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Assembly.FullNeckInitial
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies

@[expose] public section

/-! **The scale on the necks is at most ten times the conformal factor.** The upper halves of `full_neck_ratio` and `half_neck_ratio` for the actual necks. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Analytic.Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option autoImplicit false
local instance localInstance_fcf38daa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local notation "Pl" => ℝ × ℝ

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M₀ : ℝ}
  (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M₀) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1)
include hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1

/-- **The scale on a full neck.** -/
theorem full_neck_upper : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (T : FullBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), FullNeckInput χ α K r₀ t T s η S B' v →
    ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (M : Set ExteriorAmbient), (∀ X ∈ T.patch (Real.sqrt t), P + Q X ∈ M) → ∀ {R : ExteriorAmbient → ℝ}, (∀ Y ∈ M, 0 < R Y) → FullScale T (Real.sqrt t) (fun X => R (P + Q X)) →
      ∀ x : Pl, |x.1| < S → R (P + Q (fullBridgeNeck ψ S T x)) ≤ 10 * (T.a * Real.cosh x.1) := by
  obtain ⟨Λ, hΛ, ratio⟩ := full_neck_ratio (L := 9) (by norm_num)
  filter_upwards [full_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, neck_ring_size hc he hs hm hψ h0 h1 hM false (α := α) hK hr₀, self_mem_nhdsWithin] with t main size ht
  intro T s η S B' v I P Q M hQ R hR sc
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
  exact fun x hx => (r1 x ⟨hx, fun k => absurd k (by decide)⟩).2.2
end

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M₀ : ℝ}
  (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M₀) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1)
include hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1

/-- **The scale on a half neck.** -/
theorem half_neck_upper : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (M : Set ExteriorAmbient),
    Q '' range (D.rectangle (Real.sqrt t)) ⊆ M → ∀ {R : ExteriorAmbient → ℝ}, (∀ Y ∈ M, 0 < R Y) → D.hasScale (Real.sqrt t) (R ∘ Q) →
      ∀ x ∈ neckInterior true S, R (Q (bridgeNeck ψ S (Real.sqrt t) D x)) ≤ 10 * (D.a * Real.cosh x.1) := by
  obtain ⟨Λ, hΛ, ratio⟩ := half_neck_ratio (L := 9) (by norm_num)
  filter_upwards [half_neck_near hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, half_neck_piece hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, half_neck_charts hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1,
    neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / 4 by norm_num))] with t near₀ piece₀ main size ht small
  intro D s η S B' v I Q M hQ R hR sc
  change 0 < t at ht
  have hp : 0 < D.a := I.valid.2.1.1
  have near := near₀ D s η S B' v I
  have piece₁ := piece₀ D s η S B' v I (.refl ℝ _) (range (D.rectangle (Real.sqrt t))) (by simp)
  have eχ := I.cutoff
  subst eχ
  obtain ⟨S4, a16, ring⟩ := size D.a 0 D.c D.k s η S B' hp I.waist I.slope I.graph I.pos I.cut
  have x24 (x : Pl) (hx : x ∈ neckInterior true S) : |x.2| ≤ 4 := (hx.2 rfl).le.trans (by linarith [Real.pi_le_four])
  obtain ⟨r1, r2⟩ := ratio ψ I.valid sc (Real.sqrt_pos.mpr ht) (by linarith) S4 I.cut a16 (fun x hx q => ring x hx.1.le (x24 x hx) q) (fun x hx => ⟨(piece₁.smooth x hx).continuousAt, piece₁.mem x hx, near x hx⟩)
    fun x hx y hy d => piece₁.lipschitz (by norm_num) hx hy d
  exact fun x hx => (r1 x hx).2.2
end

/-- **The scale on the half necks of the doublings.** -/
theorem half_necks_upper_family {U J : Type} [Fintype U] [Fintype J] {G₀ : ℝ} {Fm : DoublingDataFamily U J} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : J) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        let D := halfBridgeOf χ a c B v outer
        HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ {R : ExteriorAmbient → ℝ},
        (∀ Y ∈ N, 0 < R Y) → D.hasScale (Real.sqrt τ) (R ∘ Q) →
          ∀ x ∈ neckInterior true S, R (Q (neckPiece true χ ψ S a k 0 c (uncurry B) (fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) x)) ≤ 10 * (a * Real.cosh x.1) := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  have bh := half_neck_upper hc he hs hn hm hψ h0 h1 hM hN hr₂ ha ha1
  have idh := half_interpolant_eq hc he hs hn hm (α := α) hN hr₂
  have gp := DF.pos
  filter_upwards [DF.waist, DF.above, waist_eventually gp (bh.and idh), waist_eventually gp (root_log_small he₂),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above bh small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have sm := (small _ hv).1
  have big (a : ℝ) (hp : 0 < a) : 0 ≤ a * |Real.log τ| ^ 2 * τ := by positivity
  intro j B v hdata outer a k c D E S hS hcut Q M' hQ
  obtain ⟨B', k', eB, mid, _⟩ := half d hd hd1.le τ ht sm A hp K' j B v hdata
  obtain ⟨hp', hτa, haτ, hβ', _, _, _, _, _, hgap, _⟩ := hdata
  have ek : k = k' := traceFree_eq (by positivity) eB mid
  have hK0 : 0 ≤ N₀ := by linarith
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht hK0 hp' ha ha1 (halfGapEstimate_mono n4' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact hβ'.trans (mul_le_mul_of_nonneg_right n4 hp'.le)
  have mid' := middleGraph_mono n3 mid
  rw [← ek] at mid'
  have I : HalfNeckInput χ α N r₂ τ D 0 _ S B' v :=
    { cutoff := rfl, valid := E.valid, regular := E.regular, middleNeumann := E.middleNeumann, collarNeumann := E.neumann, waist := hat, slope := hbc, middle := eB, graph := mid', gapMem := mQ
      gapNorm := nQ.trans (mul_le_mul_of_nonneg_right (by simp only [N]; linarith) (big a hp'))
      collar := fun sign hsg F T T2 x x1 x2 x3 => (bh _ hv).2 a c k 0 _ B B' v F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2 (x3 rfl)
      pos := hS, cut := hcut }
  intro R hR sc
  exact (bh _ hv).1 D 0 _ S B' v I Q M' hQ hR sc


end Steklov.Realization.Nonlinear
