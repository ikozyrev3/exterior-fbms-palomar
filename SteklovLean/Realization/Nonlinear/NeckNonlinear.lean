module

public import SteklovLean.Realization.Analytic.StackingGlued
public import SteklovLean.Realization.Nonlinear.NeckActualPatch
public import SteklovLean.Realization.Nonlinear.SheetNonlinear

@[expose] public section

/-! **lem:nonlinear on the necks of the constructed surfaces.** `half_necks_quadratic_family`: the half necks of every family of doublings. `full_necks_quadratic`: the full necks of the matched doublings, placed at their centres on the
catenoid. `stacking_necks_quadratic`: the half necks of the stacking. The constants are chosen before `d` (or `τ`), the forces and the data. `full_neck_remainder_map`, `half_neck_remainder_map`: the remainder as a map between the spaces
of def:broken on the ball of radius `ρ a`, with constant `73728 C / a`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local instance localInstance_5b33001b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_annulusCylinderPosition (c : ℝ) (q : HalfCylinder (Real.artanh c)) : annulusRadius c q.1 ≤ ‖annulusCylinderPosition c q‖ := by
  have h : ‖annulusCylinderPosition c q‖ ^ 2 = annulusRadius c q.1 ^ 2 + annulusHeight c q.1 ^ 2 := by
    have z : (AddCircle.homeomorphCircle' q.2 : ℂ).re ^ 2 + (AddCircle.homeomorphCircle' q.2 : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (AddCircle.homeomorphCircle' q.2)
      rw [Complex.normSq_apply] at this
      linarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [annulusCylinderPosition, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination annulusRadius c q.1 ^ 2 * z
  exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg (annulusHeight c q.1)]) (norm_nonneg _)

/-- **The half necks**, for every family of doublings. -/
theorem half_necks_quadratic_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient,
          PatchwiseQuadratic true β S a α ρ C fun x => 0 + Q (neckPiece true χ ψ S a k 0 c (uncurry B) (fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) x) := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨ρ, C, hρ, hC, bh⟩ := half_neck_patchwise hc he hs hn hm hψ h0 h1 hM hN hr₂ ha ha1 fl hβ hV
  have idh := half_interpolant_eq hc he hs hn hm (α := α) hN hr₂
  have gp := DF.pos
  refine ⟨ρ, C, hρ, hC, ?_⟩
  filter_upwards [DF.waist, DF.above, waist_eventually gp (bh.and idh), waist_eventually gp (root_log_small he₂),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above bh small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have sm := (small _ hv).1
  have big (a : ℝ) (hp : 0 < a) : 0 ≤ a * |Real.log τ| ^ 2 * τ := by positivity
  intro j B v hdata outer a k c S hS hcut Q
  obtain ⟨B', k', eB, mid, _⟩ := half d hd hd1.le τ ht sm A hp K' j B v hdata
  obtain ⟨hp', hτa, haτ, hβ', _, _, _, _, _, hgap, _⟩ := hdata
  have ek : k = k' := traceFree_eq (by positivity) eB mid
  have hK0 : 0 ≤ N₀ := by linarith
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht hK0 hp' ha ha1 (halfGapEstimate_mono n4' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact hβ'.trans (mul_le_mul_of_nonneg_right n4 hp'.le)
  have mid' := middleGraph_mono n3 mid
  rw [ek]
  refine (bh _ hv).1 a c k' 0 _ S (uncurry B) B' v _ hp' hat hbc eB mid' mQ (nQ.trans (mul_le_mul_of_nonneg_right (by simp only [N]; linarith) (big a hp')))
    (fun sign hsg F T T2 x x1 x2 x3 => ?_) hS hcut Q
  rw [← ek]
  exact (bh _ hv).2 a c k' 0 _ B B' v F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2 (x3 rfl)

/-- **The full necks of the matched doublings**, at their places on the catenoid. -/
theorem full_necks_quadratic (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K : ℝ} (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hη : 0 < η₀) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
        let b' := a / l * finiteDoublingFullRadialForce d A i
        let c := a / l * finiteDoublingFullAngularForce d A i
        ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient,
          PatchwiseQuadratic false β S a α ρ C fun x => annulusCylinderPosition u (A.fullPole i).val +
            Q (neckPiece false χ ψ S a k b' c B (fun sign x => fullInterpolant χ a k b' c (Real.sqrt τ) (curry B) gap outer sign (x.re, x.im)) x) := by
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  let N₀ := max 1 (max K₁ K)
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n1 : K₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n2' : K ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨ρ, C, hρ, hC, bf⟩ := far_neck_patchwise hc he hs hn hm hψ h0 h1 hM hN hr₁ ha ha1 fl hβ hη hV
  have idf := full_interpolant_eq hc he hs hn hm (α := α) hN hr₁
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  filter_upwards [full, win, matched_centres γ b, full_centres_far 1, waist_eventually gp (bf.and idf), waist_eventually gp (root_log_small he₁)]
    with d full win cen far bf small F hF z hz u A τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF z hz
  have sm := (small _ hv).1
  intro i B gap hdata outer a l k b' c S hS hcut Q
  obtain ⟨B', k', eB, mid, _⟩ := full τ ht sm A hp (cen F hF z hz) hsep K i B gap hdata
  obtain ⟨hp', haτ, hβ', _, _, _, _, _, _, hgap, _⟩ := hdata
  have ek : k = k' := traceFree_eq (B := curry B) (by positivity) eB mid
  have hK0 : 0 ≤ N₀ := by linarith
  obtain ⟨mQ, nQ⟩ := full_gap_ring ht hK0 hp' ha ha1 (Jets.fullGapEstimate_mono n2' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc := hβ'.trans (mul_le_mul_of_nonneg_right n2 hp'.le)
  have mid' := middleGraph_mono n1 mid
  rw [ek]
  refine (bf _ hv).1 a b' c k' 0 _ S B B' (pull gap) _ hp' hat hbc eB mid' mQ nQ (fun sign hsg F T T2 x x1 x2 _ => ?_) hS hcut _ Q
    ((far _ (cen F hF z hz i)).trans (norm_annulusCylinderPosition u _))
  rw [← ek]
  exact (bf _ hv).2 a b' c k' 0 _ B gap B' F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2

/-- **The half necks of the stacking.** -/
theorem stacking_necks_quadratic {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α A r : ℝ} (hr : 0 < r) (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c α B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient,
        PatchwiseQuadratic true β S a α ρ C fun x => 0 + Q (stackingHalfNeck τ χ ψ S a c B v outer x) := by
  let N₀ := max 1 A
  let N := 28 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n2' : A ≤ N₀ := le_max_right _ _
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨ρ, C, hρ, hC, main⟩ := half_neck_patchwise hc he hs hn hm hψ h0 h1 hM hN hr ha ha1 fl hβ hV
  refine ⟨ρ, C, hρ, hC, ?_⟩
  filter_upwards [main, half_interpolant_eq hc he hs hn hm (α := α) hN hr, self_mem_nhdsWithin] with τ main ident ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k, t, mid⟩, hp, _, h2, h3, hgap, _⟩ outer S hS hcut Q
  have mid := mid α ha ha1
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient B = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht (by linarith : 0 ≤ N₀) hp ha ha1 (halfGapEstimate_mono n2' hp hgap)
  have hat := h2.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 hp.le)
  have mid' := middleGraph_mono n2 mid
  unfold stackingHalfNeck
  rw [ek]
  refine main a c k t _ S (uncurry B) (uncurry B) v _ hp hat hbc (fun _ _ => rfl) mid' mQ nQ (fun sign hsg F T T2 x x1 x2 x3 => ?_) hS hcut Q
  rw [← ek]
  exact ident a c k t _ B (uncurry B) v F hp hat hbc (fun _ _ => rfl) mid' sign hsg outer T T2 x x1 x2 (x3 rfl)

theorem neckRemainder_zero (β : Phase × ℝ → Phase) (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (x : ℝ × ℝ) : neckRemainder β a Y hS (0 : NeckC2HolderJet hS α) x = 0 := by
  have e : heightJet hS (0 : NeckC2HolderJet hS α) 0 = fun _ => 0 := by
    funext q
    have := heightJet_sub hS (0 : NeckC2HolderJet hS α) 0 0 q
    rwa [sub_zero, sub_self] at this
  rw [neckRemainder, e, chartRemainder_zero]

/-- **The remainder of a full neck as a map between the spaces of def:broken.** -/
theorem full_neck_remainder_map {β : Phase × ℝ → Phase} {S a ρ C : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic false β S a α ρ C Y) (per : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) :
    ∃ R : ArticleBrokenFullNeckHeight hS.le α → ArticleBrokenFullNeckSource S α, R 0 = 0 ∧
      (∀ U, ‖U‖ ≤ ρ * a → ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values (R U) (p, (φ : AddCircle (2 * Real.pi))) = neckRemainder β a Y hS.le U (p.1, φ)) ∧
      ∀ U U', ‖U‖ ≤ ρ * a → ‖U'‖ ≤ ρ * a → ‖R U - R U'‖ ≤ 73728 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖) := by
  have z0 : ‖(0 : ArticleBrokenFullNeckHeight hS.le α)‖ ≤ ρ * a := by rw [norm_zero]; positivity
  have ex (U : ArticleBrokenFullNeckHeight hS.le α) : ∃ E : ArticleBrokenFullNeckSource S α, ‖U‖ ≤ ρ * a → ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values E (p, (φ : AddCircle (2 * Real.pi))) = neckRemainder β a Y hS.le U (p.1, φ) := by
    by_cases q : ‖U‖ ≤ ρ * a
    · obtain ⟨E, E1, -⟩ := full_neck_quadratic hα hα1 h per ha hρ hC hS U 0 q z0
      exact ⟨E, fun _ p hp φ => by rw [E1 p hp φ, neckRemainder_zero, sub_zero]⟩
    · exact ⟨0, fun q' => absurd q' q⟩
  have ext {E E' : ArticleBrokenFullNeckSource S α} (e : ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values E (p, (φ : AddCircle (2 * Real.pi))) = values E' (p, (φ : AddCircle (2 * Real.pi)))) : E = E' :=
    source_eq_of_dense ((dense_interior hS).prod dense_univ) fun x hx => by
      obtain ⟨p, θ⟩ := x
      induction θ using QuotientAddGroup.induction_on with | H φ => exact e p hx.1 φ
  choose R hR using ex
  refine ⟨R, ext fun p hp φ => ?_, hR, fun U U' hU hU' => ?_⟩
  · rw [hR 0 z0 p hp φ, neckRemainder_zero]; rfl
  · obtain ⟨E, E1, E2⟩ := full_neck_quadratic hα hα1 h per ha hρ hC hS U U' hU hU'
    have : R U - R U' = E := ext fun p hp φ => by
      change values (R U) _ - values (R U') _ = _
      rw [E1 p hp φ, hR U hU p hp φ, hR U' hU' p hp φ]
    rwa [this]

/-- **The remainder of a half neck as a map between the spaces of def:broken.** -/
theorem half_neck_remainder_map {β : Phase × ℝ → Phase} {S a ρ C : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic true β S a α ρ C Y)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) :
    ∃ R : ArticleBrokenHalfNeckHeight hS.le α → ArticleBrokenHalfNeckSource S α, R 0 = 0 ∧
      (∀ U, ‖U‖ ≤ ρ * a → ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (R U) p = neckRemainder β a Y hS.le U.val (p.1.1, p.2.1)) ∧
      ∀ U U', ‖U‖ ≤ ρ * a → ‖U'‖ ≤ ρ * a → ‖R U - R U'‖ ≤ 73728 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖) := by
  have z0 : ‖(0 : ArticleBrokenHalfNeckHeight hS.le α)‖ ≤ ρ * a := by rw [norm_zero]; positivity
  have ex (U : ArticleBrokenHalfNeckHeight hS.le α) : ∃ E : ArticleBrokenHalfNeckSource S α, ‖U‖ ≤ ρ * a → ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values E p = neckRemainder β a Y hS.le U.val (p.1.1, p.2.1) := by
    by_cases q : ‖U‖ ≤ ρ * a
    · obtain ⟨E, E1, -⟩ := half_neck_quadratic hα hα1 h ha hρ hC hS U 0 q z0
      exact ⟨E, fun _ p hp hp2 => by rw [E1 p hp hp2, show (0 : ArticleBrokenHalfNeckHeight hS.le α).val = 0 from rfl, neckRemainder_zero, sub_zero]⟩
    · exact ⟨0, fun q' => absurd q' q⟩
  have dE := (dense_interior hS).prod (dense_interior (show 0 < Real.pi / 2 by positivity))
  have ext {E E' : ArticleBrokenHalfNeckSource S α} (e : ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values E p = values E' p) : E = E' :=
    source_eq_of_dense dE fun p hp => e p hp.1 hp.2
  choose R hR using ex
  refine ⟨R, ext fun p hp hp2 => ?_, hR, fun U U' hU hU' => ?_⟩
  · rw [hR 0 z0 p hp hp2, show (0 : ArticleBrokenHalfNeckHeight hS.le α).val = 0 from rfl, neckRemainder_zero]; rfl
  · obtain ⟨E, E1, E2⟩ := half_neck_quadratic hα hα1 h ha hρ hC hS U U' hU hU'
    have : R U - R U' = E := ext fun p hp hp2 =>
      (congrArg₂ (fun x y : ℝ => x - y) (hR U hU p hp hp2) (hR U' hU' p hp hp2)).trans (E1 p hp hp2).symm
    have n := congrArg norm this
    exact n.trans_le E2


end Steklov.Realization.Nonlinear
