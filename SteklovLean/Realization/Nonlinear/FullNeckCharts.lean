module

public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Nonlinear.EdgeChart

@[expose] public section

/-! **lem:nonlinear, first assertion: the full necks are charts of the surface.** `full_neck_mem`: the full neck over `|σ| ≤ S` is contained in the full bridge of the surface. `matched_full_edgeChart`: the full necks of the doublings
with `γ, b ≥ 1`, at their places, are charts of every surface that contains the full bridges. They lie strictly outside the ball, so the condition at the sphere is empty for them. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The full neck over a little more than one period. -/
def fullBox (S : ℝ) : Set (ℝ × ℝ) := {x | |x.1| ≤ S ∧ |x.2| ≤ 4}

theorem fullBox_convex (S : ℝ) : Convex ℝ (fullBox S) := by
  have e : fullBox S = Icc (-S) S ×ˢ Icc (-4) 4 := by ext x; simp only [fullBox, mem_setOf_eq, abs_le, mem_prod, mem_Icc]
  rw [e]; exact (convex_Icc _ _).prod (convex_Icc _ _)


/-- **The full neck is contained in the full bridge.** -/
theorem full_neck_mem {T : FullBridge} {ρ S : ℝ} (hv : T.valid ρ) (tl : T.tailed ρ) (hρ : 0 < ρ) (hS : 4 ≤ S) (hcut : T.a * Real.cosh S = 5 / 2 * ρ) (ha : T.a * 16 ≤ ρ) (ψ : ℝ → ℝ) {x : ℝ × ℝ}
    (ring : S - 1 < |x.1| → ρ / 2 ≤ ‖ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x)‖ ∧ ‖ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x)‖ ≤ 3 * ρ) :
    neckPiece false T.χ ψ S T.a T.k T.b T.c (uncurry T.B) (fun sign z => T.f sign (z.re, z.im)) x ∈ T.patch ρ := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _⟩ := id hv
  unfold neckPiece
  split_ifs with q
  · have r : fullRadius T.χ T.a T.k T.b T.c (x.1, (x.2 : Real.Angle)) ≤ ρ := by
      rw [fullRadius_coe]
      have dev := (abs_le.mp (full_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 x.2)).2
      have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
      nlinarith
    rw [← T.core_eq]
    exact .inl (.inl ⟨⟨_, r⟩, rfl⟩)
  · obtain ⟨r1, r2⟩ := ring (not_le.mp q)
    set z := ringC T.a (x + endShift false T.χ ψ S T.a T.k T.b T.c x) with hz
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; exact q (by linarith)
    have sg : |((SignType.sign x.1 : SignType) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne x0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    have fr : flatRadius (z.re, z.im) = ‖z‖ := by
      unfold flatRadius articlePregluingRadiusSq
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      change z.re ^ 2 + z.im ^ 2 = _
      ring
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have m := (full_collar_graph hv tl sg).2.1 (z.re, z.im) ⟨by rw [fr]; nlinarith, by rw [fr]; linarith⟩
    have g : ringSurface false T.a (fun w => T.f (SignType.sign x.1) (w.re, w.im)) (x + endShift false T.χ ψ S T.a T.k T.b T.c x) = flatGraph (T.f (SignType.sign x.1)) (z.re, z.im) := by
      refine (graphPoint_ext ?_ ?_ ?_).symm <;> simp [BridgeCurvature.vec, hz, ringSurface]
    change ringSurface false T.a (fun w => T.f (SignType.sign x.1) (w.re, w.im)) (x + endShift false T.χ ψ S T.a T.k T.b T.c x) ∈ _
    rw [g]
    exact m

/-- **The full necks are charts of every surface that contains the placed full bridge**, when this lies strictly outside the ball. -/
theorem full_neck_edgeChart {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (T : FullBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), T.χ = χ → T.valid (Real.sqrt t) → T.tailed (Real.sqrt t) →
      T.a ≤ K * t → |T.b| + |T.c| ≤ K * T.a → EqOn (uncurry T.B) B' (closedBall 0 (4 * Real.sqrt t)) → MiddleGraph false α K r₀ T.k s η B' →
      MemScaledHolder (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail T.a ‖x‖ + sphericalTail false T.a x + (T.b * x.re + T.c * x.im))) →
      scaledHolderNorm (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail T.a ‖x‖ + sphericalTail false T.a x + (T.b * x.re + T.c * x.im))) ≤ K * (T.a * |Real.log t| ^ 2 * t) →
      (∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail false χ (Real.sqrt t) T.a T.k T.b T.c sign B' F → IsBridgeTail false χ (Real.sqrt t / 2) T.a T.k T.b T.c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (false = true → 0 < x.re) →
          T.f sign (x.re, x.im) = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) →
      0 < S → T.a * Real.cosh S = 5 / 2 * Real.sqrt t → ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient),
      (∀ X ∈ T.patch (Real.sqrt t), P + Q X ∈ N ∧ 1 < ‖P + Q X‖) → ∀ x ∈ fullBox S,
        EdgeChart N (fullBox S) (0, 1) (T.a * Real.cosh x.1 / 2) (fun y => P + Q (neckPiece false χ ψ S T.a T.k T.b T.c (uncurry T.B) (fun sign z => T.f sign (z.re, z.im)) y)) x := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ false ha ha1
  filter_upwards [close, neck_ring_size hc he hs hm hψ h0 h1 hM false (α := α) hK hr₀, self_mem_nhdsWithin,
    sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / (5 * (C₁ + 1)) by positivity))] with t close size ht small
  intro T s η S B' v hχ hv tl hat hbc eB mid mQ nQ hI hS hcut P Q N hN x hx
  subst hχ
  change 0 < t at ht
  rw [lt_div_iff₀ (by positivity)] at small
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : 0 < T.a := hv.2.1.1
  obtain ⟨S4, a16, ring⟩ := size T.a T.b T.c T.k s η S B' hp hat hbc mid hS hcut
  let Y := neckPiece false T.χ ψ S T.a T.k T.b T.c (uncurry T.B) (fun sign z => T.f sign (z.re, z.im))
  have mem (y : ℝ × ℝ) (hy : y ∈ fullBox S) : Y y ∈ T.patch (Real.sqrt t) := full_neck_mem hv tl hR S4 hcut a16 ψ fun q => ring y hy.1 hy.2 q
  obtain ⟨F, tail, bd⟩ := close T.a T.b T.c T.k s η S B' v hp hat hbc mid mQ nQ hS hcut
  let U : Set (ℝ × ℝ) := ball x 1 ∩ {y | |y.1| < S + 1 / 8}
  have oU : IsOpen U := isOpen_ball.inter (isOpen_lt (f := fun y : ℝ × ℝ => |y.1|) (by fun_prop) continuous_const)
  have xU : x ∈ U := ⟨mem_ball_self one_pos, by change |x.1| < _; linarith [hx.1]⟩
  obtain ⟨b1, b2⟩ := bd x U hx.2 oU inter_subset_left fun y hy => ⟨hy.2, fun h => absurd h (by decide)⟩
  have eq (y : ℝ × ℝ) (hy : y ∈ U) := neckPiece_actual_eq (I := fun sign z => T.f sign (z.re, z.im)) (ψ := ψ) hp hS (by linarith) hcut ht eB tail hI (fun h => absurd h (by decide)) (b2 y hy)
  have b1' := b1.congr oU (g := fun y => (T.a * Real.cosh x.1)⁻¹ • (Y y - (bridgeCentre false + T.a • cat y.1 y.2))) fun y hy => by simp only [Y]; rw [eq y hy]
  have r0 : 0 < T.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
  have sY : ContDiffAt ℝ 2 Y x := by
    have sm := b1'.smooth.contDiffAt (oU.mem_nhds xU)
    have sW : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => cat y.1 y.2) x := cat_smooth.contDiffAt.of_le (by simp)
    have := (sm.const_smul (T.a * Real.cosh x.1)).add (contDiffAt_const (c := bridgeCentre false) |>.add (sW.const_smul T.a))
    refine (this.of_le (by norm_num)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [smul_smul]
    rw [mul_inv_cancel₀ r0.ne', one_smul]
    exact (sub_add_cancel _ _).symm
  have low := immersion_bound hp oU (subset_closure xU) sY (.of_forall fun _ _ => rfl) (bridgeCentre false) b1' (by
    have sc : T.a * Real.cosh x.1 ≤ 5 / 2 * Real.sqrt t := by
      rw [← hcut]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; exact hx.1)) hp.le
    calc C₁ * (T.a * Real.cosh x.1) ≤ C₁ * (5 / 2 * Real.sqrt t) := mul_le_mul_of_nonneg_left sc hC₁
      _ ≤ 1 / 2 := by nlinarith)
  have dY : HasFDerivAt (fun y => P + Q (Y y)) (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ Y x)) x :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (sY.differentiableAt (by norm_num)).hasFDerivAt).const_add P
  refine ⟨hx, ?_, fun y => P + Q (Y y), contDiffAt_const.add (Q.toContinuousLinearEquiv.contDiff.contDiffAt.comp x sY), EventuallyEq.rfl, fun w => ?_, fun n => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hN _ (mem y hy)).1
  · rw [dY.fderiv]
    change _ ≤ ‖Q (fderiv ℝ Y x w)‖
    rw [Q.norm_map]; exact (low w).1
  · exact absurd n (hN _ (mem x hx)).2.ne'

/-- **The full necks of the doublings with `γ, b ≥ 1`.** -/
theorem matched_full_edgeChart (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K : ℝ} (hK0 : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d), h.ordered → ∀ (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap →
        ∀ S : ℝ, 0 < S → τ * A.fullWeight i * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ N : Set ExteriorAmbient, range (h.cylinder hu hu1 i B gap χ) ⊆ N → ∀ x ∈ fullBox S,
          EdgeChart N (fullBox S) (0, 1) (τ * A.fullWeight i * Real.cosh x.1 / 2) (fun y => fullPlace hu hu1 (A.fullPole i).val (doublingFullNeck hu hu1 h χ ψ S i B gap y)) x := by
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  let N₀ := max 1 (max K₁ K)
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n1 : K₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n2' : K ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  have bf := full_neck_edgeChart hc he hs hn hm hψ h0 h1 hM hN hr₁ ha ha1
  have idf := full_interpolant_eq hc he hs hn hm (α := α) hN hr₁
  obtain ⟨_, _, _, _, _, _, rings⟩ := matched_full_rings γ b hc he hs hn hm hK0 ha ha1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_, _, _, rfl, _, _, _, pole⟩ := forceBall_boundaryWaist_log_scale γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [full, win, matched_centres γ b, waist_eventually gp (bf.and idf), waist_eventually gp (root_log_small he₁), rings,
    matched_fullShellControl γ b (by norm_num : (0 : ℝ) < 1 / 2), pole, criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (full_cylinders_far (U := ZMod γ) (V := ZMod b) K hK0), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen bf small rings ctl pole hhi cyl hd hd1 F hF z hz A τ hu hu1 h ho i B gap hdata S hS hcut N' hN' x hx
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF z hz
  obtain ⟨z₃, h₃, _, ctl⟩ := ctl F hF
  obtain ⟨z₄, h₄, _, _, _, hhigh, _⟩ := pole F hF
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  subst z₃ z₄
  have sm := (small _ hv).1
  obtain ⟨⟨V, _⟩, eP⟩ := rings F hF z hz hu hu1 h ho i B gap hdata
  have far := cyl _ hv hd hd1 hhi ctl hu hu1 h ho i α B gap hdata (hhigh i) χ hc he hs hn hm
  obtain ⟨B', k', eB, mid, _⟩ := full τ ht sm A hp (cen F hF z hz) hsep K i B gap hdata
  obtain ⟨hp', haτ, hβ', _, _, _, _, _, _, hgap, _⟩ := hdata
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient (curry B) = k' := traceFree_eq (B := curry B) (by positivity) eB mid
  obtain ⟨mQ, nQ⟩ := full_gap_ring ht (by linarith : 0 ≤ N₀) hp' ha ha1 (Jets.fullGapEstimate_mono n2' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc := hβ'.trans (mul_le_mul_of_nonneg_right n2 hp'.le)
  have mid' := middleGraph_mono n1 mid
  rw [← ek] at mid'
  exact (bf _ hv).1 (fullModel h hu hu1 i B gap χ) 0 _ S B' (pull gap) rfl V (full_model_tailed h hu hu1 i B gap χ V) hat hbc eB mid' mQ nQ
    (fun sign hsg F T T2 x x1 x2 _ => (bf _ hv).2 _ _ _ _ 0 _ B gap B' F hp' hat hbc eB mid' sign hsg (h.outer hu hu1 i) T T2 x x1 x2) hS hcut
    (centrePoint A (.inl i)) (fullAxesAt A hu hu1 i) N' (fun X hX => by
      have m : centrePoint A (.inl i) + fullAxesAt A hu hu1 i X ∈ range (h.cylinder hu hu1 i B gap χ) := by rw [eP]; exact mem_image_of_mem _ hX
      refine ⟨hN' m, ?_⟩
      obtain ⟨q, hq⟩ := m
      rw [← hq]
      linarith [far q]) x hx


end Steklov.Realization.Nonlinear
