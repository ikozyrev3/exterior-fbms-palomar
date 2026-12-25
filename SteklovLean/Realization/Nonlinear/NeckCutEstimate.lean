module

public import SteklovLean.Realization.Analytic.NeckPiece
public import SteklovLean.Realization.Nonlinear.HeightOrderFour
public import SteklovLean.Realization.Nonlinear.NeckCutChart
public import SteklovLean.Realization.Nonlinear.TransferEstimate

@[expose] public section

/-! **The quadratic estimate on a neck near the cut**, for lem:nonlinear. Together with `forced_neck_remainder` this covers the open part of the neck `neckPiece` up to and slightly beyond the cut `|σ| = S`. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-- The two tails of the bridge, over the rings `√t` and `√t/2`. -/
def NeckTails (half : Bool) (χ : ℝ → ℝ) (R a k b c : ℝ) (B : ℝ × ℝ → ℝ) (F : ℝ → ℂ → ℝ) : Prop :=
  ∀ sign : ℝ, |sign| = 1 → IsBridgeTail half χ R a k b c sign B (F sign) ∧ IsBridgeTail half χ (R / 2) a k b c sign B (F sign)

/-- The collar of the cut on the side `sign`, inside the unit patch about `x₀`. -/
def cutRegion (half : Bool) (S sign : ℝ) (x₀ : ℝ × ℝ) : Set (ℝ × ℝ) := ball x₀ 1 ∩ {y | sign * y.1 ∈ Ioo (S - 37 / 32) (S + 5 / 32)} ∩ {y | half = true → |y.2| < Real.pi / 2}

theorem cutRegion_open (half : Bool) (S sign : ℝ) (x₀ : ℝ × ℝ) : IsOpen (cutRegion half S sign x₀) ∧ Convex ℝ (cutRegion half S sign x₀) := by
  have o1 : IsOpen {y : ℝ × ℝ | sign * y.1 ∈ Ioo (S - 37 / 32) (S + 5 / 32)} := isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ × ℝ => sign * y.1)
  have c1 : Convex ℝ {y : ℝ × ℝ | sign * y.1 ∈ Ioo (S - 37 / 32) (S + 5 / 32)} := (convex_Ioo _ _).linear_preimage (sign • LinearMap.fst ℝ ℝ ℝ)
  have h2 : IsOpen {y : ℝ × ℝ | half = true → |y.2| < Real.pi / 2} ∧ Convex ℝ {y : ℝ × ℝ | half = true → |y.2| < Real.pi / 2} := by
    cases half
    · have e : {y : ℝ × ℝ | false = true → |y.2| < Real.pi / 2} = univ := eq_univ_of_forall fun y h => absurd h (by decide)
      rw [e]; exact ⟨isOpen_univ, convex_univ⟩
    · have e : {y : ℝ × ℝ | true = true → |y.2| < Real.pi / 2} = {y | y.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := Set.ext fun y => ⟨fun h => abs_lt.mp (h rfl), fun h _ => abs_lt.mpr h⟩
      rw [e]; exact ⟨isOpen_Ioo.preimage continuous_snd, (convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)⟩
  exact ⟨(isOpen_ball.inter o1).inter h2.1, ((convex_ball _ _).inter c1).inter h2.2⟩

/-- **The quadratic estimate on a neck near the cut**: `(C/r) (|w| + |w'|) |w - w'|` for `|w|, |w'| ≤ ρ r`, `r = a cosh σ₀`, on patches of radius `1/2` with `S - 9/8 < |σ| < S + 1/8`. The surface is the actual
neck `neckPiece`, with the interpolation to the plateau; `ρ` and `C` do not depend on `t`, on the neck, the patch and the placement. -/
theorem neck_cut_remainder {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ R₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (hR₀ : 0 ≤ R₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) {η₀ : ℝ} {V : Set (ExteriorAmbient × ExteriorAmbient)}
    {β : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ExteriorAmbient} (fl : auxiliaryFlow η₀ V β)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η₀)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (articleSectionTwoAuxiliaryAmbientOmega x)⁻¹ • n) ∈ V) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t → ∀ F : ℝ → ℂ → ℝ, NeckTails half χ (Real.sqrt t) a k b c B F →
        let X := fun sign => physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) (F sign) (fun x => pull B x + sign * v x)
        ∀ (sign : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |sign| = 1 → |x₀.2| ≤ 4 → IsOpen D → Convex ℝ D → D ⊆ ball x₀ (1 / 2) →
          (∀ x ∈ D, S - 9 / 8 < sign * x.1 ∧ sign * x.1 < S + 1 / 8 ∧ (half = true → |x.2| < Real.pi / 2)) →
          ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), ‖P + Q (bridgeCentre half)‖ ≤ R₀ →
          let r := a * Real.cosh x₀.1
          let Y := fun x => P + Q (neckPiece half χ ψ S a k b c B X x)
          (∀ x ∈ D, 1 ≤ ‖Y x‖) → ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
            m ≤ ρ * r → m' ≤ ρ * r → VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
            HB D (hd α) (C / r * ((m + m') * e)) fun p => Nonlinear.chartRemainder β Y r w p - Nonlinear.chartRemainder β Y r w' p := by
  have K0 : 0 < K := by linarith
  obtain ⟨C₀, hC₀, height⟩ := blend_height_four hc he hs hn hm hK hr₀ half ha ha1
  obtain ⟨ε₁, C₁, hε₁, hC₁, close⟩ := graph_close_four half hC₀
  obtain ⟨ε₂, M', c₀, hε₂, hM', hc0, near⟩ := near_cat_chartBounds ha.le ha1.le hC₁ hR₀
  obtain ⟨ε₃, C₃, hε₃, hC₃, ends⟩ := neck_end hc he hs hm hψ h0 h1 hM half (α := α) K0 hr₀ K0
  obtain ⟨ε₄, C₄, hε₄, hC₄, turn⟩ := bridge_turn hc he hs hm half (α := α) K0 hr₀ K0
  have sub : unitPhases (M' + ε₂ * M') ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ, C, hρ, hC, est⟩ := exists_transfer_estimate fl hβ (r₀ := ε₂) (N := 4) (d := 1 / 2) (L := 2) hM' hc0 hM' (by norm_num) (by norm_num) (by norm_num) sub
  refine ⟨ρ, C, hρ, hC, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [height, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min (min (min (ε₁ / 16) (ε₂ / 16)) (min (ε₃ / 16) (ε₄ / 16)))
    (min (min (1 / (512 * (C₃ + 1))) (1 / (512 * (C₄ + 1)))) (1 / (40 * K))) by positivity))] with t height ht small
  intro a b c k s η S B v hp hat hbc mid mQ nQ hS hcut F tails X sign x₀ D hsg hx₀ hD hDc hDb hDR P Q hP r Y ext w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun p hp => absurd hp (notMem_empty p), fun p hp => absurd hp (notMem_empty p)⟩
  change 0 < t at ht
  simp only [lt_min_iff] at small
  obtain ⟨⟨⟨s1, s2⟩, s3, s4⟩, ⟨s5, s6⟩, s7⟩ := small
  have R2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  generalize hRe : Real.sqrt t = R at *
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
  have sg {u : ℝ} (h : 0 < sign * u) : |u| = sign * u := by rw [← abs_of_pos h, abs_mul, hsg, one_mul]
  have nr {y : ℝ × ℝ} (h : y ∈ D) : |y.1 - x₀.1| ≤ 1 / 2 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt (hDb h))
  -- the scale of the patch
  have r0 : 0 < r := mul_pos hp (Real.cosh_pos _)
  have rR : r ≤ 12 * R := by
    have g := hDR y₀ hy₀
    have h4 := (end_range hS cS y₀.1).2.2.1 (by rw [sg (by linarith [g.1])]; linarith [g.2.1])
    have h5 := mul_le_mul_of_nonneg_left (cosh_near (s := x₀.1) (t := y₀.1) (by rw [abs_sub_comm]; linarith [nr hy₀])) hp.le
    have h6 := mul_lt_mul_of_pos_left h4 hp
    change a * Real.cosh x₀.1 ≤ _
    linarith
  have x2 : 2 ≤ |x₀.1| := by
    have g := hDR y₀ hy₀
    have := abs_sub_abs_le_abs_sub y₀.1 x₀.1
    rw [sg (by linarith [g.1])] at this
    linarith [nr hy₀, g.1]
  let W : ℝ × ℝ → ℝ × ℝ := endShift half χ ψ S a k b c
  obtain ⟨bE, pE⟩ := ends B k s η a b c S mid hp hbc x₀ x2 hx₀ (show r ≤ ε₃ by linarith)
  obtain ⟨bT, pT⟩ := turn B k s η a b c mid hp hbc x₀ x2 hx₀ (show r ≤ ε₄ by linarith)
  have Db1 : D ⊆ ball x₀ 1 := hDb.trans (ball_subset_ball (by norm_num))
  have C3r : C₃ * r ≤ 1 / 32 := by nlinarith
  have C4r : C₄ * r ≤ 1 / 32 := by nlinarith
  have szE (y) (hy : y ∈ ball x₀ 1) : |(W y).1| ≤ 1 / 32 := by
    have h := bE.bound 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero] at h
    exact ((norm_fst_le _).trans h).trans C3r
  have szT (y) (hy : y ∈ ball x₀ 1) : |neckTurn half χ a k b c y| ≤ 1 / 32 := by
    have h := bT.bound 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero] at h
    exact ((norm_fst_le ((neckTurn half χ a k b c y, 0) : ℝ × ℝ)).trans h).trans C4r
  have sgn {u : ℝ} (h : |u| ≤ 1 / 32) : |sign * u| ≤ 1 / 32 := by rw [abs_mul, hsg, one_mul]; exact h
  -- the collar in the graph coordinates
  let D' := cutRegion half S sign x₀
  obtain ⟨oD', cD'⟩ := cutRegion_open half S sign x₀
  have D'b : D' ⊆ ball x₀ 1 := fun y hy => hy.1.1
  have mE (y) (hy : y ∈ D) : y + W y ∈ D' := by
    have f2 : (y + W y).2 = y.2 := add_zero y.2
    have g := hDR y hy
    have p1 := abs_le.mp (sgn (szE y (Db1 hy)))
    have p2 : sign * (y + W y).1 = sign * y.1 + sign * (W y).1 := by rw [Prod.fst_add, mul_add]
    refine ⟨⟨?_, by change S - 37 / 32 < _; rw [p2]; linarith [g.1], by rw [p2]; linarith [g.2.1]⟩, fun hh => by rw [f2]; exact g.2.2 hh⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, ?_⟩
    · rw [show (y + W y).1 - x₀.1 = (y.1 - x₀.1) + (W y).1 by rw [Prod.fst_add]; ring]
      exact (abs_add_le _ _).trans_lt (by linarith [nr hy, szE y (Db1 hy)])
    · rw [f2, ← Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) (Db1 hy)
  have ring (y) (hy : y ∈ D') : R / 2 < a * Real.cosh y.1 ∧ a * Real.cosh y.1 < 3 * R ∧ 0 < sign * y.1 := by
    have g : S - 37 / 32 < sign * y.1 ∧ sign * y.1 < S + 5 / 32 := hy.1.2
    have pos : 0 < sign * y.1 := by linarith [g.1]
    obtain ⟨-, r2, r3, -⟩ := end_range hS cS y.1
    rw [sg pos] at r2 r3
    have r2 := mul_lt_mul_of_pos_left (r2 g.1.le) hp
    have r3 := mul_lt_mul_of_pos_left (r3 g.2.le) hp
    exact ⟨by linarith, by linarith, pos⟩
  -- four derivatives of the height
  obtain ⟨T1, T2⟩ := tails sign hsg
  obtain ⟨F', t1, t2, hh⟩ := height a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  have hh := hh x₀ D' hx₀ oD' D'b rR fun y hy => ⟨(ring y hy).1, by linarith [(ring y hy).2.1], (ring y hy).2.2, hy.2⟩
  have hX : C4Bound D' (C₀ * r ^ 2) fun x => X sign (ringC a x) - a * x.1 := by
    refine hh.congr oD' fun y hy => ?_
    obtain ⟨q1, q2, q3⟩ := ring y hy
    have re0 : half = true → 0 ≤ (ringC a y).re := fun hh => by
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hy.2 hh))
      exact (mul_pos hp (mul_pos (Real.cosh_pos _) this)).le
    have mem {R' : ℝ} (h1 : R' ≤ a * Real.cosh y.1) (h2 : a * Real.cosh y.1 ≤ 4 * R') : ringC a y ∈ matchingRing half R' := by
      have h : ringC a y ∈ closedAnnulus R' (4 * R') := ⟨by rwa [norm_ringC hp], by rwa [norm_ringC hp]⟩
      cases half
      · exact h
      · exact ⟨h, re0 rfl⟩
    have eF : F sign (ringC a y) = F' (ringC a y) := by
      rcases le_total (a * Real.cosh y.1) (2 * R) with q | q
      · exact T2.eqOn t2 (mem q1.le (by linarith))
      · exact T1.eqOn t1 (mem (by linarith) (by linarith))
    simp only [X, physicalPregluingBlend, hRe, eF]
  have cl := close a x₀ D' _ oD' D'b hp hx₀ (show r ≤ ε₁ by linarith) hX
  rw [← ringSurface_eq] at cl
  -- the neck is the graph in the shifted coordinates
  have key (y) (hy : y ∈ D) : neckPiece half χ ψ S a k b c B X y = ringSurface half a (X sign) (y + W y) := by
    have g := hDR y hy
    have pos : 0 < sign * y.1 := by linarith [g.1]
    by_cases q1 : |y.1| ≤ S - 1
    · simp only [neckPiece, ite_eq_left q1]
      have yb := Db1 hy
      obtain ⟨-, -, e3, -⟩ := pT y yb
      have p1 := abs_le.mp (sgn (szT y yb))
      have p2 : sign * (y.1 + neckTurn half χ a k b c y) = sign * y.1 + sign * neckTurn half χ a k b c y := mul_add _ _ _
      have p3 := sg (u := y.1 + neckTurn half χ a k b c y) (by rw [p2]; linarith [g.1])
      rw [sg pos] at q1
      obtain ⟨-, r2, -, r4⟩ := end_range hS cS (y.1 + neckTurn half χ a k b c y)
      rw [p3, p2] at r2 r4
      have r2 := mul_lt_mul_of_pos_left (r2 (by linarith [g.1])) hp
      have r4 := mul_le_mul_of_nonneg_left (r4 (by linarith)) hp.le
      rw [← e3] at r2 r4
      have nr : ‖horizontal (preBridge half χ a k b c B y)‖ ≤ R := by
        rw [horizontal_bridge]
        have e : (⟨neckRadius half χ a k b c y * Real.cos y.2, neckRadius half χ a k b c y * Real.sin y.2⟩ : ℂ) = ringC a (y + (neckTurn half χ a k b c y, 0)) := by
          rw [e3]; apply Complex.ext <;> simp [ringC, mul_assoc]
        rw [e, norm_ringC hp]
        change a * Real.cosh (y.1 + neckTurn half χ a k b c y) ≤ R
        rw [← e3]; linarith
      refine ((pE y yb).2.1 (X sign) ?_ (by rw [sg pos]; exact q1)).symm
      rw [tail_graph T2 (half_pos hR) (by linarith) (by linarith) pos.le g.2.2]
      have w1 : physicalPregluingWeight R (2 * R) (horizontal (preBridge half χ a k b c B y)) = 1 := by
        refine articlePregluingRadialWeight_eq_one_of_radiusSq_le hR.le (by linarith) _ ?_
        have (x : ℂ) : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [articlePregluingRadiusSq, sq]
        rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) nr 2
      simp only [X, physicalPregluingBlend, hRe, w1]; ring
    · have sy : (SignType.sign y.1 : ℝ) = sign := by
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsg with h | h
        · rw [h] at pos ⊢; rw [sign_pos (by linarith)]; simp
        · rw [h] at pos ⊢; rw [sign_neg (by linarith)]; simp
      simp only [neckPiece, ite_eq_right q1, sy, W]
  -- the bounds of the chart on the image and of the change of coordinates
  let E : Set (ℝ × ℝ) := (fun y => y + W y) '' D
  have ED' : E ⊆ D' := by rintro _ ⟨y, hy, rfl⟩; exact mE y hy
  obtain ⟨cb, eX⟩ := near a x₀ (ringSurface half a (X sign)) (bridgeCentre half) D' E hp hx₀ (show r ≤ ε₂ by linarith) oD' cD' D'b ED' cl.smooth cl.bound P Q hP (by
    rintro _ ⟨y, hy, rfl⟩
    have := ext y hy
    simp only [Y, key y hy] at this
    exact this)
  have bW : C3Bound D (1 / 8) W := ⟨bE.smooth.mono Db1, fun j hj y hy => (bE.bound j hj y (Db1 hy)).trans (C3r.trans (by norm_num))⟩
  obtain ⟨g1, g2, g3, g4⟩ := shift_bounds ha.le ha1.le hD hDc Db1 bW
  have back (y : ℝ × ℝ) : y + W y - x₀ + x₀ = y + W y := sub_add_cancel _ _
  have fin := est D {z | z + x₀ ∈ E} (hd α) (hd α) r _ _ (fun y => y + W y - x₀) (hd_nonneg α) (hd_nonneg α) r0 (show r ≤ ε₂ by linarith) (cb.translate x₀)
    (fun y hy => by change y + W y - x₀ + x₀ ∈ E; rw [back]; exact ⟨y, hy, rfl⟩) g4 g1 g2 g3 w w' m m' e hw hw' hm0 hm0' he0 hmρ hmρ' jw jw' jd
  refine fin.congr fun p hp' => ?_
  have ger : Y =ᶠ[𝓝 p] fun q => P + Q (bridgeCentre half) + r • Q (r⁻¹ • (ringSurface half a (X sign) (q + W q - x₀ + x₀) - bridgeCentre half)) := by
    filter_upwards [hD.mem_nhds hp'] with q hq
    rw [← eX, back]
    simp only [Y, key q hq]
  rw [chartRemainder_congr_chart ger, chartRemainder_congr_chart ger]


end Steklov.Realization.Nonlinear
