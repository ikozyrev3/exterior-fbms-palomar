module

public import SteklovLean.Realization.Assembly.DoublingFamily
public import SteklovLean.Realization.Assembly.FullCutGraphs
public import SteklovLean.Realization.Assembly.FullCutNormal
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts
public import SteklovLean.Realization.Nonlinear.MinimalHalfCut

@[expose] public section

/-! **The cuts of the doublings with `γ, b ≥ 1`.** For every small `d`, every force `‖F‖ ≤ d²` and every member of the common family, the ends of the full necks satisfy `IsFullCut`, the ends of the half necks satisfy `IsHalfCut`, and the charts of the necks have
the lower bound `m R` at the cuts. `m` does not depend on the surface. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_6cebd920_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Closed boxes have unique derivatives. -/
theorem box_unique {S B : ℝ} (hS : 0 < S) (hB : 0 < B) : UniqueDiffOn ℝ {x : ℝ × ℝ | |x.1| ≤ S ∧ |x.2| ≤ B} := by
  have e : {x : ℝ × ℝ | |x.1| ≤ S ∧ |x.2| ≤ B} = Icc (-S) S ×ˢ Icc (-B) B := by ext x; simp only [mem_setOf_eq, mem_prod, mem_Icc, abs_le]
  rw [e]
  exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))

/-- The closeness of a collar chart is not negative. -/
theorem chartPiece_nonneg {ε a c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (h : ChartPiece (1 / 20) ε a c t θ l R O Z) (c0 : 0 < c) (c1 : c < 1) (hl : 0 < l) (hR : 0 < R) (ha : a ≤ t) : 0 ≤ ε := by
  have sz {v : ℝ × ℝ} (hv : v ∈ ball (0 : ℝ × ℝ) 1) : ‖(1 / 20 * R) • Jets.planeC v‖ < 1 / 10 * R := by
    have hv' : ‖v‖ < 1 := by simpa using hv
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have a3 : ‖Jets.planeC v‖ ≤ |v.1| + |v.2| := by simpa [Jets.planeC_apply] using Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have nR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have cc := (h.patches 1 (1 / 20 * R) (R : ℂ) (ball 0 (1 / 2)) (by norm_num) le_rfl le_rfl (by linarith) (by
      have : 0 ≤ (R : ℂ).re / l := div_nonneg (by simpa using hR.le) hl.le
      linarith) isOpen_ball (convex_ball _ _) subset_rfl (fun v hv => by
      have b := sz (ball_subset_ball (by norm_num) hv)
      have c := (abs_le.mp (Complex.abs_re_le_norm ((1 / 20 * R) • Jets.planeC v))).1
      have : 0 < ((R : ℂ) + (1 / 20 * R) • Jets.planeC v).re / l := div_pos (by rw [Complex.add_re, Complex.ofReal_re]; linarith) hl
      linarith) fun v hv => by
      have b := sz hv
      have c1 := norm_sub_le_norm_add (R : ℂ) ((1 / 20 * R) • Jets.planeC v)
      have c2 := norm_add_le (R : ℂ) ((1 / 20 * R) • Jets.planeC v)
      rw [nR] at c1 c2
      constructor <;> linarith).2.2.1
  have b := (norm_nonneg _).trans (cc.bound 0 (by norm_num) 0 (mem_ball_self (by norm_num)))
  exact nonneg_of_mul_nonneg_left b (mul_pos (annulusRadius_pos c0 c1 _) (by positivity))

/-- **The cuts of the doublings of the family.** -/
theorem doubling_cuts (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) (CZ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ e₀ R₀ : ℝ, 0 < e₀ → 0 < R₀ → ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      (∀ e, neckDNThreshold ≤ q.len (.inl e)) → (∀ e, neckDNThreshold ≤ q.len (.inr e)) →
      ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
        (∀ r j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign r) CZ (ZF r j)) →
        (∀ r j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign r) CZ (ZH r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
          (doublingOuter d τ X.A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))) →
        ∀ κ₀ g₀, let T : Bool → ReferenceSheet := fun r => (matchedSheets hd hd1 F X.z r).toSheet (κ₀ r) (g₀ r)
          (∀ r j, sheetHole q.R (T r).tF j < κ₀ r j) → (∀ r j, κ₀ r j ≤ 1) →
          let G := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ₀ g₀
          (∀ (j : Fin γ) (r : Bool), 3 ≤ ‖G.pF j‖ ∧ IsFullCut (T r) X.hu X.hu1 (fun x => G.pF j + G.qF j (G.YF j x)) (G.X r) (ZF r j) j (G.aF j) (q.len (.inl j)) (endSign r) q.R e₀ R₀ ∧
            ∀ φ : ℝ, |φ| ≤ 4 → DifferentiableAt ℝ (fun x => G.pF j + G.qF j (G.YF j x)) (endSign r * q.len (.inl j), φ) → ∀ v, m * q.R * ‖v‖ ≤ ‖fderiv ℝ (fun x => G.pF j + G.qF j (G.YF j x)) (endSign r * q.len (.inl j), φ) v‖) ∧
          ∀ (j : Fin b) (r : Bool), IsHalfCut (T r) (fun x => 0 + G.qH j (G.YH j x)) (G.X r) (ZH r j) j (X.A.boundaryAngle (residue b j)) (G.aH j) (q.len (.inr j)) (endSign r) q.R e₀ R₀ ∧
            ∀ φ : ℝ, |φ| < Real.pi / 2 → DifferentiableAt ℝ (fun x => 0 + G.qH j (G.YH j x)) (endSign r * q.len (.inr j), φ) → ∀ v, m * q.R * ‖v‖ ≤ ‖fderiv ℝ (fun x => 0 + G.qH j (G.YH j x)) (endSign r * q.len (.inr j), φ) v‖ := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr, hKf, hKh, -, -⟩ := hP
  obtain ⟨m, hm0, charts⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM hα hα1 (CZ := CZ) hKf hKh hr
  obtain ⟨ε₁, hε₁, seam⟩ := (matched_doublingFamily γ b).seam
  refine ⟨m, hm0, fun e₀ R₀ he₀ hR₀ => ?_⟩
  filter_upwards [charts, seam, (matched_doublingFamily γ b).centres, (matched_doublingFamily γ b).above, full_centres_far 1, reference_weights γ b, eventually_marks γ b, eventually_matched_centres γ b,
    (matched_doublingFamily γ b).waist, waist_power gp (show 0 < min (min (ε₁ / 15) (1 / 100)) (min (R₀ * (2 / 5)) (1 / (4 * (|CZ| + 1)))) by positivity) 0 0, waist_power gp (show 0 < e₀ / (|CZ| + 1) by positivity) 1 10]
    with d charts seam near above far wts marks cen neg small small' hd hd1 F hF X hX τ q lF lH ZF ZH yF yH pieces κ₀ g₀ T hκ hκ1 G
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩, -, top⟩ := hX
  have fam : matchedFamily γ b d X.A (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩
  have hc := X.hu
  have hc1 := X.hu1
  have c2 : 1 / 2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
  have c3 : realizationCriticalParameter d ≤ 3 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hv := neg _ _ fam
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have sm := small _ hv
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have s1 := (sm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have s2 := (sm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have s3 := (sm.trans (min_le_right _ _)).trans (min_le_left _ _)
  have s4 := (sm.trans (min_le_right _ _)).trans (min_le_right _ _)
  have eR : q.R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < q.R := by rw [eR]; positivity
  have C0 : CZ ≤ |CZ| + 1 := by linarith [le_abs_self CZ]
  have hCτ : CZ * τ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at s4
    have h1 : τ ≤ Real.sqrt τ := by nlinarith
    calc CZ * τ ≤ (|CZ| + 1) * Real.sqrt τ := mul_le_mul C0 h1 ht.le (by positivity)
      _ ≤ 1 / 4 := by linarith
  let ε := CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)
  have hε : ε ≤ e₀ := by
    have sm1 := small' _ hv
    simp only [pow_one] at sm1
    change Real.sqrt τ * ((d⁻¹ + |Real.log τ|) * d⁻¹ ^ 10) ≤ _ at sm1
    have di : 0 < d⁻¹ := inv_pos.mpr hd
    have x0 : 0 ≤ Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 := by positivity
    have x1 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10 ≤ e₀ / (|CZ| + 1) := by
      refine le_trans ?_ sm1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hs.le
    rw [le_div_iff₀ (by positivity)] at x1
    have := mul_le_mul_of_nonneg_right C0 x0
    change CZ * _ ≤ _
    linarith
  have hcen := cen hd F hF X.z hz
  have mk := marks hd F hF X.z hz _ _ _ hcen
  obtain ⟨wF, wH⟩ := wts F hF X.z hz
  have hcoshF (j : Fin γ) : τ * X.A.fullWeight (residue γ j) * Real.cosh (q.len (.inl j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inl j) = _ := normalizedData_len hd F X.z hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s2, hs])
  have hcoshH (j : Fin b) : τ * X.A.boundaryWeight (residue b j) * Real.cosh (q.len (.inr j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inr j) = _ := normalizedData_len hd F X.z hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s2, hs])
  have ab := annulusRadius_boundary hc hc1
  have far' (i : ZMod γ) : 12 ≤ annulusRadius (realizationCriticalParameter d) ((X.A.fullPole i).1.1 : ℝ) := far _ (near _ _ fam i)
  have low (k : Fin γ ⊕ Fin b) : 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) k) := by
    rcases k with k | k
    · exact le_trans (by norm_num) (far' (residue γ k))
    · exact c2.trans_eq ab.symm
  have ap : CentresApart q.R (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A)) fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) :=
    mk.apart (seam _ _ fam) low hR (by rw [eR]; linarith)
  have above' (i : ZMod γ) : Real.artanh (realizationCriticalParameter d) + 1 ≤ ((X.A.fullPole i).1.1 : ℝ) := above _ _ fam i
  have sgn (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have ed := charts hd hd1 hc hc1 F hF X.z hz lF lH X.h X.a X.B X.gap X.V X.v ho dataF dataH hD hg hq hatt ext ZF ZH yF yH pieces κ₀ g₀
  have sabs {S : ℝ} (hS : 0 < S) (r : Bool) : |endSign r * S| = S := by rw [abs_mul, sgn, one_mul, abs_of_pos hS]
  have cs {S : ℝ} (r : Bool) : Real.cosh (endSign r * S) = Real.cosh S := by rw [← Real.cosh_abs, abs_mul, sgn, one_mul, Real.cosh_abs]
  refine ⟨fun j r => ?_, fun j r => ?_⟩
  · have piece := (pieces r (.inl j)).1
    have ha : 0 < τ * X.A.fullWeight (residue γ j) := mul_pos ht (by linarith [(wF (residue γ j)).1])
    have hS := neckDN_pos (lF j)
    have e0 : 0 ≤ ε := chartPiece_nonneg piece hc hc1 (by linarith [low (.inl j)]) hR (by have := above' (residue γ j); exact le_trans (by linarith) this)
    obtain ⟨f, Ψ, gr⟩ := doublingFullNeck_graph hc hc1 X.h (χ := χ.χ) h1 (S := q.len (.inl j)) (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) ha r (yF r j)
    refine ⟨?_, ?_, fun φ hφ dY v => ?_⟩
    · exact le_trans (by norm_num) ((far' (residue γ j)).trans (Embedding.radius_le_norm hc hc1 (X.A.fullPole (residue γ j)).val))
    · exact
        { scale := rfl
          far := far' _
          high := above' _
          sheet := ⟨_, _, rfl, rfl⟩
          graph := ⟨_, _, Ψ, by
            have e1 : 2 / 5 * q.R = Real.sqrt τ := by rw [eR]; ring
            rw [e1]; exact gr, fun x => fullPlane_place hc hc1 _ f x⟩
          waist := ha
          length := hS
          sign := sgn r
          radius := hR
          cut := hcoshF j
          small := by rw [eR]; linarith
          collar := by
            refine ⟨ε, e0, hε, ?_⟩
            intro a s z₀ D p1 p2 p3 p4 p5 p6 p7 p8
            have l12 := far' (residue γ j)
            have hi := above' (residue γ j)
            have R4 : q.R ≤ 1 / 4 := by rw [eR]; linarith
            have re {y : ℂ} (hy : ‖y‖ < 37 / 20 * q.R) : -1 < y.re / annulusRadius (realizationCriticalParameter d) ((X.A.fullPole (residue γ j)).1.1 : ℝ) := by
              rw [lt_div_iff₀ (by linarith)]
              have := (abs_le.mp (Complex.abs_re_le_norm y)).1
              nlinarith
            have z0 := (p8 0 (mem_ball_self one_pos)).2
            rw [map_zero, smul_zero, add_zero] at z0
            have q1 : Real.artanh (realizationCriticalParameter d) ≤ ((X.A.fullPole (residue γ j)).1.1 : ℝ) + z₀.re / annulusRadius (realizationCriticalParameter d) ((X.A.fullPole (residue γ j)).1.1 : ℝ) := by
              have := re z0; linarith
            have q2 (v : ℝ × ℝ) (hv : v ∈ D) : Real.artanh (realizationCriticalParameter d) < ((X.A.fullPole (residue γ j)).1.1 : ℝ) + (z₀ + s • Jets.planeC v).re / annulusRadius (realizationCriticalParameter d) ((X.A.fullPole (residue γ j)).1.1 : ℝ) := by
              have := re (p8 v (ball_subset_ball (by norm_num) (p7 hv))).2; linarith
            exact piece.patches a s z₀ D p1 p2 p3 p4 q1 p5 p6 p7 q2 p8
          apart := ap
          collarSize := hκ r (.inl j)
          collarOne := hκ1 r (.inl j) }
    · have mem : ((endSign r * q.len (.inl j), φ) : ℝ × ℝ) ∈ fullBox (q.len (.inl j)) := ⟨(sabs hS r).le, hφ⟩
      obtain ⟨E, hE⟩ := (ed.neckF j _ mem).extends_
      have k := edge_lower hE mem (box_unique hS (by norm_num) _ mem) dY v
      refine le_trans (le_of_eq ?_) k
      change _ = m * (τ * X.A.fullWeight (residue γ j) * Real.cosh (endSign r * q.len (.inl j))) * ‖v‖
      rw [cs, hcoshF, eR]
  · have piece := pieces r (.inr j)
    have ha : 0 < τ * X.A.boundaryWeight (residue b j) := mul_pos ht (by linarith [(wH (residue b j)).1])
    have hS := neckDN_pos (lH j)
    have e0 : 0 ≤ ε := chartPiece_nonneg piece.1 hc hc1 (by linarith [low (.inr j)]) hR le_rfl
    have orth : EdgeOrthogonal (5 / 2 * Real.sqrt τ) (ZH r j) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (ZH r j) := by
      rcases piece.2 with h | h
      · exact h.2
      · change Real.artanh (realizationCriticalParameter d) + 1 ≤ Real.artanh (realizationCriticalParameter d) at h
        linarith
    obtain ⟨f, Ψ, gr⟩ := doublingHalfNeck_graph X.a (χ := χ.χ) h1 (S := q.len (.inr j)) (residue b j) (X.V (residue b j)) (X.v (residue b j)) ha r (yH r j)
    have z : (fun x => 0 + G.qH j (G.YH j x)) = fun x => G.qH j (G.YH j x) := funext fun x => zero_add _
    have C1 : 0 ≤ CZ * τ := by
      have l0 : 0 < |Real.log τ| := abs_pos.mpr (Real.log_neg ht (by nlinarith)).ne
      have di : 0 < d⁻¹ := inv_pos.mpr hd
      exact mul_nonneg (nonneg_of_mul_nonneg_left e0 (by positivity)) ht.le
    rw [z]
    refine ⟨?_, fun φ hφ dY v => ?_⟩
    · exact
        { angle := rfl
          lower := c2
          upper := c3
          sheet := ⟨_, _, rfl, rfl⟩
          graph := ⟨CZ * τ, f, Ψ, C1, hCτ, by
            have e1 : 2 / 5 * q.R = Real.sqrt τ := by rw [eR]; ring
            rw [e1]; exact gr⟩
          waist := ha
          length := hS
          sign := sgn r
          radius := hR
          cut := hcoshH j
          small := by rw [eR]; linarith
          collar := by
            refine ⟨ε, e0, hε, orth.1, ?_⟩
            have k := piece.1.patches
            change ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), _ at k
            intro α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
            have el : annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) (.inr j)) = realizationCriticalParameter d := ab
            rw [el] at k
            exact k α s z₀ D p1 p2 p3 p4 (le_add_of_nonneg_right (div_nonneg p5 hc.le)) p6 p7 p8 (fun v hv => lt_add_of_pos_right _ (div_pos (p9 v hv) hc)) p10
          edge := orth.2
          apart := ap
          collarSize := hκ r (.inr j) }
    · have mem : ((endSign r * q.len (.inr j), φ) : ℝ × ℝ) ∈ halfBox (q.len (.inr j)) := ⟨(sabs hS r).le, hφ.le⟩
      obtain ⟨E, hE⟩ := (ed.neckH j _ mem).extends_
      have k := edge_lower hE mem (box_unique hS (by positivity) _ mem) dY v
      refine le_trans (le_of_eq ?_) k
      change _ = m * (τ * X.A.boundaryWeight (residue b j) * Real.cosh (endSign r * q.len (.inr j))) * ‖v‖
      rw [cs, hcoshH, eR]


end SteklovLean.Realization.Assembly
