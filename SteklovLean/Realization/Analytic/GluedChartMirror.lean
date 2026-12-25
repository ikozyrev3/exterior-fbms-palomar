module

public import SteklovLean.Realization.Analytic.DoublingReflection
public import SteklovLean.Realization.Analytic.DoublingSheetMirror
public import SteklovLean.Realization.Analytic.HalfCollarMirror

@[expose] public section

/-! **The glued charts of the sheets of the doublings are symmetric**, also when there are full centres (`doubling_glued_sheets_mirror`). The reflection permutes the centres, `i ↦ -i` and `j ↦ -j`. Near a centre the collar
charts are mirror images, away from the centres the outer sheets are. -/
noncomputable section
open Filter Set Metric Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic
open Neck Collar Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror
local notation "cj" => starRingEnd ℂ
local notation "Circ" => AddCircle (2 * Real.pi)

theorem wrap_neg_of_lt {x : ℝ} (h : |wrap x| < Real.pi) : wrap (-x) = -wrap x := by
  have e : -x = -wrap x + 2 * Real.pi * ((-round (x / (2 * Real.pi)) : ℤ) : ℝ) := by
    unfold wrap
    push_cast
    ring
  rw [e, wrap_add_int, wrap_of_abs_lt (by rwa [abs_neg])]

/-- The coordinate at the reflected centre is the conjugate coordinate. -/
theorem centreCoord_flp {t θ θ' l : ℝ} (hθ : (θ' : Circ) = ((-θ : ℝ) : Circ)) {q : Pl} (h : |wrap (q.2 - θ)| < Real.pi) : centreCoord t θ' l (flp q) = cj (centreCoord t θ l q) := by
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hθ : θ' - -θ ∈ AddSubgroup.zmultiples (2 * Real.pi))
  have hn' : (n : ℝ) * (2 * Real.pi) = θ' - -θ := by rw [← hn]; exact (zsmul_eq_mul _ _).symm
  have e : (flp q).2 - θ' = -(q.2 - θ) + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
    change -q.2 - θ' = _
    push_cast
    linear_combination hn'
  refine Complex.ext rfl ?_
  change l * wrap ((flp q).2 - θ') = -(l * wrap (q.2 - θ))
  rw [e, wrap_add_int, wrap_neg_of_lt h, mul_neg]

section
variable {J : Type} {R a : ℝ} {t θ l : J → ℝ} {O : Pl → E3} {Z : J → ℂ → E3}

/-- A glued chart is symmetric if its outer sheet is and its collar charts are mirror images under a permutation `ς` of the centres. -/
theorem gluedChart_flp (hv : CentresApart R t θ l) (hl : ∀ j, 0 < l j) (hR : 0 < R) (hRl : ∀ j, 37 / 20 * R ≤ l j * Real.pi) (hO : ∀ x y, O (x, y + 2 * Real.pi) = O (x, y))
    (hZ : ∀ j, ∀ y : ℂ, a ≤ t j + y.re / l j → 33 / 20 * R ≤ ‖y‖ → ‖y‖ < 37 / 20 * R → Z j y = O (centreMark (t j) (θ j) (l j) y))
    {ς : J → J} (ht : ∀ j, t (ς j) = t j) (ang : ∀ j, (θ (ς j) : Circ) = ((-θ j : ℝ) : Circ)) (len : ∀ j, l (ς j) = l j) {S : E3 → E3}
    (mir : ∀ j, ∀ y : ℂ, a ≤ t j + y.re / l j → 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z (ς j) (cj y) = S (Z j y)) {q : Pl} (hq : a ≤ q.1) (far : ∀ j, 3 / 4 * R < ‖centreCoord (t j) (θ j) (l j) q‖)
    (hOq : O (flp q) = S (O q)) : gluedChart R t θ l O Z (flp q) = S (gluedChart R t θ l O Z q) := by
  have key {p : Pl} {j : J} (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 37 / 20 * R) : centreCoord (t (ς j)) (θ (ς j)) (l (ς j)) (flp p) = cj (centreCoord (t j) (θ j) (l j) p) := by
    rw [ht, len]
    refine centreCoord_flp (ang j) ?_
    have h1 := (Complex.abs_im_le_norm (centreCoord (t j) (θ j) (l j) p)).trans_lt (h.trans_le (hRl j))
    change |l j * wrap (p.2 - θ j)| < _ at h1
    rw [abs_mul, abs_of_pos (hl j)] at h1
    exact lt_of_mul_lt_mul_left h1 (hl j).le
  by_cases n : ∃ j, ‖centreCoord (t j) (θ j) (l j) q‖ < 33 / 20 * R
  · obtain ⟨j, hj⟩ := n
    have hj' : ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R := by linarith
    have k := key hj'
    have nk : ‖centreCoord (t (ς j)) (θ (ς j)) (l (ς j)) (flp q)‖ < 37 / 20 * R := by rw [k, RCLike.norm_conj]; exact hj'
    rw [gluedChart_near hv nk, gluedChart_near hv hj', k]
    refine mir j _ ?_ (far j) (by linarith)
    exact hq.trans_eq (congrArg Prod.fst (centreMark_centreCoord (hl j) (t j) (θ j) q)).symm
  · push Not at n
    have n' (j : J) : 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) (flp q)‖ := by
      by_contra! h
      have k := key (h.trans (by linarith))
      rw [flp_flp] at k
      have := n (ς j)
      rw [k, RCLike.norm_conj] at this
      linarith
    rw [gluedChart_of_far (q := flp q) hl hO hZ hq n', gluedChart_of_far hl hO hZ hq n, hOq]
end

/-- The glued sheets of all matched data and all collar charts of the explicit form are symmetric, at flat distance more than `3/4 R` from the centres, `R = 5/2 √τ`. -/
def GluedSheetsMirror (C : ℝ) {γ b : ℕ} [NeZero γ] [NeZero b] (d τ α Kf Kh r₃ : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) : Prop :=
  ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (r : Bool) (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ)
    (ZF : Fin γ → ℂ → E3) (ZH : Fin b → ℂ → E3), (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) →
    (∀ j, IsFullCollarGraph hu hu1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF j)) →
    (∀ j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH j)) →
    let X := gluedChart (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j))
      (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim ZF ZH)
    ∀ q : Pl, Real.artanh (realizationCriticalParameter d) ≤ q.1 →
      (∀ j, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖centreCoord (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j)) q‖) →
        X (flp q) = Mir (X q)

/-- **The glued sheets of the doublings are symmetric** under `θ ↦ -θ`. -/
theorem doubling_glued_sheets_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {α Kf Kh r₃ C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → GluedSheetsMirror C d (referenceWaist γ b d) α Kf Kh r₃ (referenceData γ b d z) := by
  obtain ⟨ε', hε', seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [seam, win, doubling_sheets_mirror γ b, doubling_full_collars_mirror γ b (K := Kf) ha ha1 hC, doubling_half_collars_mirror γ b (K := Kh) (r := r₃) ha ha1 hC,
    waist_eventually gp (root_log_small (show 0 < min (1 / 100) (ε' / 20) by positivity)),
    StackOuter.waist_power gp (show 0 < Real.exp (-3) / 2 by positivity) 0 10, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d seam win outer full half small power hd hd1
  change 0 < d at hd
  intro F hF z hz hu hu1 r h a B gap P v ZF ZH dF dH gF gH X q hq away
  set τ := referenceWaist γ b d
  set u := realizationCriticalParameter d
  set A := referenceData γ b d z with hA
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  have hv := (win F hF z hz).1
  have sm := (small _ hv).1
  change Real.sqrt τ ≤ _ at sm
  have pw := power _ hv
  simp only [pow_zero, one_mul] at pw
  change Real.sqrt τ * d⁻¹ ^ 10 ≤ _ at pw
  have s1 : Real.sqrt τ ≤ 1 / 100 := sm.trans (min_le_left _ _)
  have s2 : Real.sqrt τ ≤ ε' / 20 := sm.trans (min_le_right _ _)
  have R0 : 0 < 5 / 2 * Real.sqrt τ := by positivity
  have gap' := seam A _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
  have mk := matched_marks A
  have lh (j) : 1 / 2 ≤ annulusRadius u (sheetTau (β := b) (matchedHeights A) j) :=
    Jets.radius_half (realizationCriticalParameter_ge_half hd1.le) hu1 ((mk.height j).symm ▸ (seamPole _ _).1.2)
  have apart := mk.apart gap' lh R0 (by linarith)
  obtain ⟨-, -, h3, h4, -⟩ := referenceData_reflected z
  have ra (θ : Circ) : ((Real.Angle.toReal θ : ℝ) : Circ) = θ := Real.Angle.coe_toReal θ
  have sg : |endSign r| = 1 := by cases r <;> simp [endSign]
  have hts (j : Fin γ ⊕ Fin b) : sheetTau (d := d) (β := b) (matchedHeights A) (Sum.map (negIndex γ) (negIndex b) j) = sheetTau (β := b) (matchedHeights A) j := by
    rcases j with i | j
    · change ((A.fullPole (residue γ (negIndex γ i))).val.1 : ℝ) = (A.fullPole (residue γ i)).val.1
      rw [residue_negIndex, hA, h3]
      rfl
    · rfl
  refine gluedChart_flp (a := Real.artanh u) (ς := Sum.map (negIndex γ) (negIndex b)) apart (fun j => by linarith [lh j]) R0 (fun j => ?_) (doublingOuter_periodic A _) ?_ hts (fun j => ?_) (fun j => by rw [hts]) ?_ hq away ?_
  · nlinarith [Real.pi_gt_three, lh j]
  · rintro (i | i) w w0 w1 w2
    · refine (((gF i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w w1 w2).trans ?_
      exact (doublingOuter_eq A _ w0).symm
    · have nn : 0 ≤ w.re := by
        have h0 : Real.artanh u ≤ Real.artanh u + w.re / annulusRadius u (Real.artanh u) := w0
        have := mul_nonneg (show 0 ≤ w.re / annulusRadius u (Real.artanh u) by linarith) (annulusRadius_pos hu hu1 (Real.artanh u)).le
        rwa [div_mul_cancel₀ _ (annulusRadius_pos hu hu1 (Real.artanh u)).ne'] at this
      have m : centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w = markPoint u (Real.Angle.toReal (A.boundaryAngle (residue b i))) w := by
        unfold centreMark markPoint
        rw [annulusRadius_boundary hu hu1]
      refine (((gH i).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2) w nn w1 w2).trans ?_
      change _ = doublingOuter d τ A _ (centreMark (Real.artanh u) (Real.Angle.toReal (A.boundaryAngle (residue b i))) (annulusRadius u (Real.artanh u)) w)
      rw [m]
      exact (doublingOuter_eq A _ (le_add_of_nonneg_right (div_nonneg nn hu.le))).symm
  · rcases j with i | j
    · change ((Real.Angle.toReal (A.fullPole (residue γ (negIndex γ i))).val.2 : ℝ) : Circ) = ((-Real.Angle.toReal (A.fullPole (residue γ i)).val.2 : ℝ) : Circ)
      rw [AddCircle.coe_neg, ra, ra, residue_negIndex, hA, h3]
      rfl
    · change ((Real.Angle.toReal (A.boundaryAngle (residue b (negIndex b j))) : ℝ) : Circ) = ((-Real.Angle.toReal (A.boundaryAngle (residue b j)) : ℝ) : Circ)
      rw [AddCircle.coe_neg, ra, ra, residue_negIndex, hA, h4]
  · rintro (i | i) y y0 y1 y2
    · have g := gF (negIndex γ i)
      rw [residue_negIndex] at g
      exact full F hF z hz hu hu1 h B gap dF _ _ sg _ _ (gF i) g y y1 y2
    · have g := gH (negIndex b i)
      rw [residue_negIndex] at g
      have nn : 0 ≤ y.re := by
        have h0 : Real.artanh u ≤ Real.artanh u + y.re / annulusRadius u (Real.artanh u) := y0
        have := mul_nonneg (show 0 ≤ y.re / annulusRadius u (Real.artanh u) by linarith) (annulusRadius_pos hu hu1 (Real.artanh u)).le
        rwa [div_mul_cancel₀ _ (annulusRadius_pos hu hu1 (Real.artanh u)).ne'] at this
      exact half F hF z hz a P v dH _ _ sg _ _ (gH i) g y nn y1 y2
  · refine outer F hF z hz _ q ?_
    have chord (j) : τ ≤ cylinderPoleChordSeparation (seamPole A (centreEquiv γ b j)) (StackOuter.cylinderPoint (Real.artanh u) q) := by
      have l0 : 0 < annulusRadius u (sheetTau (β := b) (matchedHeights A) j) := by linarith [lh j]
      have h1 := away j
      rw [norm_centreCoord l0] at h1
      have h2 := holeDist_le_chord (seamPole A (centreEquiv γ b j)) (mk.height j) (mk.angle j) hq
      have h3 : annulusRadius u (sheetTau (β := b) (matchedHeights A) j) ≤ Real.exp 3 * d⁻¹ ^ 10 :=
        full_radius_power hd hd1 (by rw [mk.height j]; exact (Real.artanh_nonneg hu.le).trans (seamPole A _).1.2) (by rw [mk.height j]; exact gap'.1 _)
      have h4 : Real.sqrt τ * annulusRadius u (sheetTau (β := b) (matchedHeights A) j) ≤ 1 / 2 := by
        calc _ ≤ Real.sqrt τ * (Real.exp 3 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left h3 s.le
          _ = Real.exp 3 * (Real.sqrt τ * d⁻¹ ^ 10) := by ring
          _ ≤ Real.exp 3 * (Real.exp (-3) / 2) := mul_le_mul_of_nonneg_left pw (Real.exp_pos _).le
          _ = 1 / 2 := by rw [mul_div_assoc', ← Real.exp_add]; norm_num
      refine le_of_mul_le_mul_right ?_ l0
      have h5 := mul_le_mul_of_nonneg_left h2 l0.le
      have h6 : τ * annulusRadius u (sheetTau (β := b) (matchedHeights A) j) ≤ Real.sqrt τ * (1 / 2) := by
        calc _ = Real.sqrt τ * (Real.sqrt τ * annulusRadius u (sheetTau (β := b) (matchedHeights A) j)) := by rw [← mul_assoc, Real.mul_self_sqrt ht.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 s.le
      nlinarith
    have chord' (e) : τ ≤ cylinderPoleChordSeparation (seamPole A e) (StackOuter.cylinderPoint (Real.artanh u) q) := by
      have := chord ((centreEquiv γ b).symm e)
      rwa [Equiv.apply_symm_apply] at this
    exact ⟨fun i => chord' (.inl i), fun j => chord' (.inr j)⟩


end Steklov.Realization.Analytic
