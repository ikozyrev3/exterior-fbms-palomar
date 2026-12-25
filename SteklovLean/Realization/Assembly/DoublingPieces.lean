module

public import SteklovLean.Realization.Assembly.DoublingEnds
public import SteklovLean.Realization.Assembly.DoublingGlobal
public import SteklovLean.Realization.Assembly.FarPoint

@[expose] public section

/-! **The pieces of a doubling with `γ, b ≥ 1` form the surface.** `doubling_piecesOn`: for small `d` the charts of the necks and sheets satisfy all conditions `PiecesOn`, for the surface of every member of the family and all collar charts with the constant `CZ`. -/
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
local instance localInstance_475c502b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem side_index (r : Bool) : decide (sideSheet (endSign r) = 1) = r := by
  cases r <;> norm_num [sideSheet, endSign]

theorem side_surj (i : Fin 2) : ∃ r : Bool, sideSheet (endSign r) = i := by
  fin_cases i
  · exact ⟨false, by norm_num [sideSheet, endSign]⟩
  · exact ⟨true, by norm_num [sideSheet, endSign]⟩

/-- The half necks have their edges on the unit sphere. -/
theorem doublingHalfNeck_rim {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (χ ψ : ℝ → ℝ) (S : ℝ) (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (θ : Real.Angle)
    {x : ℝ × ℝ} (hx : |x.2| = Real.pi / 2) : ‖0 + halfFrame (realizationCriticalParameter d) θ (doublingHalfNeck h χ ψ S j B v x)‖ = 1 := by
  rw [zero_add, LinearIsometryEquiv.norm_map]
  unfold doublingHalfNeck
  exact neckPiece_rim _ _ _ _ _ _ _ _ hx

section charts
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d r₃ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b)
    (z : AdmissibleCriticalDoublingCoordinates γ b d) (h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d)
    (a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r₃) (χ ψ : ℝ → ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ)
    (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient)
    (κ : ∀ r, Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ)
    (G : ∀ r, (Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ) ≃L[ℝ] (Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ))

theorem matchedCharts_rimH (e : Fin b) {x : ℝ × ℝ} (hx : |x.2| = Real.pi / 2) : ‖0 + (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).qH e ((matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).YH e x)‖ = 1 :=
  doublingHalfNeck_rim a χ ψ _ (residue b e) _ _ _ hx

theorem matchedCharts_periodicF (e : Fin γ) (x : ℝ × ℝ) : (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).YF e (x + (0, 2 * Real.pi)) = (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).YF e x :=
  doublingFullNeck_periodic hc hc1 h χ ψ _ (residue γ e) _ _ x

theorem matchedCharts_periodicX (r : Bool) (x y : ℝ) : (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).X r (x, y + 2 * Real.pi) = (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).X r (x, y) :=
  gluedChart_periodic (doublingOuter_periodic (referenceData γ b d z) _) x y

theorem matchedCharts_sheet (r : Bool) (x : ℝ × ℝ) : (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).X r x =
    gluedChart (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights (referenceData γ b d z))) (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)))
      (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j)) (doublingOuter d (referenceWaist γ b d) (referenceData γ b d z) (sideSheet (endSign r)))
      (Sum.elim (ZF (decide (sideSheet (endSign r) = 1))) (ZH (decide (sideSheet (endSign r) = 1)))) x := by
  rw [side_index]; rfl
end charts

/-- The pieces of one doubling form its surface, for all collar charts with the constant `CZ`. -/
def doublingPiecesOn {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ} (X : DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) (α CZ : ℝ) : Prop :=
  ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
  let τ := referenceWaist γ b d
  let q := normalizedData (branchRadius γ b) hd F τ
  (∀ e, neckDNThreshold ≤ q.len (.inl e)) → (∀ e, neckDNThreshold ≤ q.len (.inr e)) → ∀ (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient),
    (∀ s j, IsFullCollarChart X.hu X.hu1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign s) CZ (ZF s j)) →
    (∀ s j, IsHalfCollarChart X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign s) CZ (ZH s j)) →
    (∀ s, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
      (doublingOuter d τ X.A (sideSheet (endSign s))) (Sum.elim (ZF s) (ZH s))) →
    ∀ κ G, let T : Bool → ReferenceSheet := fun s => (matchedSheets hd hd1 F X.z s).toSheet (κ s) (G s)
      (∀ s j, sheetHole q.R (T s).tF j < κ s j) → (∀ s j, κ s j ≤ 1) →
      PiecesOn (T := T) (matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ G) (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) q.R (doublingEquiv γ) (doublingEquiv b) (X.surface χ.χ α)

theorem doubling_piecesOn (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) (CZ : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X → doublingPiecesOn X F χ ψ α CZ := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨e₀, R₀, he₀, hR₀, build⟩ := exists_piecesOn_far
  obtain ⟨m, hm0, cuts⟩ := doubling_cutsControlled γ b χ hψ h0 h1 hM hα hα1 hP CZ
  have hP' := hP
  obtain ⟨hr, hKf, hKh, hδ, -⟩ := hP'
  obtain ⟨m', hm', charts⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM hα hα1 (CZ := CZ) hKf hKh hr
  obtain ⟨ε₁, hε₁, seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨L₁, hL₁, set⟩ := matched_sheet_setting γ b
  filter_upwards [cuts e₀ R₀ he₀ hR₀, charts, seam, set, matched_sheet_exterior γ b, eventually_marks γ b, eventually_matched_centres γ b, (matched_doublingFamily γ b).waist, (matched_doublingFamily γ b).above,
    waist_power gp (show 0 < min (min (ε₁ / 15) (1 / 100)) (1 / 200000) by positivity) 0 0, SteklovLean.Realization.Flux.EndDecay.doubling_endSheet (U := ZMod γ) (V := ZMod b) hL₁, doubling_sheet_ends (matched_doublingFamily γ b),
    SteklovLean.Realization.Flux.doubling_smooth_all γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hKf hKh hδ.1 hα hα1]
    with d cuts charts seam set exter marks cen neg above small ends rim smooth F hF X hX hd hd1 τ q lF lH ZF ZH yF yH pieces κ g T hκ hκ1
  have cut := (cuts F hF X hX hd hd1 lF lH ZF ZH yF yH pieces κ g hκ hκ1).placed
  obtain ⟨-, case, -, top⟩ := hX
  have sm3 := smooth F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R case
  obtain ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, -, -, -, -⟩ := case
  have fam : matchedFamily γ b d X.A (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩
  have c2 : 1 / 2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sm := small _ (neg _ _ fam)
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have s1 := (sm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have s2 := (sm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have s3 := sm.trans (min_le_right _ _)
  have eR : q.R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < q.R := by rw [eR]; positivity
  have hcen := cen hd F hF X.z hz
  have mk := marks hd F hF X.z hz _ _ _ hcen
  have ab := annulusRadius_boundary X.hu X.hu1
  have low (k : Fin γ ⊕ Fin b) : 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) k) := by
    have h : Real.artanh (realizationCriticalParameter d) ≤ sheetTau (β := b) (matchedHeights X.A) k := by rw [mk.height k]; exact (seamPole X.A _).1.2
    have a0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg X.hu.le
    have : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) k) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans h)]; exact h)) (neckScale_pos X.hu X.hu1).le
    linarith
  have ap : CentresApart q.R (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A)) fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) :=
    mk.apart (seam _ _ fam) low hR (by rw [eR]; linarith)
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have ed := charts hd hd1 X.hu X.hu1 F hF X.z hz lF lH X.h X.a X.B X.gap X.V X.v ho dataF dataH hD hg hq hatt ext ZF ZH yF yH pieces κ g
  obtain ⟨hmass, hp, near, set⟩ := set F hF X.z hz
  have set := set X.h X.a X.hu X.hu1 hg hq hatt
  obtain ⟨z', hz', _, ext'⟩ := exter F hF
  have ez : z' = X.z := Subtype.ext (hz'.trans hz.symm)
  rw [ez] at ext'
  have es := ends X.A hmass hp s3 set near
  have pc (i : Fin 2) : CollarPieces (CZ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights X.A)) (mixAngle (matchedFullAngles X.A) (matchedHalfAngles X.A))
      (doublingOuter d τ X.A i) (Sum.elim (ZF (decide (i = 1))) (ZH (decide (i = 1)))) := by
    obtain ⟨r, rfl⟩ := side_surj i
    rw [side_index]
    exact pieces r
  obtain ⟨r1, r2, r3⟩ := rim X.A _ fam _ set near ext' es (centreEquiv γ b) _ _ mk ap (fun i => Sum.elim (ZF (decide (i = 1))) (ZH (decide (i = 1)))) _ pc
  have eX := matchedCharts_sheet hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ g
  refine build (Fin γ) (Fin b) Bool T _ _ _ q.R m' _ _ _ hm' hR cut ed ?_ ?_ ext ?_ ?_ ?_ ?_ ?_
  · exact matchedCharts_periodicF hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ g
  · exact matchedCharts_periodicX hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ g
  · intro Y hY
    obtain ⟨Φ, D, y, k1, k2, -⟩ := sm3 Y hY
    exact ⟨Φ, D, y, k1, k2⟩
  · exact fun e x _ hx => matchedCharts_rimH hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ g e hx
  · intro r x hx hx1
    rw [eX]
    refine r1 _ x hx1 fun j => ?_
    have lp : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights X.A) j) := by linarith [low j]
    rw [norm_centreCoord lp]
    exact (div_le_iff₀' lp).mp (hx.2 j)
  · intro K
    obtain ⟨B, hB⟩ := r2 K
    exact ⟨B, fun r x _ hx => by rw [eX]; exact hB _ x hx⟩
  · obtain ⟨B, hB⟩ := r3
    refine ⟨B, fun r r' x x' hx hx' e => ?_⟩
    rw [eX, eX] at e
    obtain ⟨k1, k2⟩ := hB _ _ x x' hx hx' e
    exact ⟨by rw [← side_index r, ← side_index r', k1], k2⟩


end SteklovLean.Realization.Assembly
