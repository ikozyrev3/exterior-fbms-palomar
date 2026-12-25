module

public import SteklovLean.Realization.Analytic.GenusZeroInvariantScale
public import SteklovLean.Realization.Nonlinear.GenusZeroChartsMirror
public import SteklovLean.Realization.Nonlinear.GenusZeroLemma
public import SteklovLean.Realization.Nonlinear.GenusZeroNonlinear
public import SteklovLean.Realization.Nonlinear.GenusZeroSheetSources
public import SteklovLean.Realization.Nonlinear.HalfNeckSources
public import SteklovLean.Realization.Nonlinear.InitialElement
public import SteklovLean.Realization.Nonlinear.MatchedLemma
public import SteklovLean.Realization.Nonlinear.MirrorZero

@[expose] public section

/-! **prop:projected on the members of the genus zero family, piece by piece**: on every member of the common family with small `d` the projected equation has exactly one solution `(u, z)` with `‖(u, z)‖ ≤ C d^{-N} τ²`. The operator, the remainder and the initial error refer to the same surface.

The solution is a family of heights on the pieces whose values and conormal derivatives agree at the cuts. That these are one `C²` height on the surface, and `z = 0`, are not part of this file. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_a363eb6c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **The projected equation is solved on the member `X`**: charts of the member, scale functions, and exactly one solution `(u, z)` of size `ρ`, with `z = 0`; the auxiliary graphs of all heights of that size meet the sphere orthogonally. -/
def GenusZeroSolvedOn {b : ℕ} [NeZero b] (hb : 1 ≤ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) {r d : ℝ} (δ c0 : ℝ) (flow : Phase × ℝ → Phase) (CZ K1 ρ : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
    (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
    (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (X : SteklovLean.Realization.Assembly.GenusZeroData b r d) : Prop :=
  let τ := genusZeroWaist b d
  ∃ Z : Bool → Fin b → ℂ → ExteriorAmbient, (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) ∧
          (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
            (doublingOuter d τ (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) ∧
          (∀ r j, IsCanonicalCollar X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) (Z r j)) ∧
          ∃ κ G, (∀ r w, G r w = (genusZeroSheets hb hd hd1 r).matrix.mulVec w) ∧ (∀ r j, κ r j ≤ 1) ∧
            (∀ r j, sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).tF j < κ r j) ∧
            let T : Bool → ReferenceSheet := fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)
            let G₀ := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G
            ∃ (𝔯 : ∀ r, FilledCylinder (filledDoublingA (T r).d) → ℝ)
              (h𝔯 : ∀ r, ∀ p ∈ sheetClosedDomain (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) (T r).tF), 0 ≤ 𝔯 r p) (K r1 : Bool → ℝ),
              IsReferenceScaleFamily T (articleDoublingCutRadius (genusZeroOffsets hb) d) 3 3 K1 d⁻¹ 10 K r1 𝔯 ∧
              (∀ r i j, i ≠ j → ∀ p, holeDist (sheetTau (T r).tF i) (mixAngle (T r).θF (T r).θH i) p ≤ (T r).κ i → (T r).κ j < holeDist (sheetTau (T r).tF j) (mixAngle (T r).θF (T r).θH j) p) ∧
              (∀ x : BrokenHeights hF hH T hR α δ, ‖x‖ ≤ ρ → G₀.HasFreeBoundary hF hH hR δ flow x) ∧
              ∃ D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯, D.Reads hα1.le G₀ ∧
                ∃ x : BrokenHeights hF hH T hR α δ, (‖x‖ ≤ ρ ∧ G₀.Projected flow hF hH hR δ χ hα1.le 𝔯 x ∧
                  ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e)) (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
                    D.IsGluedImage (doublingEquiv 0) (doublingEquiv b) χ hα1.le x y ∧ y.2.2 = 0) ∧ (∀ j, x.1.2.2.2 j = 0) ∧
                  ∀ x' : BrokenHeights hF hH T hR α δ, (‖x'‖ ≤ ρ ∧ G₀.Projected flow hF hH hR δ χ hα1.le 𝔯 x' ∧
                    ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e)) (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
                      D.IsGluedImage (doublingEquiv 0) (doublingEquiv b) χ hα1.le x' y ∧ y.2.2 = 0) → x' = x

/-- The projected equation is solved for this `d`, on every member, in the ball of radius `C d^{-N} τ²`. -/
def GenusZeroSolved {b : ℕ} [NeZero b] (hb : 1 ≤ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) (P : SteklovLean.Realization.Assembly.GenusZeroParameters) (δ c0 : ℝ) (flow : Phase × ℝ → Phase) (CZ K1 C : ℝ) (N : ℕ) (d : ℝ) : Prop :=
  ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
    (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
    (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
    ∀ X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d, SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X → GenusZeroSolvedOn hb χ ψ hα1 δ c0 flow CZ K1 (C * d⁻¹ ^ N * genusZeroWaist b d ^ 2) hd hd1 hR hF hH X

theorem genusZero_member_projected {b : ℕ} {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (χ : ForceProfileCutoff) (hb : 1 ≤ b) [NeZero b] {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (h01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ (CZ K1 C : ℝ) (N : ℕ), 0 < C ∧ 0 ≤ CZ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, GenusZeroSolved hb χ ψ hα1 P δ c0 flow CZ K1 C N d := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  have in1 := SteklovLean.Realization.Assembly.genusZero_member_geometry b hP ⟨χ.smooth, χ.even, χ.tsupport_subset, χ.nonneg, hm⟩ hα hα1 hδ1
  obtain ⟨_, _, κ', Cg, _, _, hκ', hCg, geo⟩ := in1
  have in2 := genusZero_invariant_scales hb
  obtain ⟨K1, hK1, scales⟩ := in2
  have in3 := genusZero_glued_nonlinear fl hflow hη hV χ hb hψ h0 h1 hM hα hα1 hδ hδ1 10 (by norm_num : (1 : ℝ) ≤ 3) hK1 (by norm_num : (0 : ℝ) ≤ 3) hc0 P.K P.r
  obtain ⟨E, A, CZ, ρ, D, A₁, p, N, N₁, hE, hA, hρ, hD, hA₁, hCZ, main⟩ := in3
  have in4 := genusZero_freeBoundary fl hflow hη hV χ hb hψ h0 h1 hM hα hα1 (CZ := CZ) (C₀ := P.C₀) hP.2.1 hP.1 hP.2.2.1.1 hP.2.2.1.2
  obtain ⟨ρ', hρ', free⟩ := in4
  have in5 := genusZero_half_sources hb χ hψ h0 h1 hM hα hα1 hP hκ' δ
  obtain ⟨C₁, hC₁, half⟩ := in5
  have in6 := genusZero_sheet_sources hb χ (ψ := ψ) hα hα1 hP hκ' hδ.le hδ1.le 10 (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3) hc0 hK1 CZ
  obtain ⟨E₂, N₂, hE₂, sheet⟩ := in6
  have in7 := projected_radii_two (A := A) (D := D) (E := C₁ + E₂) (C₁ := Cg) (ρ := min (min ρ ρ') (η / 4)) gp hA hD (by positivity) hCg.le (lt_min (lt_min hρ hρ') (by positivity)) (neckOperatorConstant_nonneg χ) hA₁ N N₂ N₁
  obtain ⟨C, C', ε, hC, hC', hε, radii⟩ := in7
  have in8 := genusZero_charts_isMirror hb (χ := χ.χ) h01 (r₃ := P.r) (α := α) hP.2.1
  have in9 := genusZero_edgeCharts hb χ hψ h0 h1 hM (α := α) hα hα1 (CZ := CZ) hP.2.1 hP.1
  obtain ⟨m, hm0, edges⟩ := in9
  refine ⟨CZ, K1, C, N + N₂ + 23, hC, hCZ, ?_⟩
  filter_upwards [in8, edges, genusZero_centresApart hb, geo, scales, main, free, half, sheet, waist_eventually_small gp one_pos, waist_power gp hε 0 (N + (N + N₁ + (N + N₂ + 23))), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d mirror edges apart geo scales main free half sheet sm1 sm2 (hd2 : d < 1 / 2)
  obtain ⟨hd, hd1, hR, hF, hH, main⟩ := main
  refine ⟨hd, hd1, hR, hF, hH, ?_⟩
  intro X hX
  let τ := genusZeroWaist b d
  have ht : 0 < τ := genusZeroWaist_pos b d
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hlog : |Real.log τ| = genusZeroGamma b * d⁻¹ := abs_log_genusZeroWaist b hd
  have hscale : articleDoublingReferenceLogScale (genusZeroOffsets hb) d = genusZeroGamma b * d⁻¹ := by
    change -Real.log (genusZeroWaist b d) = _
    unfold genusZeroWaist
    rw [Real.log_exp]
    ring
  obtain ⟨-, -, -, -, cur, err⟩ := geo X hX
  have hX' := hX
  obtain ⟨⟨hf, hk, hval, emb, hq, hatt, e2, e3, e5⟩, e4, top⟩ := hX'
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.1 hY
  obtain ⟨ν, hν, -⟩ := top.2.2.2.2.2.2.2.2.2
  obtain ⟨H, hH0⟩ := cur ν
  -- the curvature, changed off the surface so that both conformal factors give the same function
  let H' : ExteriorAmbient → ℝ := fun Y => Ω Y / W Y * H Y
  have W0 (Y : ExteriorAmbient) : W Y ≠ 0 := (Real.exp_pos _).ne'
  have hH' : ∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H' Y) := fun Y hY => by
    have e : H' Y = H Y := by
      change Ω Y / W Y * H Y = _
      rw [(omega_eventuallyEq (ext Y hY)).eq_of_nhds, div_self (W0 Y), one_mul]
    rw [e]; exact hH0 Y hY
  have eH : (fun Y => W Y * X.R Y ^ 2 * H' Y) = fun Y => Ω Y * X.R Y ^ 2 * H Y := funext fun Y => by
    change W Y * X.R Y ^ 2 * (Ω Y / W Y * H Y) = _
    have := W0 Y
    field_simp
  let B := Cg * (τ ^ 2 * |Real.log τ| ^ 23)
  have hB : 0 ≤ B := by positivity
  have norm : doublingNormLE (genusZeroNativeData b d) (genusZeroWaist b d) d (X.Q χ.χ α) X.R α κ' δ B (fun Y => W Y * X.R Y ^ 2 * H' Y) := by
    rw [eH]; exact err ν H hν hH0
  have mainX := main X.a X.B X.v (genusZero_forcedHalfData ⟨hd, hd2⟩ hf hk X.a hval)
  obtain ⟨Z, z1, z2, z6, _, κ, G, g1, g2, g3, op⟩ := mainX
  have scalesX := scales hd hd1 (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles b d) (polygonAngles_coe b d) _ rfl κ G
  obtain ⟨K, r1, 𝔯, h𝔯, fam, inv⟩ := scalesX
  rw [one_div] at fam
  obtain ⟨o1, o2, adm, refl⟩ := op 𝔯 h𝔯 fam
  choose Kκ adm using adm
  have x1 : 1 ≤ d⁻¹ ^ N₂ := one_le_pow₀ di1
  have b1 : C₁ * B ≤ (C₁ + E₂) * d⁻¹ ^ N₂ * B := mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right hC₁ x1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hB
  have b2 : E₂ * d⁻¹ ^ N₂ * B ≤ (C₁ + E₂) * d⁻¹ ^ N₂ * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hB
  obtain ⟨Y, hY, nY⟩ := exists_initial (hR := hR) (α := α) (δ := δ) (c0 := c0) (h𝔯 := h𝔯) (SF := fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
    (SH := fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G) (flow := flow) (B := (C₁ + E₂) * d⁻¹ ^ N₂ * B) (by positivity) (fun e => e.elim0)
    (fun j => (half hd hd1 hH X hX fl hV hν hH' hB norm Z κ G j).imp fun g h => ⟨h.1, h.2.trans b1⟩)
    (fun r => (sheet hd hd1 X hX fl hV hν hH' hB norm Z z1 z2 κ G hR 𝔯 h𝔯 r (adm r) (fam.r1_inv_le r) (fam.K_le r)).imp fun g h => ⟨h.1.trans b2, h.2⟩)
  have s2 := sm2 _ le_rfl
  simp only [pow_zero, one_mul] at s2
  obtain ⟨r0', rq, r1', r2', r3'⟩ := radii d⁻¹ τ di1 ht (sm1 _ le_rfl) s2 ‖Y‖ (by rw [← hlog]; exact nY)
  have t1 : τ ≤ 1 := by
    have s1 : Real.sqrt τ ≤ 1 := sm1 _ le_rfl
    have := Real.mul_self_sqrt ht.le
    nlinarith [Real.sqrt_nonneg τ]
  have low : C * d⁻¹ ^ (N + N₂ + 23) * τ ^ 2 ≤ ρ' * τ := (r0'.trans r1').trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) ht.le)
  have lowη : C * d⁻¹ ^ (N + N₂ + 23) * τ ^ 2 ≤ η / 4 := (r0'.trans r1').trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le).trans (mul_le_of_le_one_right (by positivity) t1))
  have cm := SurfaceCharts.exists_curvature_map _ (mul_pos (lt_min (lt_min hρ hρ') (show 0 < η / 4 by positivity)) ht) o1 (o2.weaken (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) ht.le))
  rw [hscale] at cm refl
  have ex := edges hd hd1 hH X.a X.B X.v hf hk hval emb hq hatt ext Z z1 z2 κ G
  have ex' := ex.isExterior hm0 (fun e => mul_pos ht one_pos) (fun r t => filledDoublingScale_pos_all (((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).pole).le hd1 t) ext
  refine ⟨Z, z1, z2, z6, κ, G, g1, g2, g3, 𝔯, h𝔯, K, r1, fam, fun r => (adm r).radii.disjoint, fun x hx => ?_, ?_⟩
  · exact free hd hd1 hR hF hH X.a X.B X.v hf hk hval emb hq hatt X.s X.R e2 e3 e4 e5 Z z1 z2 κ G g2 δ hδ.le hδ1.le x (hx.trans low)
  · have sol := SurfaceCharts.solve_curvature_two _ (by positivity) (by positivity) adm cm (by positivity) r0' r1' r2' hY r3'
    obtain ⟨D₀, rd, x, ⟨x1, x2, x3⟩, un⟩ := sol
    refine ⟨D₀, rd, x, ⟨x1, x2, x3⟩, fun k => ?_, fun x' hx' => un x' ⟨hx'.1.trans r0', hx'.2⟩⟩
    have rk := refl k (inv k) x
    obtain ⟨x', k1, k2, k3⟩ := rk
    have q0 : 0 ≤ A * (genusZeroGamma b * d⁻¹) ^ N * (neckOperatorConstant χ + A₁ * d⁻¹ ^ N₁ + 7) := by have := neckOperatorConstant_nonneg χ; positivity
    exact coefficient_eq_zero rd fl hV (planeMirror_reversing _) (genusZero_isBrokenReflection hb hd hd1 _ _ (polygonAngles b d) (polygonAngles_coe b d) _ κ G k) (inv k) (mirror hd hd1 hH X.a X.B X.v hf hk (genusZero_forcedHalfData ⟨hd, hd2⟩ hf hk X.a hval) Z z2 z6 κ G k) ex'
      (fun r => (apart hd hd1 κ G r).1) (fun r => (apart hd hd1 κ G r).2) hδ.le (fun _ => Real.artanh_nonneg (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).1.le) (by linarith) k1 k2 x2 x3
      (fun h => un x' ⟨(k3.trans (mul_le_mul_of_nonneg_left x1 q0)).trans rq, h⟩) (polygonReflect_self k)


end Steklov.Realization.Nonlinear
