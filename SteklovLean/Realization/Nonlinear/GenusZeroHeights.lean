module

public import SteklovLean.Realization.Analytic.ForceProfileCutoffExists
public import SteklovLean.Realization.Assembly.MainConditional
public import SteklovLean.Realization.Nonlinear.BrokenEnds
public import SteklovLean.Realization.Nonlinear.GenusZeroProjected
public import SteklovLean.Realization.Nonlinear.GenusZeroSheetScale
public import SteklovLean.Realization.Nonlinear.HalfNeckScale
public import SteklovLean.Realization.Nonlinear.SurfaceScaleClosed

@[expose] public section

/-! **thm:existence for genus zero**: for every `b ≥ 1` and all small `d` a doubling of genus zero with `b` boundary components has a height whose auxiliary graph is a minimal surface with free boundary: `genusZeroHeights_all`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Flux (smoothAt genusZero_smooth_all)
open SteklovLean.Realization.Assembly (GenusZeroData GenusZeroMember GenusZeroParameters minimalHeight genusZeroHeights)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_1de64b7a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The sizes of the height: `ρ = C d^{-N} τ²` on the pieces and `μ = C₀ Λ^{N+1} τ²` on the surface. -/
theorem height_sizes {d τ C m Kb C₀ η c₁ : ℝ} {N : ℕ} (hC : 0 < C) (hm : 0 < m) (hKb : 0 ≤ Kb) (e : C₀ = 8 * C * Kb / m + 4 * C) (di1 : 1 ≤ d⁻¹) (ht : 0 < τ) (t1 : Real.sqrt τ ≤ 1) (hη : 0 < η) (hc : 0 < c₁)
    (small : Real.sqrt τ * ((d⁻¹ + |Real.log τ|) ^ (N + 1) * d⁻¹ ^ 0) ≤ min (η / 4) c₁ / C₀) :
    0 < C * d⁻¹ ^ N * τ ^ 2 ∧ 8 * (C * d⁻¹ ^ N * τ ^ 2) * (Kb * (d⁻¹ + |Real.log τ|)) ≤ C₀ * (d⁻¹ + |Real.log τ|) ^ (N + 1) * τ ^ 2 * m ∧ 4 * (C * d⁻¹ ^ N * τ ^ 2) ≤ C₀ * (d⁻¹ + |Real.log τ|) ^ (N + 1) * τ ^ 2 ∧
      C₀ * (d⁻¹ + |Real.log τ|) ^ (N + 1) * τ ^ 2 < η / 2 ∧ C * d⁻¹ ^ N * τ ^ 2 ≤ c₁ * (5 / 2 * Real.sqrt τ) := by
  set L := d⁻¹ + |Real.log τ| with hL
  have L1 : d⁻¹ ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have L0 : 1 ≤ L := di1.trans L1
  have C0 : 0 < C₀ := by rw [e]; positivity
  have p1 : d⁻¹ ^ N ≤ L ^ N := pow_le_pow_left₀ (by linarith) L1 N
  have p2 : L ^ N * L = L ^ (N + 1) := (pow_succ L N).symm
  have p3 : d⁻¹ ^ N ≤ L ^ (N + 1) := p1.trans (pow_le_pow_right₀ L0 (Nat.le_succ N))
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have t2 : 0 < τ ^ 2 := by positivity
  have two : 4 * (C * d⁻¹ ^ N * τ ^ 2) ≤ C₀ * L ^ (N + 1) * τ ^ 2 := by
    have : 4 * C ≤ C₀ := by rw [e]; exact le_add_of_nonneg_left (by positivity)
    calc 4 * (C * d⁻¹ ^ N * τ ^ 2) = 4 * C * d⁻¹ ^ N * τ ^ 2 := by ring
      _ ≤ C₀ * L ^ (N + 1) * τ ^ 2 := by gcongr
  have t3 : τ ^ 2 ≤ Real.sqrt τ * Real.sqrt τ := by rw [sq]; nlinarith [show τ ≤ 1 by nlinarith]
  rw [pow_zero, mul_one, le_div_iff₀ C0] at small
  have three : C₀ * L ^ (N + 1) * τ ^ 2 ≤ min (η / 4) c₁ * Real.sqrt τ := by
    calc C₀ * L ^ (N + 1) * τ ^ 2 ≤ C₀ * L ^ (N + 1) * (Real.sqrt τ * Real.sqrt τ) := by gcongr
      _ = Real.sqrt τ * L ^ (N + 1) * C₀ * Real.sqrt τ := by ring
      _ ≤ _ := by gcongr
  have m1 : min (η / 4) c₁ * Real.sqrt τ ≤ η / 4 := (mul_le_of_le_one_right (by positivity) t1).trans (min_le_left _ _)
  have m2 : min (η / 4) c₁ * Real.sqrt τ ≤ c₁ * Real.sqrt τ := mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le
  have r0 : 0 < C * d⁻¹ ^ N * τ ^ 2 := by have : 0 < d⁻¹ ^ N := pow_pos (by linarith) N
                                          positivity
  refine ⟨r0, ?_, two, by linarith, ?_⟩
  · have : 8 * C * Kb ≤ C₀ * m := by
      rw [e, add_mul, div_mul_cancel₀ _ hm.ne']
      exact le_add_of_nonneg_right (by positivity)
    calc 8 * (C * d⁻¹ ^ N * τ ^ 2) * (Kb * L) = 8 * C * Kb * (d⁻¹ ^ N * L) * τ ^ 2 := by ring
      _ ≤ C₀ * m * (L ^ N * L) * τ ^ 2 := by gcongr
      _ = _ := by rw [p2]; ring
  · have := mul_pos hc s0
    linarith

/-- The ends of the two sheets, as parametrized in thm:existence. -/
def genusZeroEnd (b : ℕ) [NeZero b] (d : ℝ) (i : Fin 2) (x : Pl) : ExteriorAmbient :=
  outerSheet (realizationCriticalParameter d) (doublingSheets (genusZeroWaist b d) d (genusZeroNativeData b d) i) (StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)

/-- The conclusion of thm:existence on one member. -/
def HasMinimalHeight {b : ℕ} [NeZero b] {r d : ℝ} (χ : ℝ → ℝ) (α α' δ' μ : ℝ) (X : GenusZeroData b r d) : Prop :=
  ∃ (ν : ExteriorAmbient → ExteriorAmbient) (β : Phase × ℝ → Phase) (w : ExteriorAmbient → ℝ), minimalHeight (X.surface χ α) X.R (genusZeroEnd b d) α' δ' μ ν β w

/-- **The projected solution gives the height**: one member with a solution of the projected equation without forces, charts that cover the surface once, half cuts and bounds of the scale. -/
theorem genusZero_height_of_solved {b : ℕ} [NeZero b] (hb : 1 ≤ b) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : GenusZeroParameters} {δ c0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow)
    (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (articleSectionTwoAuxiliaryAmbientOmega x)⁻¹ • n) ∈ V) {K₀ e₀ R₀ c₁ m Ks CZ K1 ρ μ d : ℝ} (HC : HalfCutConstants K₀ e₀ R₀) (compat : HalfCutCompat e₀ R₀)
    (small : CutSmall K₀ m c₁) (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hd2 : d < 1 / 2) (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
    (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e)) (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e))
    (X : GenusZeroData b P.r d) (hX : GenusZeroMember χ.χ α P X) (smooth : ∀ Y ∈ X.surface χ.χ α, smoothAt (X.surface χ.χ α) Y) (K2 : 2 ≤ Ks)
    (scN : ∀ Z κ₀ g₀ (j : Fin b), let c := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀
        ∀ x ∈ neckInterior true (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)), X.R (c.qH j (c.YH j x)) ≤ Ks * (c.aH j * Real.cosh x.1))
    (scS : ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient, (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0)
          (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d)) (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) → ∀ κ₀ g₀ (r : Bool) (q : Pl),
        let T : ReferenceSheet := (genusZeroSheets hb hd hd1 r).toSheet (κ₀ r) (g₀ r)
        let G := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀
        filledDoublingA T.d < q.1 → T.outside (articleDoublingCutRadius (genusZeroOffsets hb) d) q → X.R (G.X r q) ≤ 2 * filledDoublingScale T.d q.1 ∧
          ∀ j, holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q ≤ 1 → X.R (G.X r q) ≤ Ks * (filledDoublingScale T.d q.1 * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q))
    (atlas : ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient,
        (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
        ∀ κ G, (∀ r j, sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).tF j < κ r j) →
        ((genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).IsBrokenAtlas (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
          (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) m (X.surface χ.χ α) (doublingEquiv b) ∧
        (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).CoversOnce (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) (X.surface χ.χ α) (doublingEquiv b)) ∧
        HasHalfCuts (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G) (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) (doublingEquiv b) e₀ R₀)
    (sol : GenusZeroSolvedOn hb χ ψ hα1 δ c0 flow CZ K1 ρ hd hd1 hR hF hH X) (hρ : 0 < ρ) (h1 : 8 * ρ * Ks ≤ μ * m) (h2 : 4 * ρ ≤ μ) (h3 : μ < η / 2) (h4 : ρ ≤ c₁ * articleDoublingCutRadius (genusZeroOffsets hb) d) : HasMinimalHeight χ.χ α α δ μ X := by
  obtain ⟨Z, z1, z2, -, κ, G, -, g2, g3, 𝔯, h𝔯, K, r1, fam, dis, -, D, hD, x, ⟨hx, pj, y, im, y0⟩, z0, -⟩ := sol
  obtain ⟨⟨at_, one⟩, cuts⟩ := atlas Z z1 z2 κ G g3
  obtain ⟨⟨-, -, -, -, -, -, -, hRs, -⟩, -, top⟩ := hX
  obtain ⟨ν, hν, -⟩ := top.2.2.2.2.2.2.2.2.2
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.1 hY
  have F : FlowSetting (X.surface χ.χ α) ν η V flow := ⟨fl, hflow, hV, hν, smooth⟩
  have rp : ∀ Y ∈ X.surface χ.χ α, 0 < X.R Y := fun Y hY => (hRs.1 Y hY).2
  have rc : ∀ Y ∈ X.surface χ.χ α, ContinuousWithinAt X.R (X.surface χ.χ α) Y := fun Y hY => ((hRs.1 Y hY).1.contDiffWithinAt hY).continuousWithinAt
  have sc := scaleBounds_of_open at_ rc K2 (scN Z κ G) (scS Z z1 z2 κ G)
  have r0 : ∀ r p, filledDoublingA ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).d < p.1 → ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).outside (articleDoublingCutRadius (genusZeroOffsets hb) d) p →
      𝔯 r (sheetJetPoint (filledDoublingA ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).d) p) ≠ 0 := fun r p _ o =>
    ((fam.scale r).pos ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).pole.le ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).le_half (by norm_num) (one_pos.trans_le (fam.one_le_K r)) (Atlas.hole_pos at_ r) fun j => by
      rw [centreDist_sheetJetPoint _ _ o.1]; exact (o.2 j).le).ne'
  have ηp : 0 < η := fl.1
  have main := broken_global_height HC compat small F hD hα hδ.le hδ1.le im y0 at_ one cuts g2 g3 dis r0 pj z0 hρ hx rp sc h1 h2 (by linarith) h4
  have ag := broken_agrees hD im y0
  have or := broken_oriented compat at_ cuts
  refine ⟨ν, flow, _, main.1, fun i => ?_, hν, ⟨η, V, fl, hflow, fun Y hY N _ hN => hV Y N (ext Y hY) hN, h3⟩, main.2⟩
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have hs : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  have lp (j : Fin 0 ⊕ Fin b) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) := annulusRadius_pos hcc.1 hcc.2 _
  let t₀ := Real.artanh (realizationCriticalParameter d) + 2 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) / realizationCriticalParameter d
  have t0 : Real.artanh (realizationCriticalParameter d) ≤ t₀ := le_add_of_nonneg_right (div_nonneg (by positivity) hcc.1.le)
  have same (r : Bool) (q : Pl) (hq : t₀ < q.1) : genusZeroEnd b d (sideSheet (endSign r)) q = (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).X r q := by
    refine (gluedChart_away lp (doublingOuter_periodic (genusZeroNativeData b d) (sideSheet (endSign r))) (fun j => (z2 r j).1) (t0.trans hq.le) fun j => ?_).symm
    have k : 2 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) < ‖centreCoord (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) q‖ := by
      refine centreCoord_far (lp j) ?_
      rcases j with j | j
      · exact j.elim0
      · have e : annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) (.inr j)) = realizationCriticalParameter d := annulusRadius_boundary hcc.1 hcc.2
        rw [e]
        exact hq
    linarith
  have ends (r : Bool) := broken_end hν hα at_ one ag or r (same r)
  fin_cases i
  · have := ends false; simpa [sideSheet, endSign] using this
  · have := ends true; simpa [sideSheet, endSign, not_lt.mpr (zero_le_one' ℝ)] using this

/-- **thm:existence on the members of genus zero**: for all small `d` every member has a height with a minimal graph. -/
theorem genusZero_members_have_height {b : ℕ} [NeZero b] (hb : 1 ≤ b) (χ : ForceProfileCutoff) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : GenusZeroParameters} (hP : P.Admissible) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C₀ : ℝ) (N : ℕ), 0 < C₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ X : GenusZeroData b P.r d, GenusZeroMember χ.χ α P X → HasMinimalHeight χ.χ α α δ (C₀ * (d⁻¹ + |Real.log (genusZeroWaist b d)|) ^ N * genusZeroWaist b d ^ 2) X := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := genusZeroGamma_pos b
  obtain ⟨η, V, flow, fl, hflow, hV⟩ := exists_exterior_flow
  obtain ⟨ψ, M, hψ, h0, h1, h01, hM⟩ := exists_neck_cutoff
  obtain ⟨CZ, K1, C, N, hC, hCZ, sol⟩ := genusZero_member_projected fl hflow fl.1 hV χ hb hψ h0 h1 h01 hM hα hα1 hP hδ hδ1 one_pos
  obtain ⟨_, _, κ', Cg, _, _, hκ', hCg, geo⟩ := SteklovLean.Realization.Assembly.genusZero_member_geometry b hP ⟨χ.smooth, χ.even, χ.tsupport_subset, χ.nonneg, hm⟩ hα hα1 hδ1
  obtain ⟨m, hm0, cov⟩ := genusZero_coversOnce hb χ hψ h0 h1 hM hα hα1 hP hCZ
  obtain ⟨K₀, e₁, R₁, hK₀, he₁, hR₁, HC⟩ := halfCut_constants
  obtain ⟨e₂, R₂, he₂, hR₂, compat⟩ := exists_halfCutCompat
  obtain ⟨c₁, hc₁, small⟩ := cut_transverse hK₀ hm0
  have HC' : HalfCutConstants K₀ (min e₁ e₂) (min R₁ R₂) := fun T N X Z j θ a S s R h => HC T N X Z j θ a S s R (h.mono (min_le_left _ _) (min_le_left _ _))
  have compat' : HalfCutCompat (min e₁ e₂) (min R₁ R₂) := fun T N X Z j θ a S s R h => compat T N X Z j θ a S s R (h.mono (min_le_right _ _) (min_le_right _ _))
  have dp := hP.2.2.1.1
  let Kb := (20 + 10 / P.δ) * (1 + CZ)
  have k10 : 0 ≤ 10 / P.δ := by positivity
  have Kb20 : 20 ≤ Kb := by change 20 ≤ (20 + 10 / P.δ) * (1 + CZ); nlinarith [mul_nonneg k10 hCZ]
  let C₀ := 8 * C * Kb / m + 4 * C
  have C0 : 0 < C₀ := by have : 0 < Kb := by linarith
                         positivity
  have ηp : 0 < η := fl.1
  refine ⟨C₀, N + 1, C0, ?_⟩
  filter_upwards [sol, geo, cov, genusZero_isHalfCut hb χ (ψ := ψ) h1 (r₃ := P.r) (lt_min he₁ he₂) (lt_min hR₁ hR₂) hCZ, genusZero_half_scale hb χ hψ h0 h1 hM hα hα1 hP, genusZero_sheet_scale hb χ (ψ := ψ) hα hα1 hP (κ := κ') hδ.le hδ1.le CZ,
    genusZero_smooth_all b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hP.1 hP.2.1 dp hα hα1, waist_power gp (show 0 < min (η / 4) c₁ / C₀ by positivity) (N + 1) 0, waist_eventually_small gp one_pos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d sol geo cov cuts scN scS smooth sm1 sm2 (hd2 : d < 1 / 2) X hX
  obtain ⟨hd, hd1, hR, hF, hH, sol⟩ := sol
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have hs : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr ht
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have s1 : Real.sqrt (genusZeroWaist b d) ≤ 1 := sm2 _ le_rfl
  have s2 : Real.sqrt (genusZeroWaist b d) * ((d⁻¹ + |Real.log (genusZeroWaist b d)|) ^ (N + 1) * d⁻¹ ^ 0) ≤ min (η / 4) c₁ / C₀ := sm1 _ le_rfl
  obtain ⟨r0, r1, r2, r3, r4⟩ := height_sizes hC hm0 (by linarith : 0 ≤ Kb) rfl di1 ht s1 ηp hc₁ s2
  have L0 : 1 ≤ d⁻¹ + |Real.log (genusZeroWaist b d)| := di1.trans (le_add_of_nonneg_right (abs_nonneg _))
  have LK : Kb ≤ Kb * (d⁻¹ + |Real.log (genusZeroWaist b d)|) := le_mul_of_one_le_right (by linarith) L0
  obtain ⟨-, -, -, -, cur, err⟩ := geo X hX
  obtain ⟨ν, hν, -⟩ := hX.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨H, hH0⟩ := cur ν
  have norm := err ν H hν hH0
  refine genusZero_height_of_solved (Ks := Kb * (d⁻¹ + |Real.log (genusZeroWaist b d)|)) hb χ ψ hα hα1 hδ hδ1 fl hflow hV HC' compat' small hd hd1 hd2 hR hF hH X hX (smooth X.a X.B X.v X.s X.R hX.1) (by linarith) ?_ ?_
    (fun Z z1 z2 κ G g3 => ⟨cov hd hd1 hR hH X hX Z z1 z2 κ G g3, fun c => ⟨Z c.2 c.1, _, rfl, cuts hd hd1 hR hH X.a X.B X.v Z z1 z2 κ G g3 c.1 c.2⟩⟩) (sol X hX) r0 r1 r2 r3 r4
  · intro Z κ₀ g₀ j c x hx
    refine (scN hd hd1 hH X hX Z κ₀ g₀ j x hx).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact mul_nonneg (mul_pos ht one_pos).le (Real.cosh_pos _).le
  · intro Z z1 z2 κ₀ g₀ r q T G hq o
    obtain ⟨a1, a2⟩ := scS hd hd1 X hX (by positivity) norm Z z1 z2 κ₀ g₀ r q ⟨hq, o.2⟩
    refine ⟨a1, fun j hj => (a2 j hj).trans ?_⟩
    have l0 : 0 < annulusRadius (realizationCriticalParameter d) q.1 := annulusRadius_pos hcc.1 hcc.2 _
    have h0' : 0 ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q := Real.sqrt_nonneg _
    have e : annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) ≤ 1 := by
      rcases j with j | j
      · exact j.elim0
      · exact (annulusRadius_boundary hcc.1 hcc.2).trans_le hcc.2.le
    have k : 1 + |CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|)| / (5 / 2 * Real.sqrt (genusZeroWaist b d)) ≤ (1 + CZ) * (d⁻¹ + |Real.log (genusZeroWaist b d)|) := by
      rw [abs_of_nonneg (by positivity), show CZ * (Real.sqrt (genusZeroWaist b d) * |Real.log (genusZeroWaist b d)|) / (5 / 2 * Real.sqrt (genusZeroWaist b d)) = 2 / 5 * (CZ * |Real.log (genusZeroWaist b d)|) by field_simp]
      nlinarith [mul_nonneg hCZ (abs_nonneg (Real.log (genusZeroWaist b d))), mul_nonneg hCZ (inv_pos.mpr hd).le]
    calc (20 + 10 / P.δ) * (1 + _) * (annulusRadius (realizationCriticalParameter d) q.1 * (_ * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q))
        ≤ (20 + 10 / P.δ) * ((1 + CZ) * (d⁻¹ + |Real.log (genusZeroWaist b d)|)) * (annulusRadius (realizationCriticalParameter d) q.1 * (1 * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left k (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e h0') l0.le) (mul_nonneg l0.le (mul_nonneg (annulusRadius_pos hcc.1 hcc.2 _).le h0')) (by positivity)
      _ = Kb * (d⁻¹ + |Real.log (genusZeroWaist b d)|) * (annulusRadius (realizationCriticalParameter d) q.1 * holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q) := by ring

/-- **thm:existence for genus zero**, for every number `b ≥ 1` of boundary components. -/
theorem genusZeroHeights_all (b : ℕ) [NeZero b] : genusZeroHeights b := by
  obtain ⟨χ⟩ := exists_forceProfileCutoff
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  let α : ℝ≥0 := 1 / 2
  have eα : (α : ℝ) = 1 / 2 := by simp [α]
  have hα : 0 < (α : ℝ) := by rw [eα]; norm_num
  have hα1 : (α : ℝ) < 1 := by rw [eα]; norm_num
  have pr : SteklovLean.Realization.Assembly.profile χ.χ := ⟨χ.smooth, χ.even, χ.tsupport_subset, χ.nonneg, hm⟩
  obtain ⟨P, hP, ex⟩ := SteklovLean.Realization.Assembly.genusZero_members_exist b hα hα1 pr
  obtain ⟨C₀, N, hC₀, main⟩ := genusZero_members_have_height (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)) χ hα hα1 hP (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  refine ⟨χ.χ, α, P, α, 1 / 2, C₀, N, pr, ⟨hα, hα1⟩, hP, ⟨hα, hα1⟩, ⟨by norm_num, by norm_num⟩, hC₀, ?_⟩
  filter_upwards [ex, main] with d ⟨X, hX⟩ main
  exact ⟨X, hX, main X hX⟩


end Steklov.Realization.Nonlinear
