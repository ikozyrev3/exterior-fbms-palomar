module

public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Nonlinear.HalfNeckFamilies
public import SteklovLean.Realization.Nonlinear.HalfNeckInitial

@[expose] public section

/-! **The initial error on the half necks of the constructed doublings**: `half_necks_source_family` for the families of data of the doublings, `genusZero_half_sources` for the members of the common family of genus zero. -/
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
local instance localInstance_c47ce40d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **The initial error on the half necks of the doublings**, for every surface that contains the placed half bridge. -/
theorem half_necks_source_family {U J : Type} [Fintype U] [Fintype J] {G₀ : ℝ} {Fm : DoublingDataFamily U J} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) {a₀ : ℝ≥0} (ea : (a₀ : ℝ) = α) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : J) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        let D := halfBridgeOf χ a c B v outer
        HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ {η₀ : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η₀ V β →
        (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ}, unitNormalOn N ν → (∀ Y ∈ N, curvatureAt N (ν Y) Y (H Y)) → (∀ Y ∈ N, 1 ≤ ‖Y‖) →
        (∀ Y ∈ N, 0 < R Y) → D.hasScale (Real.sqrt τ) (R ∘ Q) → ∀ {b₀ : ℝ}, 0 ≤ b₀ → (∀ X ∈ Q '' range (D.rectangle (Real.sqrt τ)), sourceBoundAt N (R X) α κ b₀ (fun Y => W Y * R Y ^ 2 * H Y) X) →
          ∃ g : HalfAngularSource S a₀, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 →
            values g p = chartCurvature β (fun x => Q (neckPiece true χ ψ S a k 0 c (uncurry B) (fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) x)) (a * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ C * b₀ := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C₀, hC₀, bh⟩ := half_neck_source hc he hs hn hm hψ h0 h1 hM hN hr₂ ha ha1 ea hκ
  refine ⟨C₀, hC₀, ?_⟩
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
  intro η₀ V β fl hV ν H R hν hH ext hR sc b₀ hb src
  exact (bh _ hv).1 D 0 _ S B' v I Q M' hQ fl hV hν hH ext hR sc hb src

/-- The conditions on the scale of a half bridge depend only on its values on the bridge. -/
theorem hasScale_congr {D : StackHalfBridge} {ρ : ℝ} {s s' : ExteriorAmbient → ℝ} (hv : D.valid ρ) (hρ : 0 < ρ) (h : D.hasScale ρ s) (e : EqOn s' s (range (D.rectangle ρ))) : D.hasScale ρ s' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun X hX => ?_, fun X hX q => (e hX).trans (h2 X hX q), fun p hp => ⟨(h3 p hp).1, (e (h3 p hp).1).trans (h3 p hp).2⟩, fun d hd x hx => ?_⟩
  · obtain ⟨⟨G, G1, G2⟩, b⟩ := h1 X hX
    refine ⟨⟨G, G1, ?_⟩, by rw [e hX]; exact b⟩
    filter_upwards [G2, self_mem_nhdsWithin] with Y q hY using (e hY).trans q
  · have r0 : ρ ≤ flatRadius x := Real.le_sqrt_of_sq_le hx.2.1
    have r1 : flatRadius x ≤ 4 * ρ := Real.sqrt_le_iff.mpr ⟨by positivity, hx.2.2⟩
    have m : collarGraph D ρ d x ∈ range (D.rectangle ρ) := collar_mem_rectangle hv hρ (by rcases hd with rfl | rfl <;> norm_num) ⟨hx.1, hv.2.1.2.2.2.trans r0, r1⟩
    exact (e m).trans (h4 d hd x hx)

/-- **The initial error on the half necks of the members of the family of genus zero.** `B` is a bound of `q = Ω R² H` in the norm of the source space of the constructed surface. -/
theorem genusZero_half_sources {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ) (δ' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d), SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X →
      ∀ {η₀ : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ V flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn (X.surface χ.χ α) ν → (∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H Y)) → ∀ {B : ℝ}, 0 ≤ B →
      doublingNormLE (genusZeroNativeData b d) (genusZeroWaist b d) d (X.Q χ.χ α) X.R α κ δ' B (fun Y => W Y * X.R Y ^ 2 * H Y) → ∀ Z κ₀ g₀ (j : Fin b),
        let c := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀
        let S := articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)
        ∃ g : HalfAngularSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values g p = chartCurvature flow (fun x => 0 + c.qH j (c.YH j x)) (c.aH j * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ C * B := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨C, hC, neckH⟩ := half_necks_source_family (genusZero_doublingFamily b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := P.K) hα hα1 rfl hκ
  refine ⟨C, hC, ?_⟩
  filter_upwards [neckH, genusZero_half_edgeData b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hP.1 hP.2.1 hα hα1, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), waist_eventually_small (genusZeroGamma_pos b) (show (0 : ℝ) < 1 by norm_num)]
    with d neckH edge (hd2 : d < 1 / 2) small hd hd1 lH X hX η₀ V flow fl hV ν H hν hH B hB norm Z κ₀ g₀ j c S
  obtain ⟨⟨hf, hk, hD, emb, hq, hatt, hs, hR, apart⟩, -, top⟩ := hX
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have hρ : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have s1 : Real.sqrt (genusZeroWaist b d) ≤ 1 := small _ le_rfl
  have edge := edge X.a X.B X.v hf hk hD (residue b j)
  have dataH := genusZero_forcedHalfData ⟨hd, hd2⟩ hf hk X.a hD (residue b j)
  have eD := congrArg (fun D : HalfInputs (ZMod b) => D.chartBridge X.a (residue b j)) (genusZero_forcedInputs b ⟨hd, hd2⟩ α X.B X.v χ.χ)
  have sc := (hs (residue b j)).2.2
  have pr := HalfInputs.patch_range (X.D χ.χ α) X.a (residue b j)
  have hcosh : genusZeroWaist b d * (genusZeroNativeData b d).boundaryWeight (residue b j) * Real.cosh S = 5 / 2 * Real.sqrt (genusZeroWaist b d) := by
    simp only [S]
    rw [articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
    change genusZeroWaist b d * 1 * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt (genusZeroWaist b d) / (genusZeroWaist b d * 1))) = _
    rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
    rw [le_div_iff₀ ht]
    nlinarith only [sq, s1, hρ]
  have inH : range ((X.D χ.χ α).patch X.a (residue b j)) ⊆ X.surface χ.χ α := fun Y hY => .inr (mem_iUnion.mpr ⟨.inr (residue b j), hY⟩)
  have sR : ∀ Y ∈ range ((X.D χ.χ α).patch X.a (residue b j)), X.R Y = X.s (.inr (residue b j)) Y := hR.2.1 (.inr (residue b j))
  have src : ∀ Y ∈ range ((X.D χ.χ α).patch X.a (residue b j)), sourceBoundAt (X.surface χ.χ α) (X.R Y) α κ B (fun Y => W Y * X.R Y ^ 2 * H Y) Y := norm.1 (.inr (residue b j))
  have sc' : ((X.D χ.χ α).chartBridge X.a (residue b j)).hasScale (Real.sqrt (genusZeroWaist b d)) (X.R ∘ halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j))) :=
    hasScale_congr edge.valid hρ sc fun Y hY => sR _ (pr.ge (mem_image_of_mem _ hY))
  have pr' := pr.ge
  change (forcedHalfInputs _ _ _ _ _ _ _).chartBridge X.a (residue b j) = (X.D χ.χ α).chartBridge X.a (residue b j) at eD
  change HalfEdgeData ((X.D χ.χ α).chartBridge X.a (residue b j)) _ at edge
  rw [← eD] at edge sc' pr'
  have z0 : (fun x => 0 + c.qH j (c.YH j x)) = fun x => c.qH j (c.YH j x) := funext fun x => zero_add _
  rw [z0]
  exact neckH _ _ ⟨rfl, rfl⟩ (residue b j) _ _ dataH (X.a.outerData (residue b j)) edge S (neckDN_pos (lH j)) hcosh (halfFrame _ ((genusZeroNativeData b d).boundaryAngle (residue b j))) (X.surface χ.χ α) (pr'.trans inH)
    fl hV hν hH (fun Y hY => top.1 hY) (fun Y hY => (hR.1 Y hY).2) sc' hB fun Y hY => src Y (pr' hY)


end Steklov.Realization.Nonlinear
