module

public import SteklovLean.Realization.Nonlinear.HalfNeckSources

@[expose] public section

/-! **The scale of the surface on the half necks** is at most ten times the scale `a cosh σ` of the neck: `genusZero_half_scale` for the members of the family of genus zero. -/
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
local instance localInstance_dc672035_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M₀ : ℝ}
  (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M₀) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1)
include hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1

/-- **The scale of the surface on a half neck.** -/
theorem half_neck_scale : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), HalfNeckInput χ α K r₀ t D s η S B' v → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (R : ExteriorAmbient → ℝ),
    D.hasScale (Real.sqrt t) (R ∘ Q) → ∀ x ∈ neckInterior true S, R (Q (bridgeNeck ψ S (Real.sqrt t) D x)) ≤ 10 * (D.a * Real.cosh x.1) := by
  obtain ⟨Λ, hΛ, ratio⟩ := half_neck_ratio (L := 9) (by norm_num)
  filter_upwards [half_neck_near hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, half_neck_piece hc he hs hn hm hψ h0 h1 hM hK hr₀ ha ha1, neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < 1 / 4 by norm_num))] with t near₀ piece₀ size ht small
  intro D s η S B' v I Q R sc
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

/-- **The scale of the surface on the half necks of the doublings.** -/
theorem half_necks_scale_family {U J : Type} [Fintype U] [Fintype J] {G₀ : ℝ} {Fm : DoublingDataFamily U J} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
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
        HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (R : ExteriorAmbient → ℝ), D.hasScale (Real.sqrt τ) (R ∘ Q) → ∀ x ∈ neckInterior true S,
          R (Q (neckPiece true χ ψ S a k 0 c (uncurry B) (fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) x)) ≤ 10 * (a * Real.cosh x.1) := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  have bh := half_neck_scale hc he hs hn hm hψ h0 h1 hM hN hr₂ ha ha1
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
  intro j B v hdata outer a k c D E S hS hcut Q R sc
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
  exact (bh _ hv).1 D 0 _ S B' v I Q R sc

/-- **The scale of the members of the family of genus zero on their half necks.** -/
theorem genusZero_half_scale {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d), SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X →
      ∀ Z κ₀ g₀ (j : Fin b), let c := genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ₀ g₀
        ∀ x ∈ neckInterior true (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)), X.R (c.qH j (c.YH j x)) ≤ 10 * (c.aH j * Real.cosh x.1) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have neckH := half_necks_scale_family (genusZero_doublingFamily b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := P.K) hα hα1
  filter_upwards [neckH, genusZero_half_edgeData b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hP.1 hP.2.1 hα hα1, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), waist_eventually_small (genusZeroGamma_pos b) (show (0 : ℝ) < 1 by norm_num)]
    with d neckH edge (hd2 : d < 1 / 2) small hd hd1 lH X hX Z κ₀ g₀ j c
  set S := articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j) with eS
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
    rw [eS, articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
    change genusZeroWaist b d * 1 * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt (genusZeroWaist b d) / (genusZeroWaist b d * 1))) = _
    rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
    rw [le_div_iff₀ ht]
    nlinarith only [sq, s1, hρ]
  have inH : range ((X.D χ.χ α).patch X.a (residue b j)) ⊆ X.surface χ.χ α := fun Y hY => .inr (mem_iUnion.mpr ⟨.inr (residue b j), hY⟩)
  have sR : ∀ Y ∈ range ((X.D χ.χ α).patch X.a (residue b j)), X.R Y = X.s (.inr (residue b j)) Y := hR.2.1 (.inr (residue b j))
  have sc' : ((X.D χ.χ α).chartBridge X.a (residue b j)).hasScale (Real.sqrt (genusZeroWaist b d)) (X.R ∘ halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j))) :=
    hasScale_congr edge.valid hρ sc fun Y hY => sR _ (pr.ge (mem_image_of_mem _ hY))
  have pr' := pr.ge
  change (forcedHalfInputs _ _ _ _ _ _ _).chartBridge X.a (residue b j) = (X.D χ.χ α).chartBridge X.a (residue b j) at eD
  change HalfEdgeData ((X.D χ.χ α).chartBridge X.a (residue b j)) _ at edge
  rw [← eD] at edge sc' pr'
  exact neckH _ _ ⟨rfl, rfl⟩ (residue b j) _ _ dataH (X.a.outerData (residue b j)) edge S (neckDN_pos (lH j)) hcosh (halfFrame _ ((genusZeroNativeData b d).boundaryAngle (residue b j))) X.R sc'


end Steklov.Realization.Nonlinear
