module

public import SteklovLean.Realization.Analytic.MatchedGlued
public import SteklovLean.Realization.Assembly.FullNeckInitial
public import SteklovLean.Realization.Nonlinear.HalfNeckSources

@[expose] public section

/-! **The initial error of the doublings with `γ, b ≥ 1`** on the half necks, on the full necks and on the two sheets, for every member of the common family: it is an element of the source spaces, with norm bounded by the bound of `q = Ω R² H` in the norm of
the surface, up to a power of `d⁻¹` on the sheets. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_2f6ee4e7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **The initial error on the half necks.** -/
theorem doubling_half_sources (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ) (δ' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      (∀ e, neckDNThreshold ≤ (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inr e)) →
      ∀ {η₀ : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ V flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn (X.surface χ.χ α) ν → (∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H Y)) → ∀ {B : ℝ}, 0 ≤ B →
      doublingNormLE X.A (referenceWaist γ b d) d (X.Q χ.χ α) X.R α κ δ' B (fun Y => W Y * X.R Y ^ 2 * H Y) → ∀ ZF ZH κ₀ g₀ (j : Fin b),
        let c := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ₀ g₀
        let S := (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inr j)
        ∃ g : HalfAngularSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values g p = chartCurvature flow (fun x => 0 + c.qH j (c.YH j x)) (c.aH j * Real.cosh p.1.1) (fun _ => 0) (p.1.1, p.2.1)) ∧ ‖g‖ ≤ C * B := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr, hK, hL, -, -⟩ := hP
  obtain ⟨C, hC, neckH⟩ := half_necks_source_family (matched_doublingFamily γ b) χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (K' := P.L) hα hα1 rfl hκ
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [neckH, matched_half_edgeData γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hr hL hα hα1, reference_weights γ b, win, waist_eventually_small gp (show (0 : ℝ) < 1 / 100 by norm_num)]
    with d neckH edge wts win small hd hd1 F hF X hX lH η₀ V flow fl hV ν H hν hH B hB norm ZF ZH κ₀ g₀ j c S
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩, -, top⟩ := hX
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt (referenceWaist γ b d) := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have s1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / 100 := small _ (win F hF X.z hz).1
  obtain ⟨-, wH⟩ := wts F hF X.z hz
  have edge := edge F hF X.z hz X.a X.V X.v dataH hD (residue b j)
  have pr := HalfInputs.patch_range (X.D χ.χ α) X.a (residue b j)
  have fam : matchedFamily γ b d X.A (doublingVarsigma (input γ b (branchRadius γ b) d 0)) := ⟨⟨F, X.z, hF, hz, rfl⟩, rfl⟩
  have hcosh : referenceWaist γ b d * X.A.boundaryWeight (residue b j) * Real.cosh S = 5 / 2 * Real.sqrt (referenceWaist γ b d) := by
    have e : S = _ := normalizedData_len hd F X.z hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s1, hρ, sq])
  have inH : range ((X.D χ.χ α).patch X.a (residue b j)) ⊆ X.surface χ.χ α := fun Y hY => .inr (mem_iUnion.mpr ⟨.inr (residue b j), hY⟩)
  have sR : ∀ Y ∈ range ((X.D χ.χ α).patch X.a (residue b j)), X.R Y = X.s (.inr (residue b j)) Y := hRs.2.1 (.inr (residue b j))
  have src : ∀ Y ∈ range ((X.D χ.χ α).patch X.a (residue b j)), sourceBoundAt (X.surface χ.χ α) (X.R Y) α κ B (fun Y => W Y * X.R Y ^ 2 * H Y) Y := norm.1 (.inr (residue b j))
  have sc' : ((X.D χ.χ α).chartBridge X.a (residue b j)).hasScale (Real.sqrt (referenceWaist γ b d)) (X.R ∘ halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j))) :=
    hasScale_congr edge.valid hρ (sH (residue b j)).2.2 fun Y hY => sR _ (pr.ge (mem_image_of_mem _ hY))
  have z0 : (fun x => 0 + c.qH j (c.YH j x)) = fun x => c.qH j (c.YH j x) := funext fun x => zero_add _
  rw [z0]
  exact neckH _ _ fam (residue b j) _ _ (dataH _) (X.a.outerData (residue b j)) edge S (neckDN_pos (lH j)) hcosh (halfFrame _ (X.A.boundaryAngle (residue b j))) (X.surface χ.χ α) (pr.ge.trans inH)
    fl hV hν hH (fun Y hY => top.2.2.2.1.2.2.1 hY) (fun Y hY => (hRs.1 Y hY).2) sc' hB fun Y hY => src Y (pr.ge hY)

/-- **The initial error on the full necks.** -/
theorem doubling_full_sources (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ) (δ' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ.χ α P F X →
      (∀ e, neckDNThreshold ≤ (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inl e)) →
      ∀ {η₀ : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η₀ V flow → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
      unitNormalOn (X.surface χ.χ α) ν → (∀ Y ∈ X.surface χ.χ α, curvatureAt (X.surface χ.χ α) (ν Y) Y (H Y)) → ∀ {B : ℝ}, 0 ≤ B →
      doublingNormLE X.A (referenceWaist γ b d) d (X.Q χ.χ α) X.R α κ δ' B (fun Y => W Y * X.R Y ^ 2 * H Y) → ∀ ZF ZH κ₀ g₀ (j : Fin γ),
        let c := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ.χ ψ X.B X.gap X.V X.v ZF ZH κ₀ g₀
        let S := (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inl j)
        ∃ g : AngularSource S α, (∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values g (p, (φ : AddCircle (2 * Real.pi))) = chartCurvature flow (fun x => c.pF j + c.qF j (c.YF j x)) (c.aF j * Real.cosh p.1) (fun _ => 0) (p.1, φ)) ∧ ‖g‖ ≤ C * B := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr, hK, hL, -, -⟩ := hP
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, full⟩ := doubling_full_data (ZMod γ) (ZMod b) hα hα1
  let N₀ := max 1 (max K₁ P.K)
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n1 : K₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n2' : P.K ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C, hC, bf⟩ := full_neck_source χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM hN hr₁ hα hα1 (a := α) rfl hκ
  have idf := full_interpolant_eq χ.smooth χ.even χ.tsupport_subset χ.nonneg hm (α := (α : ℝ)) hN hr₁
  obtain ⟨_, _, _, _, _, _, rings⟩ := matched_full_rings γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hK hα hα1
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [full, win, matched_centres γ b, waist_eventually gp (bf.and idf), waist_eventually gp (root_log_small he₁), rings, reference_weights γ b, waist_eventually_small gp (show (0 : ℝ) < 1 / 100 by norm_num)]
    with d full win cen bf small rings wts small' hd hd1 F hF X hX lF η₀ V flow fl hV ν H hν hH B hB norm ZF ZH κ₀ g₀ j c S
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD, hg, hq, hatt, sF, sH, hRs, apart⟩, -, top⟩ := hX
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt (referenceWaist γ b d) := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF X.z hz
  have s1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / 100 := small' _ hv
  obtain ⟨wF, -⟩ := wts F hF X.z hz
  have sm := (small _ hv).1
  have hdata := dataF (residue γ j)
  obtain ⟨⟨VV, _⟩, eP⟩ := rings F hF X.z hz X.hu X.hu1 X.h ho (residue γ j) _ _ hdata
  obtain ⟨B', k', eB, mid, _⟩ := full _ ht sm X.A hp (cen F hF X.z hz) hsep P.K (residue γ j) _ _ hdata
  have hcosh : referenceWaist γ b d * X.A.fullWeight (residue γ j) * Real.cosh S = 5 / 2 * Real.sqrt (referenceWaist γ b d) := by
    have e : S = _ := normalizedData_len hd F X.z hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, s1, hρ, sq])
  obtain ⟨hp', haτ, hβ', _, _, _, _, _, _, hgap, _⟩ := hdata
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient (curry (X.B (residue γ j))) = k' := traceFree_eq (B := curry (X.B (residue γ j))) (by positivity) eB mid
  obtain ⟨mQ, nQ⟩ := full_gap_ring ht (by linarith : 0 ≤ N₀) hp' hα hα1 (Jets.fullGapEstimate_mono n2' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc := hβ'.trans (mul_le_mul_of_nonneg_right n2 hp'.le)
  have mid' := middleGraph_mono n1 mid
  rw [← ek] at mid'
  let T := fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ.χ
  have eP' : fullPlace X.hu X.hu1 (X.A.fullPole (residue γ j)).val '' T.patch (Real.sqrt (referenceWaist γ b d)) = range (X.G χ.χ (residue γ j)) := eP.symm
  have inF : range (X.G χ.χ (residue γ j)) ⊆ X.surface χ.χ α := fun Y hY => .inr (mem_iUnion.mpr ⟨.inl (residue γ j), hY⟩)
  have mem (Y : ExteriorAmbient) (hY : Y ∈ T.patch (Real.sqrt (referenceWaist γ b d))) : fullPlace X.hu X.hu1 (X.A.fullPole (residue γ j)).val Y ∈ range (X.G χ.χ (residue γ j)) := eP' ▸ mem_image_of_mem _ hY
  have sR : ∀ Y ∈ range (X.G χ.χ (residue γ j)), X.R Y = X.s (.inl (residue γ j)) Y := hRs.2.1 (.inl (residue γ j))
  have src : ∀ Y ∈ range (X.G χ.χ (residue γ j)), sourceBoundAt (X.surface χ.χ α) (X.R Y) α κ B (fun Y => W Y * X.R Y ^ 2 * H Y) Y := norm.1 (.inl (residue γ j))
  have sc := fullScale_of_placed (sF (residue γ j)) VV eP'
  have sc' : FullScale T (Real.sqrt (referenceWaist γ b d)) (fun Y => X.R (fullPlace X.hu X.hu1 (X.A.fullPole (residue γ j)).val Y)) :=
    sc.congr VV (full_model_tailed X.h X.hu X.hu1 _ _ _ _ VV) fun Y hY => sR _ (mem Y hY)
  have I : FullNeckInput χ.χ α N r₁ (referenceWaist γ b d) T 0 _ S B' (pull (X.gap (residue γ j))) :=
    { cutoff := rfl, valid := VV, tailed := full_model_tailed X.h X.hu X.hu1 _ _ _ _ VV, waist := hat, slope := hbc, middle := eB, graph := mid', gapMem := mQ, gapNorm := nQ
      collar := fun sign hsg F T T2 x x1 x2 _ => (bf _ hv).2 _ _ _ _ 0 _ _ _ B' F hp' hat hbc eB mid' sign hsg (X.h.outer X.hu X.hu1 (residue γ j)) T T2 x x1 x2
      pos := neckDN_pos (lF j), cut := hcosh }
  exact (bf _ hv).1 T 0 _ S B' _ I (centrePoint X.A (.inl (residue γ j))) (fullAxesAt X.A X.hu X.hu1 (residue γ j)) (X.surface χ.χ α) (fun Y hY => inF (mem Y hY)) fl hV hν hH (fun Y hY => top.2.2.2.1.2.2.1 hY) (fun Y hY => (hRs.1 Y hY).2) sc' hB
    fun Y hY => src _ (mem Y hY)


end SteklovLean.Realization.Assembly
