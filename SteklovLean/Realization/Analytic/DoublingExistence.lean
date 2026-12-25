module

public import SteklovLean.Realization.Analytic.ContinuousDoublings
public import SteklovLean.Realization.Analytic.ForceProfileCutoffExists
public import SteklovLean.Realization.Analytic.MemberHeight
public import SteklovLean.Realization.Analytic.MixedSymmetry
public import SteklovLean.Realization.Assembly.MainConditional

@[expose] public section

/-! **thm:existence for the doublings with `γ, b ≥ 1`.** `doublingHeights_all`: for all small `d` there is a force `F` with `‖F‖ ≤ d²` and a doubling of the family with this force that has a height with all properties of thm:existence.
The force is found from the continuous family of solutions `(u F, z F)` of the projected equation: `z F` is continuous and symmetric, so `z F = 0` for some `F` (`doubling_balanced_coefficients`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_658b42a1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem neckDNThreshold_positive : 0 < neckDNThreshold := one_pos.trans_le (firstDNThreshold_one_le.trans (firstDNThreshold_le_neckDN le_rfl))

/-- The scale functions are positive outside the holes. -/
theorem reference_scale_pos {I : Type} {T : I → ReferenceSheet} {R C Λ0 K1 X : ℝ} (hR : 0 < R) {N0 : ℕ} {K r1 : I → ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} (hC : 0 < C) (fam : IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯) (i : I) (q : ℝ × ℝ) (hq : (T i).outside R q) :
    0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q) := by
  refine (fam.scale i).pos (T i).pole.le (T i).le_half hC (by linarith [fam.one_le_K i]) (fun j => (SheetHeightData.mk (T i) R hR 1 0).hole_pos j) fun j => ?_
  rw [centreDist_sheetJetPoint _ _ hq.1]
  exact (hq.2 j).le

/-- The centres `i` and `-i` of the full bridges have the same distance to the origin. -/
theorem centre_norm_negIndex {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} (z : AdmissibleCriticalDoublingCoordinates γ b d) (e : Fin γ) :
    ‖annulusCylinderPosition (realizationCriticalParameter d) ((ForceBallField.referenceData γ b d z).fullPole (residue γ (negIndex γ e))).val‖ = ‖annulusCylinderPosition (realizationCriticalParameter d) ((ForceBallField.referenceData γ b d z).fullPole (residue γ e)).val‖ := by
  obtain ⟨-, -, h3, -, -⟩ := referenceData_reflected z
  rw [residue_negIndex, h3]
  exact (congrArg norm (position_reflected _ _)).trans (mirrorIso.norm_map _)

variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}

/-- **The coefficients of the solutions of the family are symmetric.** -/
theorem DoublingPair.symmetric (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k') {η : ℝ} {V : Set Phase} (fl : auxiliaryFlow η V flow) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (sym : ∀ F r p, 𝓠.𝔯 F r (cylReflect 0 p) = 𝓠.𝔯 F r p) (F : ForceBall γ b d)
    (mir : ((𝓠.high.W F).charts χ.χ ψ α' δ').IsAxisMirror (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)) (doublingSheetBase γ b hd hd1 α' δ').R mirrorIso (negIndex γ) (negIndex b) (fun _ => negIndex γ) (fun _ => negIndex b))
    (ext : ((𝓠.high.W F).charts χ.χ ψ α' δ').AreImmersedOutside (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)) (doublingSheetBase γ b hd hd1 α' δ').R)
    (far : CutsApart (fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F r)).T) (doublingSheetBase γ b hd hd1 α' δ').R) (hδ : 0 ≤ δ') {u : 𝓠.high.Heights F} (small : 2 * ‖u‖ < η) (sol : 𝓠.high.IsSolution flow F u) (ju : ∃ y, 𝓠.high.IsImage F u y ∧ y.2.2 = 0)
    (un : 𝓠.high.HasUniqueReflection sym flow F u) : (∀ e, u.1.2.1 (negIndex γ e) = Steklov.Realization.Analytic.Neck.coefficientReflect (u.1.2.1 e)) ∧ ∀ e, u.1.2.2.2 (negIndex b e) = -u.1.2.2.2 e := by
  obtain ⟨u', h, comm, un⟩ := un
  exact coefficients_symmetric (𝓠.reads' F) fl hV mirrorIso_reversing SteklovLean.Realization.Flux.mirror_mirror (doubling_reflection hd hd1 α' δ' (𝓠.high.W F).hz (𝓠.high.W F).κ (𝓠.high.W F).G) (sym F) mir ext (fun e => centre_norm_negIndex (𝓠.S F).X.z e) far hδ
    (fun _ => filledDoublingA_nonneg hd1) small h comm sol ju un

/-- The scale functions of the family are positive outside the holes. -/
theorem DoublingPair.scale_pos (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k') (F : ForceBall γ b d) (s : Bool) (p : Pl) (hp : ((doublingSheetBase γ b hd hd1 α' δ').sheet (𝓠.high.marks F s)).T.outside (doublingSheetBase γ b hd hd1 α' δ').R p) :
    0 < 𝓠.𝔯 F s (sheetJetPoint (filledDoublingA d) p) := by
  obtain ⟨K, r1, fam⟩ := 𝓠.scale F
  exact reference_scale_pos (doublingSheetBase γ b hd hd1 α δ).pos (by norm_num) fam s p hp

/-- The collar pieces of both kinds of a charted doubling, with the common constant. -/
def CollarPiecesOf {F : IndependentDoublingForces γ b} (S : ChartedDoubling γ b P hc hc1 flow χ.χ α' C₂ ρh Qh C₅ ρf Qf F) : Prop :=
  ∀ s, CollarPieces (max C₂ C₅ * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| * d⁻¹ ^ 10)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt (referenceWaist γ b d)) (sheetTau (β := b) (matchedHeights S.X.A)) (mixAngle (matchedFullAngles S.X.A) (matchedHalfAngles S.X.A))
    (doublingOuter d (referenceWaist γ b d) S.X.A (sideSheet (endSign s))) (Sum.elim (S.ZF s) (S.ZH s))

/-- The heights of the solutions of the family. -/
theorem DoublingPair.solved (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k') (F : ForceBall γ b d) {ρ S ε S' ε' μ : ℝ} (h : doublingMemberSolved (𝓠.S F).X F.1 flow χ ψ hα1' δ' (max C₂ C₅) ρ S ε S' ε' μ k')
    (pieces : CollarPiecesOf (𝓠.S F)) {u : 𝓠.high.Heights F} (small : ‖u‖ ≤ ρ) (sol : 𝓠.high.IsSolution flow F u) (ju : ∃ y, 𝓠.high.IsImage F u y ∧ y.2.2 = 0) : SolvedMember (𝓠.S F).X flow χ.χ α' δ' S ε S' ε' μ u.1.2.1 u.1.2.2.2 :=
  (h hd hd1 (doublingSheetBase γ b hd hd1 α' δ').pos (𝓠.hF F) (𝓠.hH F) (𝓠.S F).ZF (𝓠.S F).ZH (fun r j => ((𝓠.S F).goodF r j).2.2.1.mono (referenceWaist_pos (γ := γ) (b := b) d).le (le_max_right C₂ C₅)) (fun r j => ((𝓠.S F).goodH r j).2.1.mono (referenceWaist_pos (γ := γ) (b := b) d).le (le_max_left C₂ C₅))
    pieces (𝓠.κ' F) (𝓠.G' F) (𝓠.rad' F) c0 (𝓠.𝔯 F) (𝓠.h𝔯 F) (𝓠.scale_pos F) (𝓠.D' F) (𝓠.reads' F) u small sol ju).1

/-- **thm:existence for the doublings with `γ, b ≥ 1`.** -/
theorem doublingHeights_all (γ b : ℕ) [NeZero γ] [NeZero b] : doublingHeights γ b := by
  obtain ⟨χ⟩ := exists_forceProfileCutoff
  obtain ⟨η, V, flow, fl, hflow, hV⟩ := exists_exterior_flow
  obtain ⟨ψ, M, hψ, h0, h1, h01, hM⟩ := exists_neck_cutoff
  have hη : 0 < η := fl.1
  let α : ℝ≥0 := 1 / 4
  let α' : ℝ≥0 := 1 / 2
  have eα : (α : ℝ) = 1 / 4 := by simp [α]
  have eα' : (α' : ℝ) = 1 / 2 := by simp [α']
  have hα : 0 < (α : ℝ) := by rw [eα]; norm_num
  have hα1 : (α : ℝ) < 1 := by rw [eα]; norm_num
  have hα' : 0 < (α' : ℝ) := by rw [eα']; norm_num
  have hα1' : (α' : ℝ) < 1 := by rw [eα']; norm_num
  have hαα : α < α' := by rw [← NNReal.coe_lt_coe, eα, eα']; norm_num
  have δ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have δ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hχ := profile_cutoff χ
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨P, hP, C₂, ρh, Qh, C₅, ρf, Qf, K1, Cs, Cx, N, k, k', Nx, ⟨hC₂, hCs, _⟩, family⟩ := exists_continuous_doublings fl hflow hη hV γ b χ hψ h0 h1 hM hα hα1 hα1' hαα (δ := 1 / 4) (δ' := 1 / 2) (by norm_num) (by norm_num) δ1 (c0 := 1) one_pos
  have hCZ : 0 < max C₂ C₅ := lt_max_of_lt_left hC₂
  obtain ⟨C₀, hC₀, heights⟩ := doubling_member_height fl hflow hη hV γ b χ hψ h0 h1 hM hα' hα1' hP δ0 δ1 (max C₂ C₅) hCs N k'
  obtain ⟨S, ε, S', ε', c1, c2, balance⟩ := doubling_balanced_coefficients γ b hχ hα' hα1' hP C₀ N hC₀
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  refine ⟨χ.χ, α', P, α', 1 / 2, C₀, N, hχ, ⟨hα', hα1'⟩, hP, ⟨hα', hα1'⟩, ⟨δ0, δ1⟩, hC₀, ?_⟩
  filter_upwards [family, heights S ε S' ε' c1.2 c2.2, balance, win, waist_eventually gp large, ChartedDoubling.exists_immersed γ b χ hψ h0 h1 hM flow hα' hα1' hP (C₅ := C₅) hC₂ ρh Qh ρf Qf, doubling_cutsApart γ b,
    matchedCharts_isAxisMirror γ b χ.smooth χ.even χ.tsupport_subset χ.nonneg hχ.2.2.2.2 h01 hα' hα1' P.K P.L P.r hCZ, waist_eventually_small gp one_pos, StackOuter.waist_power gp (show 0 < min (η / 2 / 2) (1 * (5 / 2)) / Cs by positivity) N 0]
    with d family heights balance win lg imm far mir sm1 sm2
  obtain ⟨hd, hd1, hc, hc1, 𝓠, sym, u, x, h, un, -⟩ := family
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  have R0 : 0 < 5 / 2 * Real.sqrt (referenceWaist γ b d) := mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)
  have mem (F) := (𝓠.S F).member
  have hz (F) := (mem F).2.1.1
  have small (F) : 2 * ‖u F‖ < η := by
    have hv := (win F.1 (nF F) _ (hz F)).1
    have s2 : Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ^ N ≤ min (η / 2 / 2) (1 * (5 / 2)) / Cs := by
      have := sm2 _ hv
      simp only [pow_zero, mul_one] at this
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (Real.sqrt_nonneg _)) this
      change |Real.log (referenceWaist γ b d)| ≤ d⁻¹ + |Real.log (referenceWaist γ b d)|
      linarith
    have q1 := (radius_small hCs ht (abs_nonneg _) (sm1 _ hv) s2 (half_pos hη)).1
    linarith [h.bound F]
  have symm (F) := 𝓠.symmetric fl hV sym F
    (mir hd hd1 hc hc1 F.1 (nF F) (𝓠.S F).X.z (hz F) (fun e => neckDNThreshold_positive.trans_le (𝓠.hF F e)) (fun e => neckDNThreshold_positive.trans_le (𝓠.hH F e)) (𝓠.S F).X.h (𝓠.S F).X.a (𝓠.S F).X.B (𝓠.S F).X.gap (𝓠.S F).X.V (𝓠.S F).X.v (mem F).2.1.2.2.1 (mem F).2.1.2.2.2.1 (𝓠.S F).ZF (𝓠.S F).ZH
      (𝓠.high.W F).graphF (𝓠.high.W F).graphH (𝓠.κ' F) (𝓠.G' F))
    (imm hd hd1 hc hc1 F.1 (nF F) (𝓠.S F) k' (𝓠.κ' F) (𝓠.G' F) (𝓠.rad' F) (𝓠.hF F) (𝓠.hH F) _) (far hd hd1 F.1 (nF F) _ (hz F) (𝓠.κ' F) (𝓠.G' F) α' _) δ0.le (small F) (h.solution F) (h.jumps F) (un F)
  have solved (F) : SolvedMember (𝓠.S F).X flow χ.χ α' (1 / 2) S ε S' ε' (heightSize γ b C₀ N d) (u F).1.2.1 (u F).1.2.2.2 :=
    𝓠.solved F (heights F.1 (nF F) (𝓠.S F).X (mem F)) (collarPieces_of_both hC₂ ht.le (lg _ (win F.1 (nF F) _ (hz F)).1) di1 ((win F.1 (nF F) _ (hz F)).2.2.2.2.1) (𝓠.S F).goodF (𝓠.S F).goodH) (h.bound F) (h.solution F) (h.jumps F)
  obtain ⟨F, z1, z2⟩ := balance (fun F => (𝓠.S F).X) mem (fun F => (u F).1.2.1) (fun F => (u F).1.2.2.2) h.zF h.zH (fun F => (symm F).1) (fun F => (symm F).2) (fun F => (solved F).1)
  obtain ⟨ν, w, hw⟩ := (solved F).2 z1 z2
  exact ⟨F.1, nF F, (𝓠.S F).X, mem F, ν, flow, w, hw⟩


end Steklov.Realization.Analytic
