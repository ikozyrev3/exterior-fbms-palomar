module

public import SteklovLean.Realization.Assembly.SolutionUnique
public import SteklovLean.Realization.Assembly.StackingPairExists
public import SteklovLean.Realization.Assembly.StackingSurfaceContinuity

@[expose] public section

/-! # The projected solutions on the stackings are continuous in the force

`exists_continuous_stackings` is the continuity of `(u(f), z(f))` of prop:projected for the stackings. Every surface of the family is a `StackingMember`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_63582efa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega


section polylog
/-- `f` is nonnegative and at most `c |log τ|^p` for small `τ`. -/
def PolyLog (f : ℝ → ℝ) : Prop := ∃ (c : ℝ) (p : ℕ), 0 ≤ c ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 ≤ f τ ∧ f τ ≤ c * |Real.log τ| ^ p

theorem log_large : ∀ᶠ τ : ℝ in 𝓝[>] 0, 1 ≤ |Real.log τ| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1

namespace PolyLog
variable {f g : ℝ → ℝ}
theorem const {c : ℝ} (hc : 0 ≤ c) : PolyLog fun _ => c := ⟨c, 0, hc, Eventually.of_forall fun _ => ⟨hc, by simp⟩⟩
theorem log : PolyLog fun τ => |Real.log τ| := ⟨1, 1, zero_le_one, Eventually.of_forall fun _ => ⟨abs_nonneg _, by simp⟩⟩
theorem mul (hf : PolyLog f) (hg : PolyLog g) : PolyLog fun τ => f τ * g τ := by
  obtain ⟨c, p, hc, hf⟩ := hf
  obtain ⟨c', p', hc', hg⟩ := hg
  refine ⟨c * c', p + p', mul_nonneg hc hc', ?_⟩
  filter_upwards [hf, hg] with τ hf hg
  exact ⟨mul_nonneg hf.1 hg.1, (mul_le_mul hf.2 hg.2 hg.1 (hf.1.trans hf.2)).trans_eq (by ring)⟩
theorem add (hf : PolyLog f) (hg : PolyLog g) : PolyLog fun τ => f τ + g τ := by
  obtain ⟨c, p, hc, hf⟩ := hf
  obtain ⟨c', p', hc', hg⟩ := hg
  refine ⟨c + c', p + p', add_nonneg hc hc', ?_⟩
  filter_upwards [hf, hg, log_large] with τ hf hg hl
  refine ⟨add_nonneg hf.1 hg.1, ?_⟩
  have a1 : c * |Real.log τ| ^ p ≤ c * |Real.log τ| ^ (p + p') := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_add_right _ _)) hc
  have a2 : c' * |Real.log τ| ^ p' ≤ c' * |Real.log τ| ^ (p + p') := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.le_add_left _ _)) hc'
  linarith [hf.2, hg.2]
theorem pow (hf : PolyLog f) (k : ℕ) : PolyLog fun τ => f τ ^ k := by
  induction k with
  | zero => simpa using const zero_le_one
  | succ k ih => simpa only [pow_succ] using ih.mul hf
theorem radius : PolyLog fun τ => 1 + |Real.log (stackingRadius |Real.log τ|)| := by
  refine ⟨3, 1, by norm_num, ?_⟩
  filter_upwards [log_large] with τ hl
  refine ⟨by positivity, ?_⟩
  have e : Real.log (stackingRadius |Real.log τ|) = Real.log (5 / 2) - |Real.log τ| / 2 := by
    unfold stackingRadius
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have a1 : Real.log (5 / 2) ≤ 3 / 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have a0 : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  have : |Real.log (5 / 2) - |Real.log τ| / 2| ≤ 3 / 2 + |Real.log τ| / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [e, pow_one]
  linarith
theorem small (hf : PolyLog f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ τ : ℝ in 𝓝[>] 0, f τ * τ ≤ ε := by
  obtain ⟨c, p, hc, hf⟩ := hf
  filter_upwards [hf, eventually_root_log_power (c / ε) p, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ hf h (ht : 0 < τ) (ht1 : τ < 1)
  have s1 : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by nlinarith)
  have h' : c * (Real.sqrt τ * |Real.log τ| ^ p) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_one hε] at h
    exact h
  calc f τ * τ ≤ c * |Real.log τ| ^ p * Real.sqrt τ := mul_le_mul hf.2 s1 ht.le (by positivity)
    _ = c * (Real.sqrt τ * |Real.log τ| ^ p) := by ring
    _ ≤ ε := h'
end PolyLog
end polylog

namespace SurfaceFamily
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hα1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} (𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0)
  {χ : ForceProfileCutoff} {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} {flow : Phase × ℝ → Phase}

/-- `u` is the solution of the projected equation on the surface `x`, with the bound `Rb`, and it is a global height. -/
def IsGlobal (χ : ForceProfileCutoff) (eF : EF × Bool ≃ Σ i, Fin (γ i)) (eH : EH × Bool ≃ Σ i, Fin (β i)) (flow : Phase × ℝ → Phase) (Rb : ℝ) (x : X) (u : 𝓕.Heights x) : Prop :=
  IsGlobalSolution (𝓕.G x) flow (𝓕.hF x) (𝓕.hH x) B.pos eF eH χ hα1 (𝓕.D x) Rb u

variable {𝓕}
theorem exists_global {Rb : ℝ} (h : ∀ x, HasGlobalSolution (𝓕.G x) flow eF eH χ hα1 (𝓕.D x) Rb) : ∃ u : ∀ x, 𝓕.Heights x, ∀ x, 𝓕.IsGlobal χ eF eH flow Rb x (u x) := by
  choose u hu using h
  exact ⟨u, hu⟩

theorem IsGlobal.norm {Rb : ℝ} {x : X} {u : 𝓕.Heights x} (h : 𝓕.IsGlobal χ eF eH flow Rb x u) : ‖u‖ ≤ Rb := IsGlobalSolution.bound h
theorem IsGlobal.isSolution {Rb : ℝ} {x : X} {u : 𝓕.Heights x} (h : 𝓕.IsGlobal χ eF eH flow Rb x u) : 𝓕.IsSolution χ flow x u := IsGlobalSolution.equation h
theorem IsGlobal.noJumps {Rb : ℝ} {x : X} {u : 𝓕.Heights x} (h : 𝓕.IsGlobal χ eF eH flow Rb x u) : ∃ y, 𝓕.IsImage χ eF eH x u y ∧ y.2.2 = 0 := IsGlobalSolution.jumps h

theorem AreAdmissible.mono {C Λ0 b b' : ℝ} (h : 𝓕.AreAdmissible C Λ0 b) (hb : b ≤ b') : 𝓕.AreAdmissible C Λ0 b' := by
  intro x
  obtain ⟨K, r1, Kκ, h1, h2⟩ := h x
  exact ⟨K, r1, Kκ, fun i => (h1 i).trans hb, h2⟩
end SurfaceFamily

section solved
variable {n : ℕ → ℕ} {m : ℕ} {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A A₂ C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {β : ℝ≥0} {hβ : 0 < (β : ℝ)} {hβ1 : (β : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {δ' : ℝ} {hδ' : 0 < δ'} {hδ1' : δ' < 1} {c0 C Λ0 K1 : ℝ} {N0 k k' : ℕ}
  {𝓠 : StackPair z o W κ' d r₀ A A₂ C₁ ρ v q τ χ.χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 C Λ0 K1 N0 k k'}

/-- **The solutions on the surfaces of the pair are continuous.** -/
theorem StackPair.IsSolved.continuous {flow : Phase × ℝ → Phase} {Cl Cl' s r K s' r' K' R J M M' b η : ℝ} {l l' : ℕ} (h : 𝓠.IsSolved flow Cl Cl' l l' s r K s' r' K' R) (hαβ : α < β) (hδδ : δ < δ') (hc0 : 0 < c0)
    (hR : 0 ≤ R) (hJ : 26738688000 * b ^ 4 * (48 * 2) ≤ J) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hs : 0 ≤ s) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hb : 1 ≤ b)
    (tL : 𝓠.low.family.Transport χ (noFullEnds _) (stackEnds n m) M) (tH : 𝓠.high.family.Transport χ (noFullEnds _) (stackEnds n m) M') (lim : ∀ x₀, 𝓠.high.family.HasCurvatureLimits flow η x₀) (al : 𝓠.low.family.AreAdmissible C Λ0 b) (ah : 𝓠.high.family.AreAdmissible C Λ0 b)
    (n1 : R ≤ r') (e1 : J * R ≤ r) (e2 : M * (M * (J * R)) ≤ r) (e3 : 2 * s * K * (M * (M * (J * R)) + J * R) ≤ 1) (e4 : M' * (M' * R) ≤ r') (e5 : 2 * (M' * R) < η) :
    ∃ (u : ∀ x, 𝓠.pair.high.Heights x) (w : ∀ x, 𝓠.pair.low.Heights x), (∀ x, 𝓠.pair.high.IsGlobal χ (noFullEnds _) (stackEnds n m) flow R x (u x)) ∧ 𝓠.pair.IsContinuousSolution χ (noFullEnds _) (stackEnds n m) flow R u w ∧
      ∀ x, ‖w x‖ ≤ J * R ∧ 𝓠.pair.low.IsSolution χ flow x (w x) ∧ ∃ y, 𝓠.pair.low.IsImage χ (noFullEnds _) (stackEnds n m) x (w x) y ∧ y.2.2 = 0 := by
  obtain ⟨u, hu⟩ := SurfaceFamily.exists_global (𝓕 := 𝓠.high.family) (flow := flow) (χ := χ) (eF := noFullEnds _) (eH := stackEnds n m) (Rb := R) h.sol
  have hT : (0 : ℝ) ≤ filledDoublingT (-(7 / 25)) + 12 := by
    have h1 := (filledPole_stacking).log_nonneg (by norm_num)
    have h2 : 0 < filledDoublingA (-(7 / 25)) := by rw [filledDoublingA_stacking]; exact Real.artanh_pos (by norm_num)
    unfold filledDoublingT
    linarith
  obtain ⟨w, hw⟩ := SurfacePair.isContinuousSolution (𝓠 := 𝓠.pair) (χ := χ) (eF := noFullEnds _) (eH := stackEnds n m) (flow := flow) (u := u) hR hJ hM hM' hs hK hK' hα hαβ hδ.le hδδ hδ1'.le hc0 hT hb h.opL h.remL h.opH h.remH tL tH h.linkH.hasLinks lim h.ext al ah
    (fun x => (hu x).norm) (fun x => (hu x).isSolution) (fun x => (hu x).noJumps) (fun x => h.free.isFree x (u x) (hu x).norm) n1 e1 e2 e3 e4 e5
  refine ⟨u, w, hu, hw, fun x => ?_⟩
  obtain ⟨mL⟩ := SurfaceFamily.exists_maps (𝓕 := 𝓠.pair.low) h.opL h.remL
  obtain ⟨mH⟩ := SurfaceFamily.exists_maps (𝓕 := 𝓠.pair.high) h.opH h.remH
  obtain ⟨w', s', b'⟩ := SurfacePair.exists_same (𝓠 := 𝓠.pair) hα hαβ.le hδ.le hδδ.le hδ1'.le hT al ah hb x (u x)
  have e : w x = w' := SameHeights.unique (hw.same x) s'
  have j : (mH.𝒜 x (u x)).2.2 = 0 := by
    obtain ⟨y, h1, h2⟩ := (hu x).noJumps
    rw [(mH.image x _ _).mp h1]
    exact h2
  have sx := (hw.same x).solution mL mH ah (hu x).isSolution j
  refine ⟨?_, sx.1, mL.𝒜 x (w x), (mL.image x _ _).mpr rfl, sx.2⟩
  rw [e]
  refine b'.trans (le_trans (le_of_eq ?_) (mul_le_mul hJ (hu x).norm (norm_nonneg _) ((by positivity : (0 : ℝ) ≤ 26738688000 * b ^ 4 * (48 * 2)).trans hJ)))
  ring

/-- The heights of the smaller exponent are global and unique, given the control of the cuts. -/
theorem StackPair.IsSolved.low_global {flow : Phase × ℝ → Phase} {Cl Cl' s r K s' r' K' R b : ℝ} {l l' : ℕ} (h : 𝓠.IsSolved flow Cl Cl' l l' s r K s' r' K' R) (hs : 0 ≤ s) (hK : 0 ≤ K) (al : 𝓠.low.family.AreAdmissible C Λ0 b) {R₁ : ℝ} (hr : R₁ ≤ r) (s2 : 4 * s * K * R₁ ≤ 1)
    {m₀ e₀ R₀ c η : ℝ} (H : GlobalCutConstants m₀ e₀ R₀ c) {V : Set Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (hη : R₁ < η) (hle : R₁ ≤ c * (stackingSheetBase τ α δ).R) (x : X)
    (cuts : CutsControlled (T := fun i => ((stackingSheetBase τ α δ).sheet (𝓠.pair.low.m x i)).T) (𝓠.pair.low.G x) (𝓠.pair.low.SF x) (𝓠.pair.low.SH x) (stackingSheetBase τ α δ).R (noFullEnds _) (stackEnds n m) m₀ e₀ R₀)
    {w : 𝓠.pair.low.Heights x} (hw : ‖w‖ ≤ R₁) (sol : 𝓠.pair.low.IsSolution χ flow x w) (j : ∃ y, 𝓠.pair.low.IsImage χ (noFullEnds _) (stackEnds n m) x w y ∧ y.2.2 = 0) : 𝓠.pair.low.IsGlobal χ (noFullEnds _) (stackEnds n m) flow R₁ x w :=
  SurfaceFamily.isGlobalSolution (𝓕 := 𝓠.pair.low) hs hK h.opL h.remL al hr s2 H fl hflow hV hη hle hα x cuts hw sol j
end solved


/-- **Continuity in the force for one family of stackings** with the parameters `P`: for every small `τ` there is one family of glued surfaces over the ball `‖f‖ ≤ r`, `r` independent of `τ`. The surface of the force `f` is a `StackingMember` with this force. `u f` is the solution of the
projected equation on it, with the bound `C |log τ|^N τ²`, and a global height. In the space of the smaller exponent `u f`, moved to the surface of the force `0` by the maps of the sheets and necks, is continuous in `f`, and so are the amplitudes `z(f)`. In this space it is also the only solution in the ball of radius `C' |log τ|^N' τ²`, and a global height; its norm is at most half of the radius, so existence and uniqueness hold in the ball `‖u‖ + |z| ≤ C' |log τ|^N' τ²` too. The first jets of the graphs of `u f` over the half necks are continuous in `f`, up to the edges. -/
def HasContinuousStackings (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (flow : Phase × ℝ → Phase) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ)
    {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) (c0 : ℝ) : Prop :=
  ∃ (r C₁ ρ K1 C C' : ℝ) (k k' N N' : ℕ), 0 < r ∧ r ≤ P.r ∧ 0 < C₁ ∧ 0 < ρ ∧ (0 < C ∧ 0 < C') ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ hr : (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) ∈ closedBall 0 r,
    ∃ 𝓠 : StackPair (X := closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r) (fun f => stackInput P.psi τ f.1) ⟨0, hr⟩ P.W P.κ P.d P.r₀ P.A (4 * P.A) C₁ ρ v P.q τ χ.χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 12 12 K1 20 k k',
      (∀ f, (∃ sc R, StackingMember gamma B m v β P τ f.1 (stackInput P.psi τ f.1) (𝓠.high.S f).B (𝓠.high.S f).outer sc R) ∧ (𝓠.high.S f).IsCharted) ∧ IsContinuousData v P.q τ P.d (fun f : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r => stackInput P.psi τ f.1) ∧
      ∃ (u : ∀ f, 𝓠.pair.high.Heights f) (w : ∀ f, 𝓠.pair.low.Heights f),
        (∀ f, 𝓠.pair.high.IsGlobal χ (noFullEnds _) (stackEnds _ m) flow (C * |Real.log τ| ^ N * τ ^ 2) f (u f)) ∧ 𝓠.pair.IsContinuousSolution χ (noFullEnds _) (stackEnds _ m) flow (C * |Real.log τ| ^ N * τ ^ 2) u w ∧
        (∀ f, 𝓠.pair.low.IsGlobal χ (noFullEnds _) (stackEnds _ m) flow (C' * |Real.log τ| ^ N' * τ ^ 2) f (w f)) ∧ (∀ f, 𝓠.pair.low.IsInner (C' * |Real.log τ| ^ N' * τ ^ 2) f (w f)) ∧ 𝓠.pair.high.HasHalfJets flow u

/-- The continuity for all families with base points of the middle graphs smaller than `κ`, a number that depends only on `W`, `d` and the numbers of the poles. -/
theorem continuous_stackings_of_small {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (gamma B m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) (hαβ : α < β) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) (hδδ : δ < δ') {c0 : ℝ} (hc0 : 0 < c0)
    {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m), P.Admissible → P.W = W → P.d = d → P.κ ≤ κ →
      (∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f, ‖f‖ ≤ P.r → ∃ y V O sc R, StackingMember gamma B m v β P τ f y V O sc R) → ∀ χ : ForceProfileCutoff, χ.χ = P.χ → HasContinuousStackings gamma B m v P flow χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨κ₁, hκ₁, pair⟩ := exists_stackPair fl hflow hη hU gamma B m hψ h0 h1 hM hα hα1 hβ hβ1 hαβ.le hδ hδ1 hδ' hδ1' hc0 hW hd
  obtain ⟨κ₂, hκ₂, conL⟩ := StackSurfaces.exists_continuity hW n m hd hα hα1 hδ hδ1 hψ h0 h1 hM
  obtain ⟨κ₃, hκ₃, conH⟩ := StackSurfaces.exists_continuity hW n m hd hβ hβ1 hδ' hδ1' hψ h0 h1 hM
  refine ⟨min κ₁ (min κ₂ κ₃), lt_min hκ₁ (lt_min hκ₂ hκ₃), fun v P hP hPW hPd hPκ mem χ hχ => ?_⟩
  subst hPW hPd
  obtain ⟨r, C₁, ρ, K1, Cl, Cl', A, R, D, A', R', D', C, k, k', l, l', N, N', N₁, ⟨hr, rP⟩, hC₁, ⟨hρ, hρ1⟩, hK1, ⟨hA, hR, hD⟩, ⟨hA', hR', hD'⟩, hC, solved⟩ := pair v P hP rfl rfl (hPκ.trans (min_le_left _ _)) χ hχ
  obtain ⟨⟨hq, hq1⟩, -, -, -, hr₀, hA₀, -, hCh, -, -, -⟩ := id hP
  have h12 : (1 : ℝ) ≤ 12 := by norm_num
  have h12' : (0 : ℝ) ≤ 12 := by norm_num
  obtain ⟨T, p, hT, conL⟩ := conL χ ρ hρ hρ1 P.κ (4 * P.A) P.r₀ P.q C₁ Cl c0 12 12 K1 20 k l (hPκ.trans ((min_le_right _ _).trans (min_le_left _ _))) hr₀ hq hq1.le hC₁ hc0 h12 h12' hK1
  obtain ⟨T', p', hT', conH⟩ := conH χ ρ hρ hρ1 P.κ P.A P.r₀ P.q C₁ Cl' c0 12 12 K1 20 k' l' (hPκ.trans ((min_le_right _ _).trans (min_le_right _ _))) hr₀ hq hq1.le hC₁ hc0 h12 h12' hK1
  -- all bounds are powers of `|log τ|`
  let q₀ : ℝ → ℝ := fun τ => 1 + |Real.log (stackingRadius |Real.log τ|)|
  let b : ℝ → ℝ := fun τ => 1 + k * q₀ τ ^ k + k' * q₀ τ ^ k'
  let J : ℝ → ℝ := fun τ => 26738688000 * b τ ^ 4 * (48 * 2)
  let Mo : ℝ → ℝ := fun τ => 20 * 512 ^ 3 + T * (25 / 7 * q₀ τ) ^ p
  let Mo' : ℝ → ℝ := fun τ => 20 * 512 ^ 3 + T' * (25 / 7 * q₀ τ) ^ p'
  let g : ℝ → ℝ := fun τ => C * |Real.log τ| ^ N₁
  let sL : ℝ → ℝ := fun τ => 2 * (A * |Real.log τ| ^ N)
  have pq : PolyLog q₀ := PolyLog.radius
  have pg : PolyLog g := (PolyLog.const hC.le).mul (PolyLog.log.pow N₁)
  have pb : PolyLog b := ((PolyLog.const zero_le_one).add ((PolyLog.const (Nat.cast_nonneg k)).mul (pq.pow k))).add ((PolyLog.const (Nat.cast_nonneg k')).mul (pq.pow k'))
  have pJ : PolyLog J := ((PolyLog.const (by norm_num)).mul (pb.pow 4)).mul (PolyLog.const (by norm_num))
  have pM : PolyLog Mo := (PolyLog.const (by norm_num)).add ((PolyLog.const hT).mul (((PolyLog.const (by norm_num)).mul pq).pow p))
  have pM' : PolyLog Mo' := (PolyLog.const (by norm_num)).add ((PolyLog.const hT').mul (((PolyLog.const (by norm_num)).mul pq).pow p'))
  have ps : PolyLog sL := (PolyLog.const (by norm_num)).mul ((PolyLog.const hA).mul (PolyLog.log.pow N))
  have pG := pJ.mul pg
  have pMM := pM.mul (pM.mul pG)
  obtain ⟨Cx, Nx, hCx, boundG⟩ := id pG
  have px : PolyLog fun τ => (2 * Cx + 1) * |Real.log τ| ^ Nx := (PolyLog.const (by positivity)).mul (PolyLog.log.pow Nx)
  obtain ⟨m₀, hm₀, cuts⟩ := stacking_cutsControlled gamma B m χ hψ h0 h1 hM hβ hβ1 hW (q := P.q) (Ch := P.C) (d := P.d) (A := P.A) (A₁ := P.A₁) (r₀ := P.r₀) (δ := P.δ) (K := P.K) hq hq1 hCh hd hA₀ hr₀ hδ' hδ1' (2 * C₁) C₁ (by positivity) hC₁.le
  obtain ⟨e₀, R₀, c, he₀, hR₀, hc, H₀⟩ := globalCutConstants hm₀
  refine ⟨r, C₁, ρ, K1, C, 2 * Cx + 1, k, k', N₁, Nx, hr, rP, hC₁, hρ, ⟨hC, by positivity⟩, ?_⟩
  filter_upwards [cuts e₀ R₀ he₀ hR₀, boundG, eventually_root_log_power (1 / (min (η / 2) (c * (5 / 2)) / (2 * Cx + 1))) Nx, px.small hR, (((PolyLog.const (by norm_num : (0 : ℝ) ≤ 4)).mul (ps.mul (PolyLog.const hD))).mul px).small one_pos, mem, solved, conL, conH, pg.small hR', pG.small hR, pMM.small hR, (((PolyLog.const (zero_le_two (α := ℝ))).mul (ps.mul (PolyLog.const hD))).mul (pMM.add pG)).small one_pos, (pM'.mul (pM'.mul pg)).small hR', (pM'.mul pg).small (by positivity : 0 < η / 4),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ cuts boundG sm x1 x2 mem solved conL conH n1 e1 e2 e3 e4 e5 (ht : 0 < τ) (ht1 : τ < 1) hr0
  obtain ⟨𝓠, member, h⟩ := solved mem hr0
  have pc : PreconnectedSpace (closedBall (0 : StackingFinitePhases n m) r) := isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  obtain ⟨tL, al, limL⟩ := conL v _ _ h.data 𝓠.low h.linkL
  obtain ⟨tH, ah, lim⟩ := conH v _ _ h.data 𝓠.high h.linkH
  have q0 : 0 ≤ q₀ τ := by positivity
  have w1 : 0 ≤ k * q₀ τ ^ k := by positivity
  have w2 : 0 ≤ k' * q₀ τ ^ k' := by positivity
  have eg : C * |Real.log τ| ^ N₁ * τ ^ 2 = g τ * τ * τ := by simp only [g]; ring
  have g0 : 0 ≤ g τ := by positivity
  have b0 : 0 ≤ b τ := by positivity
  have bL : k * q₀ τ ^ k ≤ b τ := by simp only [b]; linarith
  have bH : k' * q₀ τ ^ k' ≤ b τ := by simp only [b]; linarith
  have M0 : 0 ≤ Mo τ := by positivity
  have M0' : 0 ≤ Mo' τ := by positivity
  suffices fin : ∃ (u : ∀ f, 𝓠.pair.high.Heights f) (w : ∀ f, 𝓠.pair.low.Heights f), (∀ f, 𝓠.pair.high.IsGlobal χ (noFullEnds _) (stackEnds n m) flow (C * |Real.log τ| ^ N₁ * τ ^ 2) f (u f)) ∧ 𝓠.pair.IsContinuousSolution χ (noFullEnds _) (stackEnds n m) flow (C * |Real.log τ| ^ N₁ * τ ^ 2) u w ∧
      ∀ f, ‖w f‖ ≤ J τ * (C * |Real.log τ| ^ N₁ * τ ^ 2) ∧ 𝓠.pair.low.IsSolution χ flow f (w f) ∧ ∃ y, 𝓠.pair.low.IsImage χ (noFullEnds _) (stackEnds n m) f (w f) y ∧ y.2.2 = 0 by
    obtain ⟨u, w, hu, hw, lo⟩ := fin
    have y3 : 2 * (J τ * (C * |Real.log τ| ^ N₁ * τ ^ 2)) ≤ (2 * Cx + 1) * |Real.log τ| ^ Nx * τ ^ 2 := by
      rw [eg]
      have p0 : 0 ≤ |Real.log τ| ^ Nx := by positivity
      calc 2 * (J τ * (g τ * τ * τ)) = (2 * (J τ * g τ)) * τ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [boundG.2]) (by positivity)
    have s1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
    have s3 : Real.sqrt τ * |Real.log τ| ^ Nx ≤ min (η / 2) (c * (5 / 2)) / (2 * Cx + 1) := by
      rwa [one_div, inv_mul_le_iff₀ (by positivity), mul_one] at sm
    obtain ⟨q1, q2⟩ := radius_small (by positivity : 0 < 2 * Cx + 1) ht (abs_nonneg _) s1 s3 hη
    refine ⟨𝓠, member, h.data, u, w, hu, hw, fun f => ?_, fun f => SurfaceFamily.isInner (𝓕 := 𝓠.pair.low) (lo f).1 y3, ?_⟩
    rotate_left
    · have nw (f) : ‖w f‖ < η := by
        have n0 := norm_nonneg (w f)
        linarith [(lo f).1]
      exact SurfacePair.halfJets (𝓠 := 𝓠.pair) h.ext (limL fl hflow hU).2 hw nw
    obtain ⟨⟨sc, Rf, X⟩, ch⟩ := member f
    obtain ⟨hy, -, case, -, -, -⟩ := id X
    have hy1 : (stackInput P.psi τ f.1).1 = 1 / |Real.log τ| := by rw [hy]
    rw [← hχ] at case
    rw [← stackingRadius_abs_log ht ht1] at q2
    have extf : ∀ Y ∈ caseSurface gamma B m v χ.χ P.W P.q τ (stackInput P.psi τ f.1) (𝓠.high.S f).B (𝓠.high.S f).outer, 1 ≤ ‖Y‖ := fun Y hY => case.2.2.2.1.2.2.2.1 hY
    have cc := cuts v _ _ _ sc Rf hy1 case (𝓠.high.hH f) extf (𝓠.high.S f).Z ch.1 ch.2 (𝓠.κ f) (𝓠.Q f) fun i => (𝓠.radii f i).above
    have s0 : 0 ≤ 2 * (A * |Real.log τ| ^ N) := by positivity
    have K0 : 0 ≤ D / τ := by positivity
    have y1 : (2 * Cx + 1) * |Real.log τ| ^ Nx * τ ^ 2 ≤ R * τ := by
      calc _ = (2 * Cx + 1) * |Real.log τ| ^ Nx * τ * τ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right x1 ht.le
    have y2 : 4 * (2 * (A * |Real.log τ| ^ N)) * (D / τ) * ((2 * Cx + 1) * |Real.log τ| ^ Nx * τ ^ 2) ≤ 1 := by
      refine le_trans (le_of_eq ?_) x2
      simp only [sL]
      field_simp
    have y4 : J τ * (C * |Real.log τ| ^ N₁ * τ ^ 2) ≤ (2 * Cx + 1) * |Real.log τ| ^ Nx * τ ^ 2 := by
      rw [eg]
      calc J τ * (g τ * τ * τ) = J τ * g τ * τ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (boundG.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
    exact h.low_global s0 K0 al y1 y2 H₀ fl hflow hU q1 q2 f cc ((lo f).1.trans y4) (lo f).2.1 (lo f).2.2
  refine h.continuous (J := J τ) (M := Mo τ) (M' := Mo' τ) (b := b τ) (η := η) hαβ hδδ hc0 (by positivity) le_rfl M0 M0' (by positivity) (by positivity) (by positivity) (by simp only [b]; linarith) tL tH (lim fl hflow hU).1 (al.mono bL) (ah.mono bH)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eg]; exact mul_le_mul_of_nonneg_right n1 ht.le
  · rw [eg]
    calc J τ * (g τ * τ * τ) = J τ * g τ * τ * τ := by ring
      _ ≤ R * τ := mul_le_mul_of_nonneg_right e1 ht.le
  · rw [eg]
    calc Mo τ * (Mo τ * (J τ * (g τ * τ * τ))) = Mo τ * (Mo τ * (J τ * g τ)) * τ * τ := by ring
      _ ≤ R * τ := mul_le_mul_of_nonneg_right e2 ht.le
  · rw [eg]
    refine le_trans (le_of_eq ?_) e3
    simp only [sL]
    field_simp
  · rw [eg]
    calc Mo' τ * (Mo' τ * (g τ * τ * τ)) = Mo' τ * (Mo' τ * g τ) * τ * τ := by ring
      _ ≤ R' * τ := mul_le_mul_of_nonneg_right e4 ht.le
  · rw [eg]
    calc 2 * (Mo' τ * (g τ * τ * τ)) = 2 * (Mo' τ * g τ * τ) * τ := by ring
      _ ≤ 2 * (η / 4) * 1 := mul_le_mul (by linarith) ht1.le ht.le (by positivity)
      _ < η := by linarith

/-- **The projected solutions on the stackings are continuous in the force** (prop:projected and rem:continuity for all `gamma`, `B`, `m`), with the existence of the family. `flow` is any smooth auxiliary flow defined on the unit normals of the exterior, `ψ` the cutoff of the charts of the necks. The solutions are
in the space of the exponent `β` and the weight `δ'`, the continuity is in the norm of the smaller exponent `α` and the smaller weight `δ`; existence, uniqueness and `X_M` hold in both spaces. -/
theorem exists_continuous_stackings {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (gamma B m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) (hαβ : α < β) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) (hδδ : δ < δ') {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle, v 0 = stackingFirstPolygon (stackingPhaseCountExcess gamma B 0 + 1) ∧ ∀ eps : ℝ, 0 < eps → ∃ P : StackingParameters (stackingPhaseCountExcess gamma B) m, P.q < eps ∧ P.Admissible ∧
      ∃ χ : ForceProfileCutoff, χ.χ = P.χ ∧ HasContinuousStackings gamma B m v P flow χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 := by
  have key (W : Pl → Pl) (d : ℝ) : ∃ κ : ℝ, 0 < κ ∧ ((∃ δ₀, marksInverse W δ₀) → 0 < d → ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m), P.Admissible → P.W = W → P.d = d → P.κ ≤ κ →
      (∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f, ‖f‖ ≤ P.r → ∃ y V O sc R, StackingMember gamma B m v β P τ f y V O sc R) → ∀ χ : ForceProfileCutoff, χ.χ = P.χ → HasContinuousStackings gamma B m v P flow χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0) := by
    by_cases h : (∃ δ₀, marksInverse W δ₀) ∧ 0 < d
    · obtain ⟨⟨δ₀, hW⟩, hd⟩ := h
      obtain ⟨κ, hκ, main⟩ := continuous_stackings_of_small fl hflow hη hU gamma B m hψ h0 h1 hM hα hα1 hβ hβ1 hαβ hδ hδ1 hδ' hδ1' hδδ hc0 hW hd
      exact ⟨κ, hκ, fun _ _ => main⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ h⟩
  choose κ₀ hκ₀ main using key
  obtain ⟨v, hv, fam⟩ := stacking_members_exist gamma B m hβ hβ1 κ₀ hκ₀
  refine ⟨v, hv, fun eps heps => ?_⟩
  obtain ⟨P, hPq, hP, hPκ, ex⟩ := fam eps heps
  obtain ⟨-, -, -, hW, -, -, -, -, hd, ⟨c1, c2, c3, c4, c5⟩, -⟩ := id hP
  have nz : ∃ t, P.χ t ≠ 0 := by
    by_contra h
    push Not at h
    have : forceMass P.χ = 0 := by unfold forceMass; simp [h]
    linarith
  let χ : ForceProfileCutoff := ⟨P.χ, c1, c2, c4, nz, c3⟩
  exact ⟨P, hPq, hP, χ, rfl, main P.W P.d ⟨_, hW⟩ hd v P hP rfl rfl hPκ.le ex χ rfl⟩


end SteklovLean.Realization.Assembly
