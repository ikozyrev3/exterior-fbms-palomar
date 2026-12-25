module

public import SteklovLean.Realization.Analytic.StackingOperator
public import SteklovLean.Realization.Assembly.StackFamily
public import SteklovLean.Realization.Assembly.StackingCollarJoint
public import SteklovLean.Realization.Assembly.StackingSurfaces
public import SteklovLean.Realization.Nonlinear.StackingNonlinearInstance

@[expose] public section

/-! # The glued surface of a member of the family of stackings

Every `StackingMember` whose middle graphs have small base points gives a `StackSurface` with the middle graphs and the outer graphs of the member. The charts of the collars satisfy the linear and the quadratic estimates. -/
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
local instance localInstance_be9f7f74_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega


/-- `S` is a surface of the member with the middle graphs `V` and the outer graphs `O`, and its charts satisfy the estimates that are used by `stacking_given_solved`. -/
structure IsMemberSurface {n : ℕ → ℕ} {m : ℕ} (flow : Phase × ℝ → Phase) (ρ₁ K₁ : ℝ) {W : Pl → Pl} {κ' d r₀ A β C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m}
    (V : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ) (S : StackSurface W κ' d r₀ A β C₁ v q τ z) : Prop where
  middle : S.B = V
  outer : S.outer = O
  charts : IsStackingChartFamily v z q τ (2 * C₁) V (fun i j => heightGap W v q τ z i j) O S.Z
  piece : ∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v z (x.1.1.val + 1) x.1.2).toReal (heightSheets v q τ z ((endSheet x).val + 1)) (S.Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (S.Z x)
  quadratic : ∀ x, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) T₀ (4 / 5) T₀ (4 / 5) (5 / 2 * Real.sqrt τ) (S.Z x)
  edges : ∀ i, 0 < i ∧ i < m + 2 → ∀ j, plateauEdge τ (V i j) (heightGap W v q τ z i j)

/-- **The surface of a member.** `κ`, `ρ₁`, `K₁` depend only on `W`, `d` and the numbers of the poles. -/
theorem exists_memberSurface {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (gamma B m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) {d : ℝ} (hd : 0 < d) :
    ∃ κ ρ₁ K₁ : ℝ, 0 < κ ∧ 0 < ρ₁ ∧ 0 ≤ K₁ ∧ ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m), P.Admissible → P.W = W → P.d = d → P.κ ≤ κ →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y V O sc R, StackingMember gamma B m v β P τ f y V O sc R →
        goodHeights v P.q τ P.d y ∧ ∃ S : StackSurface P.W P.κ P.d P.r₀ P.A β C₁ v P.q τ y, IsMemberSurface flow ρ₁ K₁ V O S := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨κa, _, _, hκa, -, -, edge⟩ := small_middle_bridges_quadratic fl hflow hη hU n m hβ hβ1 W d
  obtain ⟨κb, ρ₁, K₁, hκb, hρ₁, hK₁, charts⟩ := stacking_collar_charts_quadratic fl hflow hη hU hW n m hd hβ hβ1
  refine ⟨min κa κb, ρ₁, K₁, lt_min hκa hκb, hρ₁, hK₁, fun v P hP hPW hPd hPκ => ?_⟩
  subst hPW hPd
  obtain ⟨⟨hq, hq1⟩, -, -, -, hr₀, hA, -, hCh, -, -, -⟩ := id hP
  obtain ⟨_, -, edge⟩ := edge ⟨δ₀, hW⟩ hd P.A P.r₀ hr₀
  obtain ⟨C₁, hC₁, charts⟩ := charts P.κ P.A P.r₀ (hPκ.trans (min_le_right _ _)) hr₀
  refine ⟨C₁, hC₁, ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [edge, charts, lt.eventually_ge_atTop P.C] with τ edge charts hlog f y V O sc R hX
  obtain ⟨-, -, hcase, -, -, hsmall⟩ := hX
  obtain ⟨⟨hY, sep, data⟩, -, TT, -⟩ := hcase
  have good : goodHeights v P.q τ P.d y := ⟨hY.trans_le hlog, sep, data⟩
  have gr (i : ℕ) (hi : 0 < i ∧ i < m + 2) (j : Fin (stackingHeightSourceCount n i)) : bridgeGraph P.W P.κ P.d P.r₀ P.A β v P.q τ y i j (V i j) :=
    ⟨hsmall i (Finset.mem_Ioo.mpr hi) j, (TT i (Finset.mem_Ioo.mpr hi) j).1.2.1⟩
  have pe (i : ℕ) (hi : 0 < i ∧ i < m + 2) (j : Fin (stackingHeightSourceCount n i)) : plateauEdge τ (V i j) (heightGap P.W v P.q τ y i j) :=
    (edge v P.q y hq hq1.le good.1 sep data i hi j (V i j) (smallStackGraph.mono (gr i hi j).1 (hPκ.trans (min_le_left _ _))) (gr i hi j).2).1
  have side (i : ℕ) (hi : 0 < i ∧ i < m + 2) (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ) (hs : |sign| = 1) : IsOuterGraph v P.q τ y i j sign (O i j sign) := by
    obtain ⟨-, g₁, g₂, G₁, G₂⟩ := TT i (Finset.mem_Ioo.mpr hi) j
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · refine ⟨g₂, ?_⟩
      have : stackSide i 1 = i + 1 := by unfold stackSide; norm_num
      rw [this]; exact G₂
    · refine ⟨g₁, ?_⟩
      have : stackSide i (-1) = i := by unfold stackSide; norm_num
      rw [this]; exact G₁
  have hi (e : StackBridge n m) : 0 < e.1.val + 1 ∧ e.1.val + 1 < m + 2 := ⟨Nat.succ_pos _, by omega⟩
  have sg (r : Bool) : |endSign r| = 1 := by cases r <;> simp [endSign]
  choose Z cg est using fun x : StackBridge n m × Bool => charts v P.q y hq hq1.le good (x.1.1.val + 1) (hi x.1) x.1.2 (V (x.1.1.val + 1) x.1.2) (gr _ (hi x.1) x.1.2) (endSign x.2) (sg x.2)
  have est' (x : StackBridge n m × Bool) := est x (O (x.1.1.val + 1) x.1.2) (side _ (hi x.1) x.1.2 _ (sg x.2))
  have eS (x : StackBridge n m × Bool) : stackSide (x.1.1.val + 1) (endSign x.2) = (endSheet x).val + 1 := (endSheet_stackSide x.1 x.2).symm
  have cp (x : StackBridge n m × Bool) : CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal (heightSheets v P.q τ y ((endSheet x).val + 1)) (Z x) := by
    rw [← eS x]; exact (est' x).2.1
  refine ⟨good, ⟨V, O, Z, fun e => gr _ (hi e) e.2, fun e => pe _ (hi e) e.2, fun e r => side _ (hi e) e.2 _ (sg r), fun e r => cg (e, r), fun e r => cp (e, r)⟩, rfl, rfl, fun e r => ?_, fun x => ⟨cp x, (est' x).2.2.2⟩, fun x => (est' x).2.2.1, pe⟩
  have h := (est' (e, r)).1
  rw [eS (e, r)] at h
  exact h


end SteklovLean.Realization.Assembly
