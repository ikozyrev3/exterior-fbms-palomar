module

public import SteklovLean.Realization.Analytic.NeckCurvatureLimit
public import SteklovLean.Realization.Analytic.ResidualPoints
public import SteklovLean.Realization.Analytic.SheetCurvatureLimit
public import SteklovLean.Realization.Assembly.StackingMovedForce
public import SteklovLean.Realization.Assembly.StackingNeckCharts

@[expose] public section

/-! # The limits of the curvature on the half necks and on the sheets of the stackings

For a family of glued stackings with parameters in a topological space, the curvature of the graph of one height, moved to the surfaces of the family,
is continuous in the parameter at the inner points of the necks and of the sheets, where the limit graph is an immersion. -/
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
local instance localInstance_5c5e433b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {n : ℕ → ℕ} {m : ℕ}

/-- **The curvature on the half necks of the stackings is continuous in the parameter.** -/
theorem stacking_neck_limit {W : ℝ × ℝ → ℝ × ℝ} {χ ψ : ℝ → ℝ} {κ κ' d r₀ A β q τ C : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m}
    {i : ℕ} {j : Fin (stackingHeightSourceCount n i)} (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z i j) {S₀ : ℝ} (h2 : 2 < S₀) {len a : X → ℝ}
    (hlen : ∀ x, len x = heightLength v q τ i j (z x)) (ha : ∀ x, a x = stackingPhysicalWaist n m v q τ (z x) i j)
    (str : ∀ x, ∀ a b : ℝ, |neckStretch S₀ (len x) a - neckStretch S₀ (len x) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x))
    {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hβ : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (x₀ : X) :
    NeckLimit flow η S₀ len a Y {φ | |φ| < Real.pi / 2} {φ | |φ| < Real.pi / 2} x₀ := by
  obtain rfl : len = fun x => heightLength v q τ i j (z x) := funext hlen
  obtain rfl : a = fun x => stackingPhysicalWaist n m v q τ (z x) i j := funext ha
  intro q₀ hq hφ ext u w hw hu hs inj
  obtain ⟨𝒳, h⟩ := stacking_neck_local_chart est nc h2 (mem_univ x₀) (str x₀) (fun x _ => hY x) (q₀ := q₀) hq.le (abs_le.mp (le_of_lt hφ))
  rw [nhdsWithin_univ] at h
  have cv : Continuous fun x => neckVector W κ v q τ i j (z x) := continuousOn_univ.mp nc.1
  have cl : Continuous fun x => heightLength v q τ i j (z x) := (continuous_snd.comp continuous_snd).comp cv
  have ca : Continuous fun x => stackingPhysicalWaist n m v q τ (z x) i j := (continuous_fst.comp (continuous_fst.comp continuous_snd)).comp cv
  have nφ : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2| < Real.pi / 2 := (isOpen_lt (f := fun q : ℝ × ℝ => |q.2|) (by fun_prop) continuous_const).mem_nhds hφ
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.1| < S₀ := (isOpen_lt (f := fun q : ℝ × ℝ => |q.1|) (by fun_prop) continuous_const).mem_nhds hq
  exact h.neck_curvature_tendsto (nφ.mono fun q hq => abs_le.mp hq.le) (pure_le_nhds x₀) ((cv.prodMk cl).tendsto x₀) (cl.tendsto x₀) (ca.tendsto x₀) (Eventually.of_forall str) fl hβ hV (Eventually.of_forall ext) hw
    (Eventually.of_forall fun x => (near.and nφ).mono fun q hq => hu x q hq.1 hq.2) hs inj

/-- **The curvature on the sheets of the stackings is continuous in the parameter.** `κ` depends only on `W`, `d` and the numbers of the poles. -/
theorem stacking_sheet_limit {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (z : X → StackingNormalizedHeightInput n m), Continuous z → (∀ x, goodHeights v q τ d (z x)) →
        ∀ (i : Fin (m + 2)) (w₀ : StackingFinitePhases n m), let c := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)
          MovesApart ρ (fun _ => T₀) c → (∀ x, SmallMove ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0) →
          ∀ Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient, (∀ x, IsSheetCollars W κ' d r₀ A β C v q τ (z x) (i.val + 1) (Z x)) →
          ∀ {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase}, auxiliaryFlow η U flow → ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η) → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) →
            ∀ x₀, SheetLimit flow η (fun x => gluedSheet v q τ (z x) (i.val + 1) (Z x)) (fun x => moveMap ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0)
              {p | T₀ < p.1 ∧ p ∈ closedSheet T₀ (fun _ => T₀) c (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5))} x₀ := by
  obtain ⟨κ, hκ, loc⟩ := stacking_moved_sheet_local hW n m hd
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  filter_upwards [loc ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC] with τ loc v X _ z hz adm i w₀ c ap sm Z hZ η U flow fl hβ hV x₀
  rintro q₀ ⟨hq₀, cl⟩ ext u w hw huw hs inj
  obtain ⟨cL, loc⟩ := loc v univ z hz.continuousOn (fun x _ => adm x) i w₀ ap fun x _ => sm x
  obtain ⟨𝒴, h⟩ := loc Z (fun x _ => hZ x) x₀ (mem_univ _) q₀ cl
  rw [nhdsWithin_univ] at h
  have half : {p : ℝ × ℝ | T₀ ≤ p.1} ∈ 𝓝 q₀ := mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hq₀) fun p (h : T₀ < p.1) => h.le
  refine IsLocalChart.height_curvature_tendsto (X := fun x => gluedSheet v q τ (z x) (i.val + 1) (Z x)) (ψ := fun x => moveMap ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0) (r := fun _ => 1) h half (pure_le_nhds x₀)
    ((continuousOn_univ.mp cL).tendsto x₀) fl hβ hV (Eventually.of_forall ext) (Eventually.of_forall fun x => ?_) hw (Eventually.of_forall fun x => huw.mono fun q hq => hq x) hs inj tendsto_const_nhds
  have smo : ContDiff ℝ ∞ (moveMap ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0) := moveMap_contDiff_point hρ (by linarith [Real.pi_gt_three]) _ c _ _
  refine ⟨(smo.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, planeJac_pos_of_close (smo.differentiable (by simp)).differentiableAt fun p p' => ?_⟩
  refine (congrArg norm ?_).trans_le (sm x p p')
  change p + _ - (p' + _) - (p - p') = _
  abel


end SteklovLean.Realization.Assembly
