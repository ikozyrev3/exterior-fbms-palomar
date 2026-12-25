module

public import Mathlib.Analysis.Convex.GaugeRescale
public import SteklovLean.Realization.Analytic.DoublingSurfaceFamily
public import SteklovLean.Realization.Analytic.WaistLogBounds
public import SteklovLean.Realization.Assembly.DoublingFamily

@[expose] public section

/-! **The cores of the bridges of a doubling.** On the part `|σ| ≤ 1` of a core, where the source `Ψ z` lives, the scale function of the surface is `a cosh σ` (`doubling_core_scale`), and a point of a tail that lies on this part has the radius at most `a (cosh 1 + 1)`
(`doubling_core_tail`). So the tails with the radii larger than `2 a / ε`, `ε ≤ 1/16`, do not meet the support of the source. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Flux SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph

theorem flatRadius_polar {ϱ φ : ℝ} (h : 0 ≤ ϱ) {x : ℝ × ℝ} (h1 : x.1 = ϱ * Real.cos φ) (h2 : x.2 = ϱ * Real.sin φ) : flatRadius x = ϱ := by
  have e : articlePregluingRadiusSq x = ϱ ^ 2 := by
    unfold articlePregluingRadiusSq
    rw [h1, h2]
    linear_combination ϱ ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [flatRadius, e, Real.sqrt_sq h]

/-- The radius of a core on `|σ| ≤ 1`. -/
theorem core_radius_le {a ϱ σ : ℝ} (ha : 0 < a) (h : |ϱ - a * Real.cosh σ| ≤ a / 2) (hσ : |σ| ≤ 1) : ϱ ≤ a * (Real.cosh 1 + 1) := by
  have c : Real.cosh σ ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_of_pos one_pos]; exact hσ
  have := mul_le_mul_of_nonneg_left c ha.le
  linarith [(abs_le.mp h).2]

/-- A point on the core and on a tail of a full bridge. -/
theorem full_core_tail {T : FullBridge} {ρ : ℝ} (hv : T.valid ρ) {s : ℝ} {y x : ℝ × ℝ} (hy : |y.1| ≤ 1) (e : T.core y = flatGraph (T.f s) x) : flatRadius x ≤ T.a * (Real.cosh 1 + 1) := by
  obtain ⟨-, dev, pos, -⟩ := fullRad_facts hv
  obtain ⟨h1, h2⟩ := full_horizontal T.χ T.a T.k T.b T.c T.B y
  have e1 : x.1 = fullRad T y * Real.cos y.2 := by
    have k := congrArg (fun X : ExteriorAmbient => X 0) e
    exact ((articlePregluingVerticalGraphPoint_coord0 (T.f s) x).symm.trans k.symm).trans h1
  have e2 : x.2 = fullRad T y * Real.sin y.2 := by
    have k := congrArg (fun X : ExteriorAmbient => X 1) e
    exact ((articlePregluingVerticalGraphPoint_coord1 (T.f s) x).symm.trans k.symm).trans h2
  rw [flatRadius_polar (pos y).le e1 e2]
  exact core_radius_le hv.2.1.1 (dev y) hy

/-- A point on the core and on a tail of a half bridge. -/
theorem half_core_tail {T : StackHalfBridge} {ρ : ℝ} (hv : T.valid ρ) (hρ : 4 * ρ < 1) {s : ℝ} {y x : ℝ × ℝ} (hs : y ∈ StackOuter.halfStrip) (hy : |y.1| ≤ 1) (hx : flatRadius x ≤ 4 * ρ) (e : coreChart T y = collarGraph T ρ s x) : flatRadius x ≤ T.a * (Real.cosh 1 + 1) := by
  obtain ⟨-, dev, pos, -⟩ := halfRad_facts hv
  have le := core_radius_le hv.2.1.1 (dev y hs) hy
  have r0 : 0 ≤ flatRadius x := Real.sqrt_nonneg _
  have ρ0 : T.a * (Real.cosh 1 + 1) ≤ ρ := hv.2.1.2.2.2
  have h1 : (forcedHalf T.χ T.a T.k T.c T.B y.1 y.2).ofLp 0 < 1 := by
    have h2 := forced_first T.χ T.a T.k T.c T.B y.1 y.2
    have h3 := mul_le_of_le_one_left (pos y hs).le (Real.cos_le_one y.2)
    change (forcedHalf T.χ T.a T.k T.c T.B y.1 y.2) 0 < 1
    change _ * halfRad T y ≤ _ at h3
    rw [h2]
    change _ * halfRad T y < 1
    linarith
  have k := congrArg chartPlane e
  rw [(plane_collar hρ hx).1] at k
  have k' := k.symm.trans (chartPlane_chart h1).1
  have e1 : x.1 = halfRad T y * Real.cos y.2 := by
    rw [k']; exact (forced_first T.χ T.a T.k T.c T.B y.1 y.2).trans (mul_comm _ _)
  have e2 : x.2 = halfRad T y * Real.sin y.2 := by
    rw [k']; exact (forced_horizontal true T.χ T.a T.k 0 T.c T.B y.1 y.2).2
  rw [flatRadius_polar (pos y hs).le e1 e2]
  exact le

/-- **The scale function on the cores**, `|σ| ≤ 1`, and the separation of the cores from the tails, for all members of the family. -/
theorem doubling_core_scale (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hχ : profile χ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {P : DoublingParameters} (hP : P.Admissible) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ X : SteklovLean.Realization.Assembly.DoublingData γ b P.r d, DoublingMember χ α P F X →
      (∀ i, let T := fullModel X.h X.hu X.hu1 i (X.B i) (X.gap i) χ
        T.valid (Real.sqrt (referenceWaist γ b d)) ∧ (∀ y : ℝ × ℝ, |y.1| ≤ 1 → X.R (centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (T.core y)) = T.a * Real.cosh y.1) ∧
          ∀ (s : ℝ) (y x : ℝ × ℝ), |y.1| ≤ 1 → centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (T.core y) = centrePoint X.A (.inl i) + fullAxesAt X.A X.hu X.hu1 i (flatGraph (T.f s) x) → flatRadius x ≤ T.a * (Real.cosh 1 + 1)) ∧
      ∀ j, let T := (X.D χ α).chartBridge X.a j
        T.valid (Real.sqrt (referenceWaist γ b d)) ∧ (∀ y ∈ StackOuter.halfStrip, |y.1| ≤ 1 → X.R (0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (coreChart T y)) = T.a * Real.cosh y.1) ∧
          ∀ (s : ℝ) (y x : ℝ × ℝ), y ∈ StackOuter.halfStrip → |y.1| ≤ 1 → flatRadius x ≤ 4 * Real.sqrt (referenceWaist γ b d) →
            0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (coreChart T y) = 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j) (collarGraph T (Real.sqrt (referenceWaist γ b d)) s x) → flatRadius x ≤ T.a * (Real.cosh 1 + 1) := by
  obtain ⟨hr, hK, hL, -, -⟩ := hP
  obtain ⟨hc, he, hs, hn, hm⟩ := hχ
  obtain ⟨S₂, ε₂, C₂, hS₂, ⟨hε₂, hε₂1⟩, _, half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S₁, ε₁, C₁, hS₁, ⟨hε₁, hε₁1⟩, _, full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [half, full, waist_eventually_small gp (show (0 : ℝ) < 1 / 5 by norm_num), referenceWaist_varsigma γ b] with d half full small hv F hF X hX
  obtain ⟨-, ⟨hz, ho, hB, hV, hD, hg, hq, hatt, s₁, s₂, s₃, -⟩, -⟩ := hX
  have ρ1 : Real.sqrt (referenceWaist γ b d) ≤ 1 / 5 := small _ hv
  constructor
  · intro i T
    obtain ⟨rg, -⟩ := full F hF X.z hz X.hu X.hu1 X.h ho i (X.B i) (X.gap i) (hB i)
    have v := rg.1
    have fs := fullScaled_of X.h X.hu X.hu1 i (X.B i) (X.gap i) χ (s₁ i) (r := X.R) fun Y hY => s₃.2.1 (.inl i) Y hY
    refine ⟨v, fun y hy => (fs.2 y ?_).2, fun s y x hy e => full_core_tail v hy ((fullAxesAt X.A X.hu X.hu1 i).injective (add_left_cancel e))⟩
    exact (core_radius_le v.2.1.1 ((fullRad_facts v).2.1 y) hy).trans v.2.1.2.2.2
  · intro j T
    have rg := half F hF X.z hz X.a X.V X.v hV hD j
    have v : T.valid _ := rg.1
    have sc := s₂ j
    refine ⟨v, fun y hs hy => ?_, fun s y x hs hy hx e => half_core_tail v (by linarith) hs hy hx ((halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle j)).injective (add_left_cancel e))⟩
    obtain ⟨m, k⟩ := sc.2.1 y ⟨hs, (core_radius_le v.2.1.1 ((halfRad_facts v).2.1 y hs) hy).trans v.2.1.2.2.2⟩
    rw [zero_add]
    exact (s₃.2.1 (.inr j) _ m).trans k

/-- **The neck charts are the cores of the bridges** for `|σ| ≤ S - 1`, where `S` is the length of the neck. -/
theorem matched_neck_core {γ b : ℕ} [NeZero γ] [NeZero b] {d r : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (X : SteklovLean.Realization.Assembly.DoublingData γ b r d) (F : IndependentDoublingForces γ b) (χ ψ : ℝ → ℝ) (α : ℝ) (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient) (κ G) :
    let c := matchedCharts hd hd1 X.hu X.hu1 F X.z X.h X.a χ ψ X.B X.gap X.V X.v ZF ZH κ G
    (∀ j, c.aF j = (fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ).a ∧ ∀ v : ℝ × ℝ, |v.1| ≤ neckLen γ b hd F (.inl j) - 1 →
      c.pF j + c.qF j (c.YF j v) = centrePoint X.A (.inl (residue γ j)) + fullAxesAt X.A X.hu X.hu1 (residue γ j) ((fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ).core v)) ∧
    ∀ j, c.aH j = ((X.D χ α).chartBridge X.a (residue b j)).a ∧ ∀ v : ℝ × ℝ, |v.1| ≤ neckLen γ b hd F (.inr j) - 1 →
      0 + c.qH j (c.YH j v) = 0 + halfFrame (realizationCriticalParameter d) (X.A.boundaryAngle (residue b j)) (coreChart ((X.D χ α).chartBridge X.a (residue b j)) v) := by
  intro c
  refine ⟨fun j => ⟨rfl, fun v hv => ?_⟩, fun j => ⟨rfl, fun v hv => ?_⟩⟩
  · have e : c.YF j v = (fullModel X.h X.hu X.hu1 (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) χ).core v := by
      rw [FullBridge.core_eq]
      exact ite_eq_left hv
    rw [e]
    rfl
  · have e : c.YH j v = coreChart ((X.D χ α).chartBridge X.a (residue b j)) v := ite_eq_left hv
    rw [e]
    rfl


end Steklov.Realization.Analytic
