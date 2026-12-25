module

public import SteklovLean.Realization.Analytic.CollarSheetOperator
public import SteklovLean.Realization.Analytic.DoublingEndOperator
public import SteklovLean.Realization.Analytic.NearIdentity

@[expose] public section

/-! **prop:operator, the sheets read through the collar map of a cut.** The sheet is a normal graph with height `H` over the base, in the coordinate `z` of the base at a centre; the
identification with the punctured catenoid is the collar map `Φ`. The chart `z ↦ graph (Φ z)` has operator and conormals close to those of the catenoid. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
open Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The comparison in a collar: the operators and the conormals along the lines `{v₀ = const}` (`ChartComparison`), and the closeness of the charts with three derivatives (`CloseCharts`), which gives
the comparison also in other coordinates (`closeCharts_comp`). -/
def CollarComparison (α R e : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop := 0 ≤ R ∧ ChartComparison α R e D Y Y' ∧ CloseCharts R e D Y Y'

theorem CollarComparison.mono {α R e e' : ℝ} {D : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : CollarComparison α R e D Y Y') (he : e ≤ e') : CollarComparison α R e' D Y Y' :=
  ⟨h.1, h.2.1.mono he, h.2.2.mono h.1 he⟩

/-- The parameters of the catenoid at the point `z` of the coordinate of a centre `(t₀, θ₀)` at the scale `l`. -/
def centreMark (t₀ θ₀ l : ℝ) (z : ℂ) : ℝ × ℝ := (t₀ + z.re / l, θ₀ + z.im / l)

/-- **Comparison on a patch in the collar of a cut.** `s` is the size of the patch in the coordinate `z`, `R` the radius of the cut, `ε` the bound for the collar map and `κ` the bound
for the height of the sheet with three derivatives on the patch. -/
theorem collar_chart : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (half : Bool) (α c t₀ θ₀ l R s κ ε : ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ) (z₀ : ℂ) (D D' : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → IsOpen D' → D ⊆ D' →
    D' ⊆ ball 0 1 → 1 / 2 ≤ c → c < 1 → 0 ≤ α → α ≤ 1 → 0 < l → 0 < R → 0 < s → s ≤ R / 2 → s ≤ l → 0 < κ → κ ≤ ε₀ * (s / l) → 0 < ε → ε ≤ ε₀ * (s / R) →
    ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side half) →
    (∀ j ≤ 4, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ ε) →
    let z := fun v => z₀ + s • planeC v
    let t := t₀ + z₀.re / l
    Real.artanh c ≤ t → (∀ v ∈ D', z v ∈ side half ∧ Real.artanh c ≤ (centreMark t₀ θ₀ l (z v)).1) → (∀ v ∈ D, Φ (z v) ∈ z '' D') → C3Bound D' κ (fun v => H (z v)) →
    CollarComparison α (annulusRadius c t * (s / l)) (C * (κ / (s / l) + ε / (s / R))) D (fun v => (normalPhase c (centreMark t₀ θ₀ l (z v))).1)
      fun v => endpoint (normalPhase c (centreMark t₀ θ₀ l (Φ (z v))), H (Φ (z v))) := by
  obtain ⟨ε₀, C, C', hε₀, hC, hC', main⟩ := annulus_collar_operator
  refine ⟨ε₀ / 6, 6 * (C + C'), by positivity, by positivity, ?_⟩
  intro half α c t₀ θ₀ l R s κ ε Φ H z₀ D D' hD hDc hD' hDD hDb hc hc1 hα hα1 hl hR hs hsR hsl hκ hκ0 hε hε0 cΦ bΦ z t ht hz hΦ hH
  obtain ⟨bη, eη⟩ := collar_shift hR hs hsR cΦ bΦ z₀ hD fun v hv => (hz v (hDD hv)).1
  let η := fun v => Complex.equivRealProdCLM (s⁻¹ • (Φ (z₀ + s • planeC v) - (z₀ + s • planeC v)))
  have r0 : 0 < s / l := by positivity
  have q0 : 0 < s / R := by positivity
  have inj : Function.Injective z := fun v w h => by
    have h1 : s • planeC v = s • planeC w := add_left_cancel h
    exact Complex.equivRealProdCLM.symm.injective (smul_right_injective ℂ hs.ne' h1)
  have mem (v) (hv : v ∈ D) : v + η v ∈ D' := by
    obtain ⟨w, hw, e⟩ := hΦ v hv
    have : v + η v = w := inj ((eη v).trans e.symm)
    rw [this]; exact hw
  have mk (v : ℝ × ℝ) : centreMark t₀ θ₀ l (z v) = (t + s / l * v.1, θ₀ + z₀.im / l + s / l * v.2) := by
    refine Prod.ext ?_ ?_
    · change t₀ + (z₀ + s • planeC v).re / l = t₀ + z₀.re / l + s / l * v.1
      rw [Complex.add_re, Complex.smul_re, planeC_apply, smul_eq_mul]; ring
    · change θ₀ + (z₀ + s • planeC v).im / l = θ₀ + z₀.im / l + s / l * v.2
      rw [Complex.add_im, Complex.smul_im, planeC_apply, smul_eq_mul]; ring
  have ph (v : ℝ × ℝ) : normalPhase c (centreMark t₀ θ₀ l (z v)) = patchPhase c t (θ₀ + z₀.im / l) (s / l) v := by rw [mk]; rfl
  let e := 6 * ε * (R / s)
  have e0 : 0 < e := by positivity
  have ee : e = 6 * (ε / (s / R)) := by simp only [e]; field_simp
  have e1 : e ≤ ε₀ := by
    have : ε / (s / R) ≤ ε₀ / 6 := (div_le_iff₀ q0).mpr hε0
    rw [ee]; linarith
  have κ1 : κ ≤ ε₀ * (s / l) := hκ0.trans (mul_le_mul_of_nonneg_right (by linarith) r0.le)
  have key (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hu : ∀ m, HB D (hd α) M (u m)) := main α c t (θ₀ + z₀.im / l) (s / l) κ e M (fun v => H (z v)) η D D' u hD hDc hD' hDD hDb mem hc hc1 ht
    (fun v hv => by have := (hz v hv).2; rwa [mk] at this) hα hα1 r0 ((div_le_one hl).mpr hsl) hκ κ1 e0 e1 hM hH bη hu
  have eY : (fun v => (normalPhase c (centreMark t₀ θ₀ l (z v))).1) = fun v => (patchPhase c t (θ₀ + z₀.im / l) (s / l) v).1 := funext fun v => by rw [ph]
  have eY' : (fun v => endpoint (normalPhase c (centreMark t₀ θ₀ l (Φ (z v))), H (Φ (z v)))) = fun v => endpoint (patchPhase c t (θ₀ + z₀.im / l) (s / l) (v + η v), H (z (v + η v))) := funext fun v => by
    have : z (v + η v) = Φ (z v) := eη v
    rw [← ph, this]
  rw [eY, eY']
  have le {C₁ : ℝ} (h0 : 0 ≤ C₁) (h2 : C₁ ≤ C + C') : C₁ * (κ / (s / l) + e) ≤ 6 * (C + C') * (κ / (s / l) + ε / (s / R)) := by
    have h1 : 0 ≤ C₁ * (κ / (s / l)) := by positivity
    have h3 : 0 ≤ 6 * (κ / (s / l) + ε / (s / R)) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    rw [ee]; linarith
  have c0 : 0 < c := by linarith
  have R0 : 0 ≤ annulusRadius c t * (s / l) := (mul_pos (annulusRadius_pos c0 hc1 t) r0).le
  obtain ⟨a1, a2, a3, a4, -, -, a5⟩ := key 0 (fun _ _ => 0) le_rfl fun _ => ⟨fun p _ => by simp, fun p _ q _ => by simp⟩
  refine ⟨R0, ChartComparison.mono ⟨a1, a2, a3, a4, fun M u hM hu => ?_⟩ (le hC (by linarith)), a5.mono R0 (le hC' (by linarith))⟩
  obtain ⟨-, -, -, -, b1, b2, -⟩ := key M u hM hu
  exact ⟨b1, b2⟩


end Steklov.Realization.Analytic.Jets
