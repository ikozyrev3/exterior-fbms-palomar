module

public import SteklovLean.Realization.Analytic.CollarChart
public import SteklovLean.Realization.Nonlinear.NeckCutChart
public import SteklovLean.Realization.Nonlinear.SheetEstimate

@[expose] public section

/-! **The quadratic estimate on the sheets read through the collar maps of the holes**, for lem:nonlinear. The chart is `v ↦ graph (v + η v)`, with `η` small with three derivatives, as in `annulus_collar_operator`. The height is bounded through order four, `η` only through order three. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem exists_collar_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε ρ K : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 ≤ K ∧ ∀ (α c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ → ℝ × ℝ) (D D' : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 →
      IsOpen D' → Convex ℝ D' → D' ⊆ ball 0 1 → (∀ v ∈ D, v + ζ v ∈ D') → C3Bound D (1 / 8) ζ → 0 < κ → κ ≤ ε * (annulusRadius c t * r) → C4Bound D' κ h →
      (annulusRadius c t < 30 → ∀ v ∈ D', 1 ≤ ‖(patchPhase c t θ r v).1‖ ∧ 1 ≤ ‖sheetPatch c t θ r h v‖) →
      QuadraticOn β α (annulusRadius c t * r) ρ K D fun v => sheetPatch c t θ r h (v + ζ v) := by
  obtain ⟨ε₁, M₁, hε₁, hM₁, jets₁⟩ := exists_sheet_jets
  obtain ⟨ε₂, M₂, hε₂, hM₂, jets₂⟩ := exists_end_jets
  let N := M₁ + M₂ + 30
  have N32 : 32 ≤ N := by simp only [N]; linarith
  have hN : 0 ≤ 2 * N := by linarith
  have cp : (0 : ℝ) < (1 / 18) ^ 2 := by norm_num
  have hZ : unitPhases (2 * N + 30 * (2 * N)) ⊆ V := by
    rintro _ ⟨⟨x, n⟩, ⟨⟨-, hx⟩, hn⟩, rfl⟩
    exact hV x n hx (mem_sphere_zero_iff_norm.mp hn)
  obtain ⟨ρ₁, K₁, hρ₁, hK₁, near⟩ := exists_transfer_estimate fl hβ (r₀ := 30) hN cp hN (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2) hZ
  obtain ⟨ρ₂, K₂, hρ₂, hK₂, far⟩ := exists_straight_transfer fl hβ hη hV hN cp hN (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨min (ε₁ / 30) ε₂, min ρ₁ ρ₂, max K₁ K₂, by positivity, by positivity, le_max_of_le_left hK₁, ?_⟩
  intro α c t θ r κ h ζ D D' hα hα1 hc hc1 hr hr1 hD hDc hDb hD' hDc' hDb' maps hζ hκ hκR hh ext w w' m m' e hw hw' hm hm' he hmρ hmρ' hmR hmR' jw jw' jd
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  have Q0 : 0 ≤ (m + m') * e := by positivity
  obtain ⟨g1, g2, g3, g4⟩ := shift_bounds hα hα1 hD hDc hDb hζ
  simp only [sub_zero] at g1 g2 g3 g4
  have eV : (fun v => sheetPatch c t θ r h (v + ζ v)) = fun v => (patchPhase c t θ r 0).1 + (annulusRadius c t * r) • sheetScaled c t θ r h (v + ζ v) := funext fun v => sheetPatch_eq hc hc1 hr θ h _
  have lo {k : ℝ} (hk : k ≤ min ρ₁ ρ₂ * (annulusRadius c t * r)) : k ≤ ρ₁ * (annulusRadius c t * r) ∧ k ≤ ρ₂ * (annulusRadius c t * r) :=
    ⟨hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le), hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)⟩
  rw [eV]
  rcases lt_or_ge (annulusRadius c t) 30 with l | l
  · have k1 := hκR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le)
    have R1 : annulusRadius c t * r ≤ 30 := (mul_le_of_le_one_right l0.le hr1).trans l.le
    have k2 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ / 30 * 30 := mul_le_mul_of_nonneg_left R1 (by positivity)
    have k3 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ * (annulusRadius c t * r) := mul_le_mul_of_nonneg_right (by linarith) R0.le
    obtain ⟨j1, j2, -⟩ := jets₁ c t θ r κ h D' hc hc1 hr hr1 hD' hDb' hκ (by linarith) (k1.trans k3) hh fun v hv => (ext l v hv).1
    have b := chartBounds_of_jets (P := (patchPhase c t θ r 0).1) (r := annulusRadius c t * r) hD' hDc' hα hα1 (by linarith : 0 ≤ N) ((norm_patch_centre hc hc1 t θ r).trans (by linarith)) j1.smooth
      (fun j hj p hp => (j1.bound j hj p hp).trans (by simp only [N]; linarith)) j2 subset_rfl fun p hp => by rw [← sheetPatch_eq hc hc1 hr θ h p]; exact (ext l p hp).2
    exact (near D D' (hd α) (hd α) _ _ _ (fun v => v + ζ v) (hd_nonneg α) (hd_nonneg α) R0 R1 b maps g4 g1 g2 g3 w w' m m' e hw hw' hm hm' he (lo hmR).1 (lo hmR').1 jw jw' jd).mono (hd_nonneg α)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) R0.le) Q0)
  · obtain ⟨j1, j2, j3⟩ := jets₂ c t θ r κ h D' hc hc1 hr hr1 hD' hDb' l hκ (hκR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)) hh
    have j1' : ∀ j ≤ 4, ∀ p ∈ D', ‖iteratedFDeriv ℝ j (sheetScaled c t θ r h) p‖ ≤ N := fun j hj p hp => (j1.bound j hj p hp).trans (by simp only [N]; linarith)
    let P' : ExteriorAmbient := EuclideanSpace.single 0 (2 * N)
    have nP : ‖P'‖ = 2 * N := by simp only [P', PiLp.norm_single, Real.norm_of_nonneg hN]
    have low (p) (hp : p ∈ D') : N ≤ ‖P' + sheetScaled c t θ r h p‖ := by
      have a := j1' 0 (by norm_num) p hp
      rw [norm_iteratedFDeriv_zero] at a
      have a2 := norm_sub_le (P' + sheetScaled c t θ r h p) (sheetScaled c t θ r h p)
      rw [add_sub_cancel_right, nP] at a2
      linarith
    have b := chartBounds_of_jets (P := P') (r := 1) hD' hDc' hα hα1 (by linarith : 0 ≤ N) nP.le j1.smooth j1' j2 subset_rfl fun p hp => by rw [one_smul]; linarith [low p hp]
    refine (far D D' (hd α) (hd α) (annulusRadius c t * r) (patchPhase c t θ r 0).1 P' _ (fun v => v + ζ v) hD (hd_nonneg α) (hd_nonneg α) R0 b maps g4 g1 g2 g3 (fun p hp => ⟨?_, by linarith [low _ (maps p hp)]⟩) w w' m m' e hw hw' hm hm' he
      (hmρ.trans (min_le_right _ _)) (hmρ'.trans (min_le_right _ _)) (lo hmR).2 (lo hmR').2 jw jw' jd).mono (hd_nonneg α) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) R0.le) Q0)
    have hp' := maps p hp
    rw [← sheetPatch_eq hc hc1 hr θ h (p + ζ p)]
    have s1 : |r * (p + ζ p).1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le _).trans (mem_ball_zero_iff.mp (hDb' hp')).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have rat := radius_ratio hc hc1 (t := t) s1
    have n1 : annulusRadius c (t + r * (p + ζ p).1) ≤ ‖(patchPhase c t θ r (p + ζ p)).1‖ := radius_le_norm c _ (θ + r * (p + ζ p).2)
    have n2 := norm_sub_norm_le (patchPhase c t θ r (p + ζ p)).1 (sheetPatch c t θ r h (p + ζ p))
    rw [norm_sub_rev] at n2
    linarith [j3 _ hp']

/-- **The quadratic estimate in the collar of a cut**, in the coordinates of `collar_chart`: `s` is the size of the patch, `R` the radius of the cut, `ε` the bound of the collar map `Φ`, `κ` the bound
of the height with four derivatives. -/
theorem collar_chart_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε₀ ρ K : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ 0 ≤ K ∧ ∀ (half : Bool) (α c t₀ θ₀ l R s κ ε : ℝ) (Φ : ℂ → ℂ) (H : ℂ → ℝ) (z₀ : ℂ) (D D' : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → IsOpen D' → Convex ℝ D' →
      D' ⊆ ball 0 1 → 0 < c → c < 1 → 0 ≤ α → α ≤ 1 → 0 < l → 0 < R → 0 < s → s ≤ R / 2 → s ≤ l → 0 < κ → ε ≤ ε₀ * (s / R) →
      ContDiffOn ℝ 4 (fun w => R⁻¹ • Φ (R • w) - w) (side half) →
      (∀ j ≤ 4, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ ε) →
      let z := fun v => z₀ + s • planeC v
      let t := t₀ + z₀.re / l
      let Λ := annulusRadius c t * (s / l)
      κ ≤ ε₀ * Λ → (∀ v ∈ D, z v ∈ side half) → (∀ v ∈ D, Φ (z v) ∈ z '' D') → C4Bound D' κ (fun v => H (z v)) →
      (annulusRadius c t < 30 → ∀ v ∈ D', 1 ≤ ‖(normalPhase c (centreMark t₀ θ₀ l (z v))).1‖ ∧ 1 ≤ ‖endpoint (normalPhase c (centreMark t₀ θ₀ l (z v)), H (z v))‖) →
      QuadraticOn β α Λ ρ K D fun v => endpoint (normalPhase c (centreMark t₀ θ₀ l (Φ (z v))), H (Φ (z v))) := by
  obtain ⟨ε₀, ρ, K, hε₀, hρ, hK, main⟩ := exists_collar_quadratic fl hβ hη hV
  refine ⟨min ε₀ (1 / 48), ρ, K, by positivity, hρ, hK, ?_⟩
  intro half α c t₀ θ₀ l R s κ ε Φ H z₀ D D' hD hDc hDb hD' hDc' hDb' hc hc1 hα hα1 hl hR hs hsR hsl hκ hε cΦ bΦ z t Λ hκΛ hz hΦ hH ext
  obtain ⟨bη, eη⟩ := collar_shift hR hs hsR cΦ bΦ z₀ hD hz
  let ζ := fun v => Complex.equivRealProdCLM (s⁻¹ • (Φ (z₀ + s • planeC v) - (z₀ + s • planeC v)))
  have r0 : 0 < s / l := by positivity
  have inj : Function.Injective z := fun v w h => by
    have h1 : s • planeC v = s • planeC w := add_left_cancel h
    exact Complex.equivRealProdCLM.symm.injective (smul_right_injective ℂ hs.ne' h1)
  have mem (v) (hv : v ∈ D) : v + ζ v ∈ D' := by
    obtain ⟨w, hw, e⟩ := hΦ v hv
    have : v + ζ v = w := inj ((eη v).trans e.symm)
    rw [this]; exact hw
  have ph (v : ℝ × ℝ) : normalPhase c (centreMark t₀ θ₀ l (z v)) = patchPhase c t (θ₀ + z₀.im / l) (s / l) v := by
    have mk : centreMark t₀ θ₀ l (z v) = (t + s / l * v.1, θ₀ + z₀.im / l + s / l * v.2) := by
      refine Prod.ext ?_ ?_
      · change t₀ + (z₀ + s • planeC v).re / l = t₀ + z₀.re / l + s / l * v.1
        rw [Complex.add_re, Complex.smul_re, planeC_apply, smul_eq_mul]; ring
      · change θ₀ + (z₀ + s • planeC v).im / l = θ₀ + z₀.im / l + s / l * v.2
        rw [Complex.add_im, Complex.smul_im, planeC_apply, smul_eq_mul]; ring
    rw [mk]; rfl
  have small : 6 * ε * (R / s) ≤ 1 / 8 := by
    have h1 : ε ≤ 1 / 48 * (s / R) := hε.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 6 * (R / s))
    have h3 : 1 / 48 * (s / R) * (6 * (R / s)) = 1 / 8 := by field_simp; norm_num
    linarith
  have l0 := annulusRadius_pos hc hc1 t
  have q := main α c t (θ₀ + z₀.im / l) (s / l) κ (fun v => H (z v)) ζ D D' hα hα1 hc hc1 r0 ((div_le_one hl).mpr hsl) hD hDc hDb hD' hDc' hDb' mem (bη.mono small) hκ
    (hκΛ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) hH fun lt v hv => by
      have := ext lt v hv
      rw [ph] at this
      exact this
  refine q.congr hD fun v _ => ?_
  have e : z (v + ζ v) = Φ (z v) := eη v
  change endpoint _ = endpoint (patchPhase c t (θ₀ + z₀.im / l) (s / l) (v + ζ v), H (z (v + ζ v)))
  rw [← ph, e]


end Steklov.Realization.Nonlinear
