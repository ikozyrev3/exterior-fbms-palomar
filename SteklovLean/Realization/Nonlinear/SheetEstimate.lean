module

public import SteklovLean.Realization.Analytic.StackingSheetOperator
public import SteklovLean.Realization.Nonlinear.SheetPatchEstimate

@[expose] public section

/-! **The quadratic estimate on the patches of the sheets of the constructed surfaces**, for lem:nonlinear: away from the centres (or the marks) at the distance `ρ`, and on the ends. The patches and the conditions are
those of `SheetComparison` and `StackSheetComparison`. The constants do not depend on `τ` and `d`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **The quadratic estimate for the chart `X` on `D` at the scale `R`**: for `w`, `w'` in the ball of radius `ρ min(1, R)` of `C^{2,α}`, the remainders differ by `(K/R)(m + m') e` in `C^{0,α}`. -/
def QuadraticOn (β : Phase × ℝ → Phase) (α R ρ K : ℝ) (D : Set (ℝ × ℝ)) (X : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → m ≤ ρ * R → m' ≤ ρ * R →
    VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
    HB D (hd α) (K / R * ((m + m') * e)) fun p => Nonlinear.chartRemainder β X R w p - Nonlinear.chartRemainder β X R w' p

theorem QuadraticOn.mono {β : Phase × ℝ → Phase} {α R ρ ρ' K K' : ℝ} {D : Set (ℝ × ℝ)} {X : ℝ × ℝ → ExteriorAmbient} (h : QuadraticOn β α R ρ K D X) (hR : 0 < R) (hρ : ρ' ≤ ρ) (hK : K ≤ K') :
    QuadraticOn β α R ρ' K' D X := fun w w' m m' e hw hw' hm hm' he a a' b b' jw jw' jd =>
  (h w w' m m' e hw hw' hm hm' he (a.trans hρ) (a'.trans hρ) (b.trans (mul_le_mul_of_nonneg_right hρ hR.le)) (b'.trans (mul_le_mul_of_nonneg_right hρ hR.le)) jw jw' jd).mono (hd_nonneg α)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK hR.le) (by positivity))

theorem QuadraticOn.congr {β : Phase × ℝ → Phase} {α R ρ K : ℝ} {D : Set (ℝ × ℝ)} {X Y : ℝ × ℝ → ExteriorAmbient} (hD : IsOpen D) (h : QuadraticOn β α R ρ K D X) (e : ∀ p ∈ D, Y p = X p) :
    QuadraticOn β α R ρ K D Y := fun w w' m m' b hw hw' hm hm' hb a a' c c' jw jw' jd =>
  (h w w' m m' b hw hw' hm hm' hb a a' c c' jw jw' jd).congr fun p hp => by
    have ev : Y =ᶠ[𝓝 p] X := Filter.eventuallyEq_of_mem (hD.mem_nhds hp) e
    rw [chartRemainder_congr_chart ev, chartRemainder_congr_chart ev]

/-- **Near the sphere and far from it in one statement.** The exterior condition is needed only where `λ < 30`. -/
theorem exists_graph_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) :
    ∃ ε ρ K : ℝ, 0 < ε ∧ 0 < ρ ∧ 0 ≤ K ∧ ∀ (α c t θ r κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → 0 < c → c < 1 → 0 < r → r ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < κ →
      κ ≤ ε * (annulusRadius c t * r) → C4Bound D κ h → (annulusRadius c t < 30 → ∀ v ∈ D, 1 ≤ ‖(patchPhase c t θ r v).1‖ ∧ 1 ≤ ‖sheetPatch c t θ r h v‖) →
      QuadraticOn β α (annulusRadius c t * r) ρ K D (sheetPatch c t θ r h) := by
  obtain ⟨ε₁, ρ₁, K₁, hε₁, hρ₁, hK₁, near⟩ := exists_sheet_estimate fl hβ hη hV
  obtain ⟨ε₂, ρ₂, K₂, hε₂, hρ₂, hK₂, far⟩ := exists_end_estimate fl hβ hη hV
  refine ⟨min (ε₁ / 30) ε₂, min ρ₁ ρ₂, max K₁ K₂, by positivity, by positivity, le_max_of_le_left hK₁, ?_⟩
  intro α c t θ r κ h D hα hα1 hc hc1 hr hr1 hD hDc hDb hκ hκR hh ext
  have l0 := annulusRadius_pos hc hc1 t
  have R0 : 0 < annulusRadius c t * r := mul_pos l0 hr
  rcases lt_or_ge (annulusRadius c t) 30 with l | l
  · have k1 := hκR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) R0.le)
    have R1 : annulusRadius c t * r ≤ 30 := (mul_le_of_le_one_right l0.le hr1).trans l.le
    have k2 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ / 30 * 30 := mul_le_mul_of_nonneg_left R1 (by positivity)
    have k3 : ε₁ / 30 * (annulusRadius c t * r) ≤ ε₁ * (annulusRadius c t * r) := mul_le_mul_of_nonneg_right (by linarith) R0.le
    have q : QuadraticOn β α (annulusRadius c t * r) ρ₁ K₁ D (sheetPatch c t θ r h) := near α c t θ r κ h D hα hα1 hc hc1 hr hr1 hD hDc hDb hκ (by linarith) (k1.trans k3) hh (ext l)
    exact q.mono R0 (min_le_left _ _) (le_max_left _ _)
  · have q : QuadraticOn β α (annulusRadius c t * r) ρ₂ K₂ D (sheetPatch c t θ r h) := far α c t θ r κ h D hα hα1 hc hc1 hr hr1 hD hDc hDb l hκ (hκR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) R0.le)) hh
    exact q.mono R0 (min_le_right _ _) (le_max_right _ _)

/-- `1 + t` is at most `(2/a) λ(t)` if the neck scale is at least `a`. -/
theorem one_add_le_radius {a c t : ℝ} (ha : 0 < a) (hc : a ≤ neckScale c) : 1 + t ≤ 2 / a * annulusRadius c t := by
  have h1 : t ≤ Real.cosh t := (le_abs_self t).trans ((Real.self_le_sinh_iff.mpr (abs_nonneg t)).trans ((Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs t)))
  have h2 := Real.one_le_cosh t
  have h3 : a * Real.cosh t ≤ annulusRadius c t := mul_le_mul_of_nonneg_right hc (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith

/-- **The sheets and the ends of the stacking.** For every height with growth `|b| ≤ L τ |log τ|` and weights `∑ |w| ≤ L τ`, at all `t ≥ T₀`. -/
theorem stacking_sheet_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {L : ℝ} (hL : 0 < L) :
    ∃ ε ρ₀ K : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ Real.exp (-1) → ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (u : stackCylinder → ℝ), |b| ≤ L * (τ * |Real.log τ|) → ∑ j, |w j| ≤ L * τ →
      (∀ r : ℝ, 0 < r → ∀ (x : ℝ × ℝ) (hx : x ∈ wallRegion v r), u (⟨x.1, hx.1⟩, (x.2 : AddCircle (2 * Real.pi))) = wallField b v w x) →
      ∀ (α ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * |Real.log τ| * (1 + |Real.log ρ|) ≤ ε * r → T₀ ≤ t →
        (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ) →
        (annulusRadius (4 / 5) t < 30 → ∀ x ∈ D, 1 ≤ ‖outerSheet (4 / 5) u (cylinderPoint T₀ (t + r * x.1, θ + r * x.2))‖) →
        QuadraticOn β α (annulusRadius (4 / 5) t * r) ρ₀ K D fun x => outerSheet (4 / 5) u (cylinderPoint T₀ (t + r * x.1, θ + r * x.2)) := by
  obtain ⟨ε, ρ₀, K, hε, hρ₀, hK, main⟩ := exists_graph_quadratic fl hβ hη hV
  obtain ⟨H, hH, height⟩ := wall_height_bound_four
  let E := H * (3 * L) * (2 / (12 / 25))
  have E0 : 0 < E := by positivity
  refine ⟨ε / E, ρ₀, K, by positivity, hρ₀, hK, ?_⟩
  intro τ hτ hτ1 J _ b v w u hb hw hu α ρ r t θ D hα hα1 hD hDc hDb hρ hρ1 hr hrρ hκ ht hreg ext
  have hr1 := hrρ.trans hρ1
  have l0 := annulusRadius_pos (c := 4 / 5) (by norm_num) (by norm_num) t
  have l1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_le_iff_le_exp hτ).mpr hτ1
    rw [abs_of_nonpos (by linarith)]; linarith
  let σ := τ * |Real.log τ|
  have σ0 : 0 < σ := by positivity
  have hw' : ∑ j, |w j| ≤ L * σ := hw.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hτ.le l1) hL.le)
  have t0 : 0 ≤ t := wall_pos.trans ht
  have value (x : ℝ × ℝ) (hx : x ∈ wallRegion v ρ) : outerSheet (4 / 5) u (cylinderPoint T₀ x) = endpoint (normalPhase (4 / 5) x, wallField b v w x) := by
    rw [cylinderPoint_eq hx.1]
    exact outerSheet_planar u (wallField b v w) x hx.1 (hu ρ hρ x hx)
  let h : ℝ × ℝ → ℝ := fun x => wallField b v w (t + r * x.1, θ + r * x.2)
  have top (x) (hx : x ∈ D) : t + r * x.1 ≤ t + 1 := by
    have h3 : |r * x.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le x).trans (mem_ball_zero_iff.mp (hDb hx)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith [(abs_le.mp h3).2]
  have hh : C4Bound D (H * (|b| * (1 + (t + 1)) + ∑ j, |w j|) * (1 + |Real.log ρ|)) h := height b v w ρ r t θ (t + 1) D hρ hρ1 hr hrρ fun x hx => ⟨hreg x hx, top x hx⟩
  let κ := E * (σ * (1 + |Real.log ρ|)) * annulusRadius (4 / 5) t
  have κ0 : 0 < κ := by positivity
  have le : H * (|b| * (1 + (t + 1)) + ∑ j, |w j|) * (1 + |Real.log ρ|) ≤ κ := by
    have a1 : |b| * (1 + (t + 1)) + ∑ j, |w j| ≤ 3 * L * σ * (1 + t) := by
      have := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1 + (t + 1))
      have p : 0 ≤ L * σ := by positivity
      nlinarith [mul_nonneg p t0]
    have a2 : 1 + t ≤ 2 / (12 / 25) * annulusRadius (4 / 5) t := one_add_le_radius (by norm_num) stack_scale.ge
    calc _ ≤ H * (3 * L * σ * (2 / (12 / 25) * annulusRadius (4 / 5) t)) * (1 + |Real.log ρ|) := by
          gcongr
          exact a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
      _ = κ := by simp only [κ, E]; ring
  have small : κ ≤ ε * (annulusRadius (4 / 5) t * r) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ E0.le) l0.le
    rwa [show E * (ε / E * r) * annulusRadius (4 / 5) t = ε * (annulusRadius (4 / 5) t * r) by field_simp] at this
  have eq (x) (hx : x ∈ D) : outerSheet (4 / 5) u (cylinderPoint T₀ (t + r * x.1, θ + r * x.2)) = sheetPatch (4 / 5) t θ r h x := value _ (hreg x hx)
  refine (main α (4 / 5) t θ r κ h D hα hα1 (by norm_num) (by norm_num) hr hr1 hD hDc hDb κ0 small (hh.mono le) fun l x hx => ⟨?_, ?_⟩).congr hD eq
  · exact annulusPosition_norm_ge_one_of_boundary (by norm_num) (by norm_num) (hreg x hx).1
  · rw [← eq x hx]; exact ext l x hx

section Doubling
variable {I J : Type} [Fintype I] [Fintype J]

/-- **The sheets of the doubling at the distance `ρ` from the centres**, up to the height `artanh c + 10 log(1/d) + 3`. -/
theorem doubling_sheet_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {L : ℝ} (hL : 0 < L) :
    ∃ ε ρ₀ K : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) →
      ∀ (α τ ρ r t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < τ → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * (d⁻¹ + |Real.log ρ|) ≤ ε * r →
        let c := realizationCriticalParameter d
        Real.artanh c ≤ t → (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) →
        (annulusRadius c t < 30 → ∀ v ∈ D, 1 ≤ ‖outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2))‖) →
        QuadraticOn β α (annulusRadius c t * r) ρ₀ K D fun v => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2)) := by
  obtain ⟨ε, ρ₀, K, hε, hρ₀, hK, main⟩ := exists_graph_quadratic fl hβ hη hV
  obtain ⟨H, hH, bound⟩ := doubling_height_bound_four (I := I) (J := J)
  refine ⟨ε / (4 * (H * (1 + L))), ρ₀, K, by positivity, hρ₀, hK, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hb hd hd1
  change 0 < d at hd
  intro A hm hA α τ ρ r t θ i D hα hα1 hD hDc hDb hτ hρ hρ1 hr hrρ hκ c ht hreg ext
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have hr1 := hrρ.trans hρ1
  obtain ⟨b1, b2⟩ := hb A hA τ ρ r t θ i D hτ hρ hρ1 hr hrρ hreg
  have m0 := mass_nonneg A
  let σ := τ * (d⁻¹ + |Real.log ρ|)
  have σ0 : 0 < σ := by positivity
  have le : H * heightBound τ d ρ A ≤ H * (1 + L) * σ := by
    have : heightBound τ d ρ A = (1 + mass A) * σ := by simp only [heightBound, σ]; ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) σ0.le) hH.le
  have l4 : 1 / 4 ≤ annulusRadius c t := (critical_neck_lower hd hd1).trans (le_mul_of_one_le_right (neckScale_pos hc.1 hc.2).le (Real.one_le_cosh t))
  have small : H * (1 + L) * σ ≤ ε * (annulusRadius c t * r) := by
    have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ H * (1 + L))
    have h2 : H * (1 + L) * (ε / (4 * (H * (1 + L))) * r) = ε * (1 / 4 * r) := by field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l4 hr.le) hε.le)
  let h := doublingHeight τ d A i t θ r
  have eq (v) (hv : v ∈ D) : outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2)) = sheetPatch c t θ r h v :=
    outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => h v) (x := (t + r * v.1, θ + r * v.2)) (hreg v hv).1 (b2 v hv)
  refine (main α c t θ r (H * (1 + L) * σ) h D hα hα1 hc.1 hc.2 hr hr1 hD hDc hDb (by positivity) small (b1.mono le) fun l v hv => ⟨?_, ?_⟩).congr hD eq
  · exact annulusPosition_norm_ge_one_of_boundary hc.1 hc.2 (hreg v hv).1
  · rw [← eq v hv]; exact ext l v hv

/-- **The ends of the doubling**, `t ≥ artanh c + 10 log(1/d)`, unit patches. No condition on the exterior is needed. -/
theorem doubling_end_quadratic {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {L : ℝ} (hL : 0 < L) :
    ∃ ε ρ₀ K : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d + 1) → ∀ (α τ t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < τ → τ / d ≤ ε →
        let c := realizationCriticalParameter d
        realizationCriticalHeight d ≤ t → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
        QuadraticOn β α (annulusRadius c t) ρ₀ K D fun v => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + v.1, θ + v.2)) := by
  obtain ⟨ε, ρ₀, K, hε, hρ₀, hK, main⟩ := exists_graph_quadratic fl hβ hη hV
  obtain ⟨H, hH, bound⟩ := end_height_bound_four (I := I) (J := J) hL
  refine ⟨ε / (8 * H), ρ₀, K, by positivity, hρ₀, hK, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds, (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with d hb hd hd1 hde
  change 0 < d at hd
  intro A hm hA top α τ t θ i D hα hα1 hD hDc hDb hτ hκ c ht hreg
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  have g1 : 1 ≤ Real.log (1 / d) := by
    have := (Real.log_lt_iff_lt_exp hd).mpr hde
    rw [one_div, Real.log_inv]; linarith
  have hHt : realizationCriticalHeight d = Real.artanh c + 10 * Real.log (1 / d) := rfl
  have t10 : 10 ≤ t := by linarith
  have n4 : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  have l30 : 30 ≤ annulusRadius c t := by
    have h1 : 1 / 4 * Real.cosh t ≤ annulusRadius c t := mul_le_mul_of_nonneg_right n4 (Real.cosh_pos t).le
    have h2 : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have h3 : Real.exp 10 ≤ Real.exp t := Real.exp_le_exp.mpr t10
    have h4 : (240 : ℝ) ≤ Real.exp 10 := by
      have e : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      exact (by norm_num : (240 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10)
    linarith
  have hh := hb A hm hA top τ t θ i D hτ (by linarith) hDb hreg
  have small : H * (τ / d) * (1 + t) ≤ ε * (annulusRadius c t * 1) := by
    have h1 : 1 + t ≤ 2 / (1 / 4) * annulusRadius c t := one_add_le_radius (by norm_num) n4
    calc H * (τ / d) * (1 + t) ≤ H * (ε / (8 * H)) * (2 / (1 / 4) * annulusRadius c t) := by gcongr
      _ = _ := by field_simp; ring
  have eq (v) (hv : v ∈ D) : outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + v.1, θ + v.2)) =
      sheetPatch c t θ 1 (fun v => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2)) v := by
    have up : Real.artanh c < t + v.1 := by linarith [hreg v hv]
    have e := outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2)) (x := (t + v.1, θ + v.2)) up.le
      (by rw [doublingSheets_factor]; exact congrArg _ (end_field_value hd hd1 A hA up))
    rw [e]
    simp only [auxSheet, sheetPatch, patchPhase, one_mul]
  have q := (main α c t θ 1 (H * (τ / d) * (1 + t)) _ D hα hα1 hc.1 hc.2 one_pos le_rfl hD hDc hDb (by positivity) small hh fun l => absurd l (not_lt.mpr l30)).congr hD eq
  rwa [mul_one] at q

end Doubling


end Steklov.Realization.Nonlinear
