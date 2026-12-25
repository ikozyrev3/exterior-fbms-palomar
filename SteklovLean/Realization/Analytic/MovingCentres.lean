module

public import SteklovLean.Realization.Analytic.SheetHoleCutoff

@[expose] public section

/-! **prop:operator, lem:continuity: moving centres.** The centres of the bridges depend on the force. `moveMap` is the identification of the sheets: near the centre `c_j` it is the translation (with a
dilation of ratio `1 + μ_j`) to the new centre, cut off at the distance `2ρ` in the conformal coordinates `(t, θ)`. It is smooth jointly in the displacements and the point, `2π`-equivariant and a
homeomorphism if the displacements are small. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic
set_option autoImplicit false

/-- The cutoff: `1` for `|z| ≤ 1` and `0` for `|z| ≥ 2`. -/
def moveCut (z : ℝ × ℝ) : ℝ := Real.smoothTransition ((4 - (z.1 ^ 2 + z.2 ^ 2)) / 3)

theorem moveCut_contDiff : ContDiff ℝ ∞ moveCut := by
  unfold moveCut
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem moveCut_one {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 ≤ 1) : moveCut z = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem moveCut_zero {z : ℝ × ℝ} (h : 4 ≤ z.1 ^ 2 + z.2 ^ 2) : moveCut z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem moveCut_compact : HasCompactSupport moveCut := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2) fun z hz => ?_
  have h : z.1 ^ 2 + z.2 ^ 2 < 4 := by
    by_contra h
    exact hz (moveCut_zero (not_lt.mp h))
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) (by norm_num), abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.1]) (by norm_num)⟩

/-- The displacement near a centre in the coordinate centred at it: `Δ + μ z`, cut off at distance `2ρ`. -/
def moveFlat (ρ : ℝ) (Δ : ℝ × ℝ) (μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := moveCut (ρ⁻¹ • z) • (Δ + μ • z)

theorem moveFlat_contDiff (ρ : ℝ) : ContDiff ℝ ∞ fun x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => moveFlat ρ x.1.1 x.1.2 x.2 := by
  unfold moveFlat
  exact (moveCut_contDiff.comp (by fun_prop)).smul (by fun_prop)

theorem moveFlat_zero {ρ : ℝ} (hρ : 0 < ρ) (Δ : ℝ × ℝ) (μ : ℝ) {z : ℝ × ℝ} (h : 2 * ρ ≤ √(z.1 ^ 2 + z.2 ^ 2)) : moveFlat ρ Δ μ z = 0 := by
  have h1 : (2 * ρ) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := (Real.le_sqrt (by positivity) (by positivity)).mp h
  unfold moveFlat
  rw [moveCut_zero, zero_smul]
  change 4 ≤ (ρ⁻¹ * z.1) ^ 2 + (ρ⁻¹ * z.2) ^ 2
  have e : (ρ⁻¹ * z.1) ^ 2 + (ρ⁻¹ * z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / ρ ^ 2 := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem moveFlat_near {ρ : ℝ} (hρ : 0 < ρ) (Δ : ℝ × ℝ) (μ : ℝ) {z : ℝ × ℝ} (h : √(z.1 ^ 2 + z.2 ^ 2) ≤ ρ) : moveFlat ρ Δ μ z = Δ + μ • z := by
  have h1 : z.1 ^ 2 + z.2 ^ 2 ≤ ρ ^ 2 := (Real.sqrt_le_left hρ.le).mp h
  unfold moveFlat
  rw [moveCut_one, one_smul]
  change (ρ⁻¹ * z.1) ^ 2 + (ρ⁻¹ * z.2) ^ 2 ≤ 1
  have e : (ρ⁻¹ * z.1) ^ 2 + (ρ⁻¹ * z.2) ^ 2 = (z.1 ^ 2 + z.2 ^ 2) / ρ ^ 2 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- The displacement is Lipschitz with a constant proportional to `|Δ|/ρ + |μ|`. -/
theorem exists_moveFlat_lipschitz : ∃ K : ℝ, 0 < K ∧ ∀ {ρ : ℝ}, 0 < ρ → ∀ (Δ : ℝ × ℝ) (μ : ℝ) (z w : ℝ × ℝ),
    ‖moveFlat ρ Δ μ z - moveFlat ρ Δ μ w‖ ≤ K * (‖Δ‖ / ρ + |μ|) * ‖z - w‖ := by
  obtain ⟨K₁, h1⟩ := (moveCut_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport moveCut_compact one_ne_zero
  have c2 : HasCompactSupport fun z : ℝ × ℝ => moveCut z • z := moveCut_compact.smul_right
  obtain ⟨K₂, h2⟩ := ((moveCut_contDiff.smul contDiff_id).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport c2 one_ne_zero
  refine ⟨K₁ + K₂ + 1, by positivity, fun {ρ} hρ Δ μ z w => ?_⟩
  have e (z : ℝ × ℝ) : moveFlat ρ Δ μ z = moveCut (ρ⁻¹ • z) • Δ + (μ * ρ) • (moveCut (ρ⁻¹ • z) • (ρ⁻¹ • z)) := by
    unfold moveFlat
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    field_simp
  have s : ‖ρ⁻¹ • z - ρ⁻¹ • w‖ = ‖z - w‖ / ρ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have b1 := h1.norm_sub_le (ρ⁻¹ • z) (ρ⁻¹ • w)
  have b2 := h2.norm_sub_le (ρ⁻¹ • z) (ρ⁻¹ • w)
  rw [s] at b1 b2
  rw [e, e, add_sub_add_comm, ← sub_smul, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (μ * ρ), abs_mul, abs_of_pos hρ]
  have n0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  calc _ ≤ K₁ * (‖z - w‖ / ρ) * ‖Δ‖ + |μ| * ρ * (K₂ * (‖z - w‖ / ρ)) :=
        add_le_add (mul_le_mul_of_nonneg_right b1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left b2 (by positivity))
    _ = (K₁ * (‖Δ‖ / ρ) + K₂ * |μ|) * ‖z - w‖ := by field_simp
    _ ≤ (K₁ + K₂ + 1) * (‖Δ‖ / ρ + |μ|) * ‖z - w‖ := by
      refine mul_le_mul_of_nonneg_right ?_ n0
      have t1 : 0 ≤ ‖Δ‖ / ρ := by positivity
      have t2 : 0 ≤ (K₁ : ℝ) := K₁.2
      have t3 : 0 ≤ (K₂ : ℝ) := K₂.2
      nlinarith [abs_nonneg μ, mul_nonneg t2 (abs_nonneg μ), mul_nonneg t3 t1]

/-- The coordinate centred at `(t₀, θ₀)`. -/
def centred (t₀ θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - t₀, wrap (p.2 - θ₀))

/-- Functions of the centred coordinate that vanish near the opposite angle are locally functions of a translate. -/
theorem centred_eventually {P E : Type*} [TopologicalSpace P] [Zero E] {g : P → ℝ × ℝ → E} {r : ℝ} (hr : r < Real.pi) (h0 : ∀ x z, r ≤ |z.2| → g x z = 0) (t₀ θ₀ : ℝ) (p : ℝ × ℝ) :
    ∃ v : ℝ × ℝ, ∀ x₀ : P, (fun x : P × (ℝ × ℝ) => g x.1 (centred t₀ θ₀ x.2)) =ᶠ[𝓝 (x₀, p)] fun x => g x.1 (x.2 - v) := by
  rcases lt_or_ge |wrap (p.2 - θ₀)| Real.pi with h | h
  · refine ⟨(t₀, θ₀ + 2 * Real.pi * round ((p.2 - θ₀) / (2 * Real.pi))), fun x₀ => ?_⟩
    have c : Tendsto (fun x : P × (ℝ × ℝ) => x.2.2 - θ₀) (𝓝 (x₀, p)) (𝓝 (p.2 - θ₀)) := by
      have : Continuous fun x : P × (ℝ × ℝ) => x.2.2 - θ₀ := by fun_prop
      exact this.tendsto (x₀, p)
    filter_upwards [c.eventually (wrap_eventually h)] with x hx
    have : centred t₀ θ₀ x.2 = x.2 - (t₀, θ₀ + 2 * Real.pi * round ((p.2 - θ₀) / (2 * Real.pi))) := by
      refine Prod.ext rfl ?_
      change wrap (x.2.2 - θ₀) = x.2.2 - (θ₀ + _)
      rw [hx]
      ring
    simp only [this]
  · refine ⟨p - (0, Real.pi), fun x₀ => ?_⟩
    have c : Continuous fun x : P × (ℝ × ℝ) => |x.2.2 - p.2| := by fun_prop
    have h2 : |((x₀, p) : P × (ℝ × ℝ)).2.2 - p.2| < Real.pi - r := by simpa using hr
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds h2)] with x hx
    have h3 := abs_wrap_sub (p.2 - θ₀) (x.2.2 - θ₀)
    rw [show x.2.2 - θ₀ - (p.2 - θ₀) = x.2.2 - p.2 by ring] at h3
    rw [h0 _ _ (show r ≤ |wrap (x.2.2 - θ₀)| by linarith), h0]
    change r ≤ |x.2.2 - (p.2 - Real.pi)|
    have h4 := abs_lt.mp hx
    rw [le_abs]
    left
    linarith

/-- The displacement of the centre `(t₀, θ₀)` as a field on the sheet. -/
def moveField (ρ t₀ θ₀ : ℝ) (Δ : ℝ × ℝ) (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := moveFlat ρ Δ μ (centred t₀ θ₀ p)

theorem abs_snd_le_radius (z : ℝ × ℝ) : |z.2| ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])

section field
variable {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) (t₀ θ₀ : ℝ)
include hρ

theorem moveField_far (Δ : ℝ × ℝ) (μ : ℝ) {p : ℝ × ℝ} (h : 2 * ρ ≤ holeDist t₀ θ₀ p) : moveField ρ t₀ θ₀ Δ μ p = 0 := moveFlat_zero hρ Δ μ h

theorem moveField_near (Δ : ℝ × ℝ) (μ : ℝ) {p : ℝ × ℝ} (h : holeDist t₀ θ₀ p ≤ ρ) : moveField ρ t₀ θ₀ Δ μ p = Δ + μ • centred t₀ θ₀ p := moveFlat_near hρ Δ μ h

include hπ
/-- **The displacement is smooth jointly in the shift, the dilation and the point.** -/
theorem moveField_contDiff : ContDiff ℝ ∞ fun x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => moveField ρ t₀ θ₀ x.1.1 x.1.2 x.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x₀, p⟩
  obtain ⟨v, hv⟩ := centred_eventually (P := (ℝ × ℝ) × ℝ) (g := fun x z => moveFlat ρ x.1 x.2 z) hπ (fun x z hz => moveFlat_zero hρ _ _ (hz.trans (abs_snd_le_radius z))) t₀ θ₀ p
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hv x₀)
  exact ((moveFlat_contDiff ρ).comp (g := fun x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => moveFlat ρ x.1.1 x.1.2 x.2) (f := fun x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (x.1, x.2 - v)) (by fun_prop)).contDiffAt

theorem moveField_lipschitz {K : ℝ} (hK : 0 ≤ K) (Δ : ℝ × ℝ) (μ : ℝ) (h : ∀ z w, ‖moveFlat ρ Δ μ z - moveFlat ρ Δ μ w‖ ≤ K * ‖z - w‖) (p q : ℝ × ℝ) :
    ‖moveField ρ t₀ θ₀ Δ μ p - moveField ρ t₀ θ₀ Δ μ q‖ ≤ K * ‖p - q‖ := by
  lift K to ℝ≥0 using hK
  have hL : LipschitzWith K (moveFlat ρ Δ μ) := LipschitzWith.of_dist_le_mul fun z w => by rw [dist_eq_norm, dist_eq_norm]; exact h z w
  have hd : Differentiable ℝ (moveField ρ t₀ θ₀ Δ μ) :=
    ((moveField_contDiff hρ hπ t₀ θ₀).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Δ, μ), p))).differentiable (by simp)
  have b : ∀ p, ‖fderiv ℝ (moveField ρ t₀ θ₀ Δ μ) p‖₊ ≤ K := fun p => by
    obtain ⟨v, hv⟩ := centred_eventually (P := Unit) (g := fun _ z => moveFlat ρ Δ μ z) hπ (fun x z hz => moveFlat_zero hρ _ _ (hz.trans (abs_snd_le_radius z))) t₀ θ₀ p
    have hv := (hv ()).comp_tendsto (show Tendsto (fun q : ℝ × ℝ => (((), q) : Unit × (ℝ × ℝ))) (𝓝 p) (𝓝 ((), p)) from (Continuous.prodMk_right ()).tendsto p)
    have hv : moveField ρ t₀ θ₀ Δ μ =ᶠ[𝓝 p] fun q => moveFlat ρ Δ μ (q - v) := hv
    rw [hv.fderiv_eq]
    have hs : LipschitzWith (K * 1) fun q : ℝ × ℝ => moveFlat ρ Δ μ (q - v) := hL.comp (LipschitzWith.of_dist_le_mul fun a b => by simp)
    rw [mul_one] at hs
    exact norm_fderiv_le_of_lipschitz ℝ hs
  have := (lipschitzWith_of_nnnorm_fderiv_le hd b).norm_sub_le p q
  exact this
end field


end Steklov.Realization.Analytic
