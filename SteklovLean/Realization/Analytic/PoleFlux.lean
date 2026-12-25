module

public import SteklovLean.Realization.Analytic.MixedHoleTraces

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval

@[expose] public section

/-! The flux of a field with a logarithmic pole through small circles around the pole. -/

noncomputable section
open Filter Set Topology
open scoped NNReal Interval
namespace Steklov.Realization.Analytic

/-- The points of the half circle of radius `S`. -/
def arcPoint (S φ : ℝ) : ℝ × ℝ := (S * Real.cos φ, S * Real.sin φ)

theorem arcPoint_radius {S : ℝ} (hS : 0 ≤ S) (φ : ℝ) : √((arcPoint S φ).1 ^ 2 + (arcPoint S φ).2 ^ 2) = S := by
  have e : (arcPoint S φ).1 ^ 2 + (arcPoint S φ).2 ^ 2 = S ^ 2 := by
    change (S * Real.cos φ) ^ 2 + (S * Real.sin φ) ^ 2 = _
    linear_combination S ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [e, Real.sqrt_sq hS]

/-- `u S` is, on the circle of radius `S`, close to `log` with coefficient one: `S u → 0` and `S ∂_r u → 1`. -/
def HasUnitPole (a t0 c σ : ℝ) (u : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
    |S * u S (sidePoint t0 c σ (arcPoint S φ))| ≤ ε ∧ |S * sideRadial a t0 c σ (u S) (arcPoint S φ) - 1| ≤ ε

theorem sideCircleFlux_pole_tendsto {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a t0 c σ V0 M : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : ℝ → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hreg : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), a ≤ (sidePoint t0 c σ (arcPoint S φ)).1 ∧
      RegularAt a (u S) (sidePoint t0 c σ (arcPoint S φ)) ∧ RegularAt a v (sidePoint t0 c σ (arcPoint S φ)))
    (hu : HasUnitPole a t0 c σ u)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      |v (sidePoint t0 c σ (arcPoint S φ)) - V0| ≤ ε)
    (hvr : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), |sideRadial a t0 c σ v (arcPoint S φ)| ≤ M) :
    Tendsto (fun S => sideCircleFlux ρ a t0 c σ S (u S) v) (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi * (ρ t0 * V0)))) := by
  have hpi := Real.pi_pos
  let C := (|ρ t0| + 1) * (|M| + |V0| + 2) + |V0|
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro e he
  let ε := min 1 (e / (2 * Real.pi * C))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : Real.pi * (C * ε) < e := by
    have h := min_le_right 1 (e / (2 * Real.pi * C))
    have h' : ε * (2 * Real.pi * C) ≤ e := (le_div_iff₀ (by positivity)).mp h
    nlinarith
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp hρ.continuousAt ε hε
  filter_upwards [hreg, hu ε hε, hv ε hε, hvr, Ioo_mem_nhdsGT hη] with S h1 h2 h3 h4 h5
  have hS : 0 < S := h5.1
  let F : ℝ → ℝ := fun φ => S * sideFlux ρ (crossRadial a (u S) v) (crossAngular (u S) v) t0 c σ (arcPoint S φ)
  have hmem {z : ℝ × ℝ} (hz : z ∈ halfAnnulus S S) : ∃ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), arcPoint S φ = z := by
    obtain ⟨z0, z1, z2⟩ := hz
    have hr : z.1 ^ 2 + z.2 ^ 2 = S ^ 2 := by
      have := le_antisymm z2 z1
      rw [← this, Real.sq_sqrt (by positivity)]
    refine ⟨Real.arcsin (z.2 / S), Real.arcsin_mem_Icc _, Prod.ext ?_ ?_⟩
    · change S * Real.cos _ = z.1
      rw [Real.cos_arcsin, show 1 - (z.2 / S) ^ 2 = (z.1 / S) ^ 2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
      field_simp
    · change S * Real.sin _ = z.2
      have hz2 : |z.2 / S| ≤ 1 := by
        rw [abs_div, abs_of_pos hS, div_le_one hS]
        exact abs_le_of_sq_le_sq (by nlinarith) hS.le
      rw [Real.sin_arcsin (abs_le.mp hz2).1 (abs_le.mp hz2).2]
      field_simp
  have hF : ContinuousOn F (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    have hcu := hasSideTraces_of_regular (a := a) (t0 := t0) (c := c) (σ := σ) (S0 := S) hS (u := u S) fun z hz => by
      obtain ⟨φ, hφ, rfl⟩ := hmem hz
      exact ⟨(h1 φ hφ).1, (h1 φ hφ).2.1⟩
    have hcv := hasSideTraces_of_regular (a := a) (t0 := t0) (c := c) (σ := σ) (S0 := S) hS (u := v) fun z hz => by
      obtain ⟨φ, hφ, rfl⟩ := hmem hz
      exact ⟨(h1 φ hφ).1, (h1 φ hφ).2.2⟩
    have hG : ContinuousOn (fun z : ℝ × ℝ => ρ (t0 + σ * z.1) * (u S (sidePoint t0 c σ z) * sideRadial a t0 c σ v z -
        v (sidePoint t0 c σ z) * sideRadial a t0 c σ (u S) z)) (halfAnnulus S S) :=
      ((hρ.comp (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn).mul
        ((hcu.value_cont.mul hcv.radial_cont).sub (hcv.value_cont.mul hcu.radial_cont))
    have hm : MapsTo (arcPoint S) (Icc (-(Real.pi / 2)) (Real.pi / 2)) (halfAnnulus S S) := fun φ hφ =>
      ⟨mul_nonneg hS.le (Real.cos_nonneg_of_mem_Icc hφ), (arcPoint_radius hS.le φ).ge, (arcPoint_radius hS.le φ).le⟩
    have hc : Continuous (arcPoint S) := by
      unfold arcPoint
      fun_prop
    refine ((continuousOn_const (c := S)).mul (hG.comp hc.continuousOn hm)).congr fun φ _ => ?_
    exact congrArg (S * ·) (sideFlux_eq _ _ _ _ _ _ _ _)
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  have hint : IntervalIntegrable F MeasureTheory.volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  have hb : ∀ φ ∈ Ι (-(Real.pi / 2)) (Real.pi / 2), ‖F φ + ρ t0 * V0‖ ≤ C * ε := by
    intro φ hφ
    rw [uIoc_of_le hle] at hφ
    have hφ' := Ioc_subset_Icc_self hφ
    obtain ⟨a1, a2⟩ := h2 φ hφ'
    have a3 := h3 φ hφ'
    have a4 := (h4 φ hφ').trans (le_abs_self M)
    have a5 : |ρ (t0 + σ * (arcPoint S φ).1) - ρ t0| ≤ ε := by
      refine (hηb (x := t0 + σ * (arcPoint S φ).1) ?_).le
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
      have e1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have e2 : |S * Real.cos φ| ≤ S := by
        rw [abs_mul, abs_of_pos hS]
        exact mul_le_of_le_one_right hS.le (Real.abs_cos_le_one φ)
      rw [e1, one_mul]
      exact e2.trans_lt h5.2
    rw [Real.norm_eq_abs]
    change |S * sideFlux _ _ _ _ _ _ _ + _| ≤ _
    rw [sideFlux_eq]
    generalize ρ (t0 + σ * (arcPoint S φ).1) = r at *
    generalize u S (sidePoint t0 c σ (arcPoint S φ)) = x at *
    generalize sideRadial a t0 c σ (u S) (arcPoint S φ) = y at *
    generalize v (sidePoint t0 c σ (arcPoint S φ)) = w at *
    generalize sideRadial a t0 c σ v (arcPoint S φ) = z at *
    have hr : |r| ≤ |ρ t0| + 1 := by
      have := abs_sub_abs_le_abs_sub r (ρ t0)
      linarith
    have hw : |w| ≤ |V0| + 1 := by
      have := abs_sub_abs_le_abs_sub w V0
      linarith
    have e1 : S * (r * (x * z - w * y)) + ρ t0 * V0 = r * ((S * x) * z - w * (S * y - 1) - (w - V0)) - (r - ρ t0) * V0 := by
      ring
    rw [e1]
    have b1 : |(S * x) * z| ≤ ε * |M| := by
      rw [abs_mul]
      exact mul_le_mul a1 a4 (abs_nonneg _) hε.le
    have b2 : |w * (S * y - 1)| ≤ (|V0| + 1) * ε := by
      rw [abs_mul]
      exact mul_le_mul hw a2 (abs_nonneg _) (by positivity)
    have b3 : |(S * x) * z - w * (S * y - 1) - (w - V0)| ≤ (|M| + |V0| + 2) * ε := by
      have t1 := abs_sub ((S * x) * z - w * (S * y - 1)) (w - V0)
      have t2 := abs_sub ((S * x) * z) (w * (S * y - 1))
      linarith
    have b4 : |r * ((S * x) * z - w * (S * y - 1) - (w - V0))| ≤ (|ρ t0| + 1) * ((|M| + |V0| + 2) * ε) := by
      rw [abs_mul]
      exact mul_le_mul hr b3 (abs_nonneg _) (by positivity)
    have b5 : |(r - ρ t0) * V0| ≤ ε * |V0| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right a5 (abs_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add b4 b5).trans (le_of_eq ?_))
    change _ = ((|ρ t0| + 1) * (|M| + |V0| + 2) + |V0|) * ε
    ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const] at hi
  have e3 : sideCircleFlux ρ a t0 c σ S (u S) v = ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), F φ :=
    (intervalIntegral.integral_const_mul _ _).symm
  have e4 : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  rw [e4, smul_eq_mul, abs_of_pos hpi, ← e3] at hi
  rw [dist_eq_norm, sub_neg_eq_add]
  exact hi.trans_lt (by linarith)

end Steklov.Realization.Analytic
