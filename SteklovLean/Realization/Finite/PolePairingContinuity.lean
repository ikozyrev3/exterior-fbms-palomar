module

public import SteklovLean.Realization.Finite.PoleLogMajorant

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Actual product integral of the COMPLETE source field against a weight. -/
def interiorPoleRectanglePairing (c : ℝ) (p : InteriorCylinderPole c) (R u v : ℝ)
    (w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, interiorCylinderPolePullback c p x.1 x.2 * w x
    ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))

/-- Actual finite L1 mass, used as the continuity constant. -/
def interiorPoleRectangleL1 (c : ℝ) (p : InteriorCylinderPole c) (R u v : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, ‖interiorCylinderPolePullback c p x.1 x.2‖
    ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))

theorem interiorPoleRectangleL1_nonneg (c : ℝ) (p : InteriorCylinderPole c) (R u v : ℝ) :
    0 ≤ interiorPoleRectangleL1 c p R u v := integral_nonneg (fun _ => norm_nonneg _)

/-- Quantitative continuity against the true product measure and true L1
mass: no bound on the field or continuity constant is an input. -/
theorem interiorPoleRectanglePairing_error_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w z : ℝ × ℝ → ℝ} (hw : Continuous w) (hz : Continuous z) {ε : ℝ}
    (hε : ∀ x ∈ Icc (Real.artanh c) R ×ˢ Icc u v, |w x - z x| ≤ ε) :
    |interiorPoleRectanglePairing c p R u v w - interiorPoleRectanglePairing c p R u v z| ≤
      ε * interiorPoleRectangleL1 c p R u v := by
  let μ := (volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))
  have hfield := interiorCylinderPolePullback_integrable_rectangle hc hc1 p R u v hR
  have hiw := interiorCylinderPolePullback_integrable_continuous_weight hc hc1 p R u v hR hw
  have hiz := interiorCylinderPolePullback_integrable_continuous_weight hc hc1 p R u v hR hz
  have hxAE : ∀ᵐ x : ℝ × ℝ ∂μ, x ∈ Icc (Real.artanh c) R ×ˢ Icc u v := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hb : ∀ᵐ x : ℝ × ℝ ∂μ,
      ‖interiorCylinderPolePullback c p x.1 x.2 * (w x - z x)‖ ≤
        ε * ‖interiorCylinderPolePullback c p x.1 x.2‖ := by
    filter_upwards [hxAE] with x hx
    rw [norm_mul, Real.norm_eq_abs (w x - z x), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hε x hx) (norm_nonneg _)
  have hnorm := norm_integral_le_of_norm_le (hfield.norm.const_mul ε) hb
  rw [integral_const_mul] at hnorm
  have he : (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2 * w x -
      interiorCylinderPolePullback c p x.1 x.2 * z x) = fun x : ℝ × ℝ =>
        interiorCylinderPolePullback c p x.1 x.2 * (w x - z x) := by
    funext x
    ring
  unfold interiorPoleRectanglePairing
  rw [← integral_sub hiw hiz, he]
  exact hnorm

/-- Uniform convergence of continuous weights on the physical rectangle
implies convergence of the actual COMPLETE-field product integrals. -/
theorem interiorPoleRectanglePairing_tendsto_uniformly {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {W : ℕ → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hW : ∀ n, Continuous (W n)) (hw : Continuous w)
    (hlim : TendstoUniformlyOn W w atTop (Icc (Real.artanh c) R ×ˢ Icc u v)) :
    Tendsto (fun n => interiorPoleRectanglePairing c p R u v (W n)) atTop
      (𝓝 (interiorPoleRectanglePairing c p R u v w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := interiorPoleRectangleL1 c p R u v
  have hA : 0 ≤ A := interiorPoleRectangleL1_nonneg c p R u v
  let δ := ε / (A + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδeq : δ * (A + 1) = ε := div_mul_cancel₀ ε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) δ hδ] with n hn
  have hb : ∀ x ∈ Icc (Real.artanh c) R ×ˢ Icc u v, |W n x - w x| ≤ δ := by
    intro x hx
    have h := (hn x hx).le
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have hp := interiorPoleRectanglePairing_error_bound hc hc1 p R u v hR (hW n) hw hb
  rw [Real.dist_eq]
  exact hp.trans_lt (by change δ * A < ε; nlinarith)

/-- Uniform operator-weight convergence and point evaluation convergence
give continuity of the true Jacobi residual. This is a LIMIT TOOL;
no arbitrary-test Fourier approximation is assumed to exist. -/
theorem interiorPoleRectangle_residual_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {U : ℕ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hU : ∀ n, Continuous (fun x : ℝ × ℝ => cylinderJacobi (U n) x.1 x.2))
    (hf : Continuous (fun x : ℝ × ℝ => cylinderJacobi f x.1 x.2))
    (hlim : TendstoUniformlyOn (fun n (x : ℝ × ℝ) => cylinderJacobi (U n) x.1 x.2)
      (fun x : ℝ × ℝ => cylinderJacobi f x.1 x.2) atTop (Icc (Real.artanh c) R ×ˢ Icc u v))
    (hp : Tendsto (fun n => U n p.1.1 0) atTop (𝓝 (f p.1.1 0))) :
    Tendsto (fun n => interiorPoleRectanglePairing c p R u v
      (fun x : ℝ × ℝ => cylinderJacobi (U n) x.1 x.2) - 2 * Real.pi * U n p.1.1 0) atTop
      (𝓝 (interiorPoleRectanglePairing c p R u v
        (fun x : ℝ × ℝ => cylinderJacobi f x.1 x.2) - 2 * Real.pi * f p.1.1 0)) :=
  (interiorPoleRectanglePairing_tendsto_uniformly hc hc1 p R u v hR hU hf hlim).sub
    (hp.const_mul (2 * Real.pi))


theorem cylinderJacobi_potential_bound (t : ℝ) : |2 / Real.cosh t ^ 2| ≤ 2 := by
  have hp : 0 ≤ (2 : ℝ) / Real.cosh t ^ 2 := by positivity
  rw [abs_of_nonneg hp]
  apply div_le_self (by norm_num)
  nlinarith [Real.one_le_cosh t]

/-- Uniform C2 approximation implies uniform approximation of the ACTUAL
Jacobi operator. No operator convergence is assumed as a hidden premise. -/
theorem cylinderJacobi_tendstoUniformlyOn_of_second_derivs
    {U : ℕ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (h0 : TendstoUniformlyOn (fun n (x : ℝ × ℝ) => U n x.1 x.2)
      (fun x : ℝ × ℝ => f x.1 x.2) atTop K)
    (hr : TendstoUniformlyOn (fun n (x : ℝ × ℝ) => deriv (deriv (fun t => U n t x.2)) x.1)
      (fun x : ℝ × ℝ => deriv (deriv (fun t => f t x.2)) x.1) atTop K)
    (hθ : TendstoUniformlyOn (fun n (x : ℝ × ℝ) => deriv (deriv (U n x.1)) x.2)
      (fun x : ℝ × ℝ => deriv (deriv (f x.1)) x.2) atTop K) :
    TendstoUniformlyOn (fun n (x : ℝ × ℝ) => cylinderJacobi (U n) x.1 x.2)
      (fun x : ℝ × ℝ => cylinderJacobi f x.1 x.2) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h0) (ε / 4) hε4,
    (Metric.tendstoUniformlyOn_iff.mp hr) (ε / 4) hε4,
    (Metric.tendstoUniformlyOn_iff.mp hθ) (ε / 4) hε4] with n hn0 hnr hnθ
  intro x hx
  have hval := hn0 x hx
  have hrad := hnr x hx
  have hang := hnθ x hx
  simp only [Real.dist_eq] at hval hrad hang ⊢
  let A := deriv (deriv (fun t => f t x.2)) x.1 - deriv (deriv (fun t => U n t x.2)) x.1
  let B := deriv (deriv (f x.1)) x.2 - deriv (deriv (U n x.1)) x.2
  let C := f x.1 x.2 - U n x.1 x.2
  let V := 2 / Real.cosh x.1 ^ 2
  have he : cylinderJacobi f x.1 x.2 - cylinderJacobi (U n) x.1 x.2 = A + B + V * C := by
    dsimp only [cylinderJacobi, A, B, C, V]
    ring
  have hpot : |V * C| ≤ 2 * |C| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (cylinderJacobi_potential_bound x.1) (abs_nonneg _)
  have htri := abs_add_le (A + B) (V * C)
  have htri' := abs_add_le A B
  rw [he]
  change |C| < ε / 4 at hval
  change |A| < ε / 4 at hrad
  change |B| < ε / 4 at hang
  linarith

end SteklovLean.Realization.Finite


