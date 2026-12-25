module

public import SteklovLean.Realization.Finite.BridgeProjectionUniform
public import SteklovLean.Realization.Finite.BridgeProjectionUniformJets
public import SteklovLean.Realization.Finite.ScaledHolderFromJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- The actual normalized projection error has a uniform quadratic scaled
Holder bound of arbitrary finite order on the full shrinking coordinate ball. -/
theorem physicalRadiusNormalizedError_scaled_holder (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t : ℝ, ∀ r : ℝ, 0 < r → r ≤ δ →
      let D : Set (ℝ × ℝ) := Metric.ball 0 r
      let f := fun x : ℝ × ℝ => physicalRadiusNormalizedCoordinates t x-x
      MemScaledHolder D k α r f ∧ scaledHolderNorm D k α r f ≤ C*r^2 := by
  obtain ⟨C₀,hC₀,hvalue⟩ := physicalRadiusNormalizedCoordinates_uniform_quadratic
  obtain ⟨B₁,hB₁,hfirst⟩ := physicalRadiusNormalizedError_uniform_first_jet
  obtain ⟨B₂,hB₂,hjets⟩ := physicalRadiusNormalizedError_uniform_jets (k+1)
  obtain ⟨δ₀,hδ₀,hball⟩ := Metric.mem_nhds_iff.mp hvalue
  let δ := min δ₀ 1/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀le : δ ≤ δ₀ := by dsimp [δ]; have hh := min_le_left δ₀ (1:ℝ); linarith
  have hδone : δ ≤ 1 := by dsimp [δ]; have hh := min_le_right δ₀ (1:ℝ); linarith
  let B := max C₀ (max B₁ B₂)
  have hB0 : 0 ≤ B := (by linarith [le_max_left B₁ B₂,le_max_right C₀ (max B₁ B₂)] : 1 ≤ B) |>.trans' (by norm_num)
  have hBC : C₀ ≤ B := le_max_left _ _
  have hB1 : B₁ ≤ B := (le_max_left B₁ B₂).trans (le_max_right _ _)
  have hB2 : B₂ ≤ B := (le_max_right B₁ B₂).trans (le_max_right _ _)
  let K := (k:ℝ)+1+(2:ℝ)^(1-α)
  have hK : 0 < K := by dsimp [K]; positivity
  let C := K*B+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,δ,hC,hδ,?_⟩
  intro t r hr hrδ D f
  have hr1 : r ≤ 1 := hrδ.trans hδone
  have hd (x : ℝ × ℝ) (hx : x ∈ D) (y : ℝ × ℝ) (hy : y ∈ D) : dist x y ≤ 2*r := by
    linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy,dist_triangle_right x y (0 : ℝ × ℝ)]
  have hpoint (x : ℝ × ℝ) (hx : x ∈ D) : ‖x‖ ≤ r := by
    have hh : ‖x‖ < r := by simpa [D,Metric.mem_ball,dist_zero_right] using hx
    exact hh.le
  have hcont (x : ℝ × ℝ) (hx : x ∈ D) : ContDiffAt ℝ ∞ f x :=
    (hjets t x ((hpoint x hx).trans hr1)).1
  have hreg : ContDiffOn ℝ (k+1) f D := fun x hx => ((hcont x hx).of_le (by simp)).contDiffWithinAt
  have hj : ∀ j ≤ k+1, ∀ x ∈ D, r^j*‖iteratedFDerivWithin ℝ j f D x‖ ≤ B*r^2 := by
    intro j hj x hx
    rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hx]
    have hxnorm := hpoint x hx
    have hx1 : ‖x‖ ≤ 1 := hxnorm.trans hr1
    have hxball : x ∈ Metric.ball ((0,0):ℝ × ℝ) δ₀ := by
      have hh : ‖x‖ < δ₀ := lt_of_lt_of_le (by simpa [D,Metric.mem_ball,dist_zero_right] using hx) (hrδ.trans hδ₀le)
      simpa [Metric.mem_ball,show ((0,0):ℝ × ℝ)=0 from rfl,dist_zero_right] using hh
    by_cases hj0 : j = 0
    · subst j
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      have hh := hball hxball t
      have hs : ‖x‖^2 ≤ r^2 := (sq_le_sq₀ (norm_nonneg _) hr.le).2 hxnorm
      calc
        _ ≤ C₀*‖x‖^2 := hh
        _ ≤ C₀*r^2 := mul_le_mul_of_nonneg_left hs hC₀.le
        _ ≤ B*r^2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
    · by_cases hj1 : j = 1
      · subst j
        rw [pow_one,norm_iteratedFDeriv_one]
        have hh := hfirst t x hx1
        have hprod : B₁*‖x‖ ≤ B*r := by
          exact (mul_le_mul_of_nonneg_left hxnorm (by linarith)).trans
            (mul_le_mul_of_nonneg_right hB1 hr.le)
        nlinarith [mul_le_mul_of_nonneg_left (hh.trans hprod) hr.le]
      · have hj2 : 2 ≤ j := by omega
        have hp : r^j ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 hj2
        have hh := (hjets t x hx1).2 j hj
        calc
          _ ≤ r^j*B₂ := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le _)
          _ ≤ r^2*B₂ := mul_le_mul_of_nonneg_right hp (by linarith)
          _ ≤ B*r^2 := by nlinarith [mul_le_mul_of_nonneg_right hB2 (sq_nonneg r)]
  obtain ⟨hm,hn⟩ := scaled_holder_from_jets_uniform (convex_ball _ _) Metric.isOpen_ball
    hα hα1 hr (by positivity : 0 ≤ B*r^2) hd hreg hj
  refine ⟨hm,?_⟩
  calc
    _ ≤ K*(B*r^2) := hn
    _ ≤ C*r^2 := by dsimp [C]; nlinarith [sq_nonneg r]

end SteklovLean.Realization.Finite.BridgeScale


