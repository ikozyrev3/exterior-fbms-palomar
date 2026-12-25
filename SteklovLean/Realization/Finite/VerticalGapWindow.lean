module

public import SteklovLean.Realization.Finite.BoundaryPhysicalRadialHolder
public import SteklovLean.Realization.Finite.VerticalGapArea

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def boundaryBaseHeight (c θ : ℝ) (W : ℝ × ℝ → ℝ × ℝ) (z : ℂ) :=
  nativeBoundaryChartHeight c θ (W (z.re,z.im))

theorem boundaryBaseHeight_area_uniform {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {W : ℝ × ℝ → ℝ × ℝ} (hs : ContDiffAt ℝ ∞ W 0) (h0 : W 0 = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t A : ℝ, 0 < t ∧ 0 < A ∧ ∀ θ r : ℝ, 0 < r → r < t →
      let S := complexHalfAnnulus r (2*r)
      let Q := fun z => heightGraphAreaDensity (boundaryBaseHeight c θ W) z-1
      MemScaledHolder S 4 α r Q ∧ scaledHolderNorm S 4 α r Q ≤ A*r^2 := by
  let g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => W p.2 + (Real.artanh c,0)
  have he : nativeBoundaryPhysicalInverse c 0 g = W := by
    funext x; simp [nativeBoundaryPhysicalInverse,g]
  have hh := nativeBoundary_physicalHeight_zero_first_jet hc hc1 0 g (he.symm ▸ hs) (by rw [he,h0])
  rw [he] at hh
  obtain ⟨t,A,ht,hA,hbound⟩ :=
    heightGraphAreaDensity_sub_one_halfAnnulus hh.1 hh.2.2 4 hα hα1
  refine ⟨t,A,ht,hA,?_⟩
  intro θ r hr hrt
  have hrw : boundaryBaseHeight c θ W = boundaryBaseHeight c 0 W := by
    funext z
    simp only [boundaryBaseHeight,nativeBoundaryChartHeight,zero_add]
    rw [add_comm θ,articleAnnulusVerticalParam_azimuth_shift]
  rw [hrw]
  exact hbound r hr hrt

/-- Logarithm control with constants independent of the force, using
only the fixed lower waist ratio and the uniform upper ratio two. -/
theorem gap_log_waist_bound {a τ r u X : ℝ} (hτ : 0 < τ) (hu : 0 < u)
    (ha : τ*u/2 ≤ a) (ha' : a ≤ 2*τ) (hr : 0 < r)
    (hs : |Real.log τ| ≤ X) (hx : 1+|Real.log r| ≤ X) :
    1+|Real.log (2/a*r)| ≤ (2+|Real.log (4/u)|)*X := by
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb : 1 ≤ 2*τ/a := (one_le_div hpos).mpr ha'
  have hc : 2*τ/a ≤ 4/u := by
    rw [div_le_div_iff₀ hpos hu]; linarith
  have hd := Real.log_le_log (by positivity) hc
  have he : Real.log (2/a*r) = Real.log (2*τ/a) - Real.log τ + Real.log r := by
    rw [Real.log_mul (by positivity) hr.ne',Real.log_div (by norm_num) hpos.ne',
      Real.log_div (by positivity) hpos.ne',Real.log_mul (by norm_num) hτ.ne']
    ring
  rw [he]
  have hX : 1 ≤ X := by linarith [abs_nonneg (Real.log r)]
  have hh := le_mul_of_one_le_right (abs_nonneg (Real.log (4/u))) hX
  have h := abs_add_le (Real.log (2*τ/a)-Real.log τ) (Real.log r)
  have h' := abs_sub (Real.log (2*τ/a)) (Real.log τ)
  rw [abs_of_nonneg (Real.log_nonneg hb)] at h'
  linarith [le_abs_self (Real.log (4/u))]

end SteklovLean.Realization.Finite
