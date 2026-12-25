module

public import SteklovLean.Realization.Finite.CylinderGreenField

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- A fixed summable majorant, independent of height and angle. -/
def boundaryPoleModeMajorant (c : ℝ) (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-1) ^ (k + 1) / greenModeNu c 1

theorem boundaryPoleModeMajorant_summable (c : ℝ) : Summable (boundaryPoleModeMajorant c) := by
  have hr : ‖Real.exp (-1)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hnat : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-1) ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hgeom := summable_geometric_of_norm_lt_one hr
  have h := ((hnat.add hgeom).div_const (greenModeNu c 1)).comp_injective Nat.succ_injective
  change Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * Real.exp (-1) ^ (k + 1) +
    Real.exp (-1) ^ (k + 1)) / greenModeNu c 1) at h
  convert h using 1
  funext k
  dsimp only [boundaryPoleModeMajorant]
  ring

theorem boundaryPoleMode_uniform_bound {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : Real.artanh c + 1 ≤ t) (k : ℕ) (φ : Real.Angle) :
    |(greenDecayingMode c (k + 1) t / greenModeNu c (k + 1)) *
      Real.Angle.cos ((k + 1) • φ)| ≤ boundaryPoleModeMajorant c k := by
  have hn : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hν : 0 < greenModeNu c 1 := greenModeNu_pos hc (by omega)
  have hνn : 0 < greenModeNu c (k + 1) := greenModeNu_pos hc (by omega)
  have hmono : greenModeNu c 1 ≤ greenModeNu c (k + 1) := by
    dsimp [greenModeNu]
    push_cast
    nlinarith
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) ≤ Real.exp (-1) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hy := greenDecayingMode_bound c (k + 1) t
  have hy' : |greenDecayingMode c (k + 1) t| ≤
      (((k + 1 : ℕ) : ℝ) + 1) * Real.exp (-1) ^ (k + 1) := by
    calc
      _ ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) * (((k + 1 : ℕ) : ℝ) + 1) := hy
      _ ≤ _ := by nlinarith
  rw [abs_mul, abs_div, abs_of_pos hνn]
  calc
    _ ≤ |greenDecayingMode c (k + 1) t| / greenModeNu c (k + 1) * 1 :=
      mul_le_mul_of_nonneg_left (by simpa only [← Real.Angle.cos_toReal] using Real.abs_cos_le_one (((k + 1) • φ).toReal)) (div_nonneg (abs_nonneg _) hνn.le)
    _ ≤ boundaryPoleModeMajorant c k := by
      rw [mul_one]
      exact (div_le_div_of_nonneg_right hy' hνn.le).trans
        (div_le_div_of_nonneg_left (by positivity) hν hmono)

/-- Literal uniform boundedness of the complete source P on t≥t0+1. -/
theorem boundaryCylinderPoleField_bounded {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) :
    ∃ C : ℝ, ∀ q : {q : HalfCylinder (Real.artanh c) // q ≠ boundaryCylinderPoint c ϑ},
      Real.artanh c + 1 ≤ (q.1.1 : ℝ) → |boundaryCylinderPoleField c ϑ q| ≤ C := by
  refine ⟨1 / |2 * criticality c| + ∑' k, boundaryPoleModeMajorant c k, ?_⟩
  intro q hq
  let f : ℕ → ℝ := fun k => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
    Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - ϑ))
  have hb : ∀ k, ‖f k‖ ≤ boundaryPoleModeMajorant c k := by
    intro k
    exact boundaryPoleMode_uniform_bound hc hq k _
  have hs : Summable f := (boundaryPoleModeMajorant_summable c).of_norm_bounded hb
  have hcond : HasSum f (∑' k, f k) (SummationFilter.conditional ℕ) :=
    hs.hasSum.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
  have heq := hcond.unique (boundaryCylinderPoleField_modes_hasSum hc hc1 ϑ q)
  have hval : (∑'[SummationFilter.conditional ℕ] k, f k) = ∑' k, f k := by
    rw [(boundaryCylinderPoleField_modes_hasSum hc hc1 ϑ q).tsum_eq]
    exact heq.symm
  change |radialW q.1.1 / (2 * criticality c) - ∑'[SummationFilter.conditional ℕ] k, f k| ≤ _
  rw [hval]
  have hsum : |∑' k, f k| ≤ ∑' k, boundaryPoleModeMajorant c k :=
    tsum_of_norm_bounded (boundaryPoleModeMajorant_summable c).hasSum hb
  have hzero : |radialW q.1.1 / (2 * criticality c)| ≤ 1 / |2 * criticality c| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (radialW_abs_le_one _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add hzero hsum)

end SteklovLean.Realization.Finite


