module

public import SteklovLean.Realization.Finite.BoundaryInteriorDecay
public import SteklovLean.Realization.Finite.BoundaryPolePullback
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The original boundary source, observed at ANY moving interior pole,
has scaled height limit 1/2 with a uniform linear rate. The radial zero
mode and actual centered Fourier remainder are both retained. -/
theorem criticalBoundaryAtInterior_height_linear_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      |(p.1.1 : ℝ)-realizationCriticalHeight d| ≤ M → ∀ v : AddCircle (2*Real.pi),
      |d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) v p.1-1/2| ≤ A*d := by
  obtain ⟨D,hD,hwbound⟩ := one_sub_radialW_critical_allOrders_bound 0
  let C := 4*Real.exp M
  let B := D*Real.exp (2*M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [boundaryCylinderPoleField_centered_critical_eventually_bound hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hd1
  intro p hp v
  have hd : 0 < d := hdpos
  let x := (p.1.1 : ℝ)-realizationCriticalHeight d
  have hx : |x| ≤ M := hp
  have hheight : (p.1.1 : ℝ) = realizationCriticalHeight d+x := by dsimp [x]; ring
  have hh := hb x hx p hheight v
  have hw := hwbound d M x hd hx
  simp only [iteratedDeriv_zero] at hw
  rw [← hheight] at hw
  have hpow : d^(10 : ℕ) ≤ 1 := pow_le_one₀ hd.le hd1.le
  have hpow20 : d^(20 : ℕ) ≤ d := by
    calc
      d^20 = d*d^19 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1.le) hd.le
      _ = d := mul_one d
  have hw' : |1-radialW p.1.1| ≤ B*d :=
    hw.trans (mul_le_mul_of_nonneg_left hpow20 hB.le)
  have hh' : |boundaryCylinderPoleField (realizationCriticalParameter d) v
      ⟨p.1,(boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩-
      radialW p.1.1/(2*d)| ≤ C := hh.trans (by dsimp [C]; nlinarith)
  rw [boundaryCylinderPoleFieldExtension,dite_eq_right
    (boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm]
  have he : d*boundaryCylinderPoleField (realizationCriticalParameter d) v
      ⟨p.1,(boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩-1/2 =
      d*(boundaryCylinderPoleField (realizationCriticalParameter d) v
        ⟨p.1,(boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩-
        radialW p.1.1/(2*d))-(1-radialW p.1.1)/2 := by
    field_simp
    ring
  rw [he]
  have ha := abs_sub
    (d*(boundaryCylinderPoleField (realizationCriticalParameter d) v
      ⟨p.1,(boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩-
      radialW p.1.1/(2*d))) ((1-radialW p.1.1)/2)
  rw [abs_mul,abs_of_pos hd,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  nlinarith [mul_le_mul_of_nonneg_left hh' hd.le]

/-- The entire boundary-source contribution to an interior HEIGHT residual
has a linear error, for arbitrary finite original boundary sources and weights. -/
theorem criticalBoundaryAtInterior_finite_sum_height_linear_rate {J : Type*}
    [Fintype J] {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      |(p.1.1 : ℝ)-realizationCriticalHeight d| ≤ M →
      ∀ v : J → AddCircle (2*Real.pi), ∀ weight : J → ℝ,
      (∀ j, |weight j| ≤ W) →
      |∑ j, weight j*(d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (v j) p.1-1/2)| ≤ A*d := by
  obtain ⟨B,hB,hbound⟩ := criticalBoundaryAtInterior_height_linear_rate hM
  refine ⟨((Fintype.card J : ℝ)*W+1)*B,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hb hdpos
  intro p hp v weight hw
  have hd : 0 < d := hdpos
  calc
    _ ≤ ∑ j, |weight j*(d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (v j) p.1-1/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : J, W*(B*d) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hw j) (hb p hp (v j)) (abs_nonneg _) hW
    _ = (Fintype.card J : ℝ)*(W*(B*d)) := by simp
    _ ≤ ((Fintype.card J : ℝ)*W+1)*B*d := by nlinarith [mul_pos hB hd]

end SteklovLean.Realization.Finite


