module

public import SteklovLean.Realization.Finite.CylinderGreenField
public import SteklovLean.Realization.Finite.SelfForceAllOrdersBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Asymptotics
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Symmetry of the ORIGINAL unified coefficients, including both exceptional modes. -/
theorem robinGreenCoefficient_swap (c : ℝ) (n : ℕ) (t s : ℝ) :
    robinGreenCoefficient c n t s = robinGreenCoefficient c n s t := by
  cases n with
  | zero => exact greenZeroKernel_symm c t s
  | succ n => cases n with
    | zero => exact greenFirstKernel_symm c t s
    | succ n => exact greenHigherKernel_symm c (n + 2) t s

/-- Actual conditional Green sum is invariant under swapping the two
heights and reversing the native circle angle; no summability premise is needed. -/
theorem greenAngleNonzeroSum_swap (c t s : ℝ) (phi : Real.Angle) :
    greenAngleNonzeroSum c t s phi = greenAngleNonzeroSum c s t (-phi) := by
  unfold greenAngleNonzeroSum
  apply tsum_congr
  intro k
  rw [robinGreenCoefficient_swap]
  simp only [smul_neg, Real.Angle.cos_neg]

/-- The ORIGINAL boundary evaluation point is distinct from every
ORIGINAL interior source pole, by their actual height carriers. -/
theorem boundaryCylinderPoint_ne_interiorPole (c : ℝ) (p : InteriorCylinderPole c)
    (v : AddCircle (2 * Real.pi)) : boundaryCylinderPoint c v ≠ p.1 := by
  intro he
  have hh := congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he
  change Real.artanh c = (p.1.1 : ℝ) at hh
  exact (ne_of_lt p.2) hh

/-- Exact relation of the TWO ORIGINAL native fields. The factor TWO
comes from the source I/P normalizations and is proved, not omitted.
Both original punctured domains and the zero-mode subtraction are retained. -/
theorem interiorCylinderPoleField_boundary_eq_centered_boundaryPole {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (v : AddCircle (2 * Real.pi)) :
    interiorCylinderPoleField c p ⟨boundaryCylinderPoint c v, boundaryCylinderPoint_ne_interiorPole c p v⟩ =
      2 * (boundaryCylinderPoleField c v ⟨p.1, (boundaryCylinderPoint_ne_interiorPole c p v).symm⟩ -
        radialW p.1.1 / (2 * criticality c)) := by
  have hz : greenZeroKernel c (Real.artanh c) p.1.1 -
      radialW p.1.1 * upsilon c (Real.artanh c) / criticality c = 0 := by
    rw [greenZeroKernel_left c p.2.le]
    ring
  have hs : greenAngleNonzeroSum c (Real.artanh c) p.1.1 ((v : Real.Angle) - (p.1.2 : Real.Angle)) =
      greenAngleNonzeroSum c p.1.1 (Real.artanh c) ((p.1.2 : Real.Angle) - (v : Real.Angle)) := by
    rw [greenAngleNonzeroSum_swap]
    congr 1
    abel
  have hP : boundaryCylinderPoleField c v ⟨p.1, (boundaryCylinderPoint_ne_interiorPole c p v).symm⟩ =
      radialW p.1.1 / (2 * criticality c) + (1 / 2 : ℝ) *
        greenAngleNonzeroSum c p.1.1 (Real.artanh c) ((p.1.2 : Real.Angle) - (v : Real.Angle)) := by
    rw [boundaryCylinderPoleField,
      (boundaryCylinderPoleField_modes_hasSum hc hc1 v ⟨p.1, (boundaryCylinderPoint_ne_interiorPole c p v).symm⟩).tsum_eq]
    ring
  change greenZeroKernel c (Real.artanh c) p.1.1 -
    radialW p.1.1 * upsilon c (Real.artanh c) / criticality c +
      greenAngleNonzeroSum c (Real.artanh c) p.1.1 ((v : Real.Angle) - (p.1.2 : Real.Angle)) = _
  rw [hz, zero_add, hs, hP]
  ring

/-- Uniform original decaying-mode estimate, including frequency ONE,
for all source c>=1/2 and every native circle phase. -/
theorem boundaryPoleMode_far_exp_bound {c t : ℝ} (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1)
    (k : ℕ) (phi : Real.Angle) :
    ‖(greenDecayingMode c (k + 1) t / greenModeNu c (k + 1)) * Real.Angle.cos ((k + 1) • phi)‖ ≤
      2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) := by
  have hcpos : 0 < c := by linarith
  have hn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hnu : 0 < greenModeNu c (k + 1) := greenModeNu_pos hcpos (by omega)
  have hd : criticality c ≤ 2 * c := by unfold criticality; nlinarith
  have hlow := greenModeNu_lower_bound hcpos.le (by omega : 1 ≤ k + 1) hd
  have hy : |greenDecayingMode c (k + 1) t| ≤
      (2 * Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c))) * greenModeNu c (k + 1) := by
    calc
      _ ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) * (((k + 1 : ℕ) : ℝ) + 1) :=
        greenDecayingMode_bound c (k + 1) t
      _ ≤ Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) * (2 * greenModeNu c (k + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hnu]
  have hcos : |Real.Angle.cos ((k + 1) • phi)| ≤ 1 := by
    simpa only [← Real.Angle.cos_toReal] using Real.abs_cos_le_one (((k + 1) • phi).toReal)
  calc
    _ ≤ (|greenDecayingMode c (k + 1) t| / greenModeNu c (k + 1)) * 1 :=
      mul_le_mul_of_nonneg_left hcos (div_nonneg (abs_nonneg _) hnu.le)
    _ ≤ _ := by rw [mul_one]; exact (div_le_iff₀ hnu).mpr hy

/-- Quantitative bound for the ACTUAL centered P field on its ORIGINAL
native punctured cylinder, uniform in the pole and evaluation angles. -/
theorem boundaryCylinderPoleField_centered_far_bound {c : ℝ} (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1)
    (v : AddCircle (2 * Real.pi))
    (q : {q : HalfCylinder (Real.artanh c) // q ≠ boundaryCylinderPoint c v})
    (ht : Real.artanh c + 1 ≤ (q.1.1 : ℝ)) :
    |boundaryCylinderPoleField c v q - radialW q.1.1 / (2 * criticality c)| ≤
      4 * Real.exp (-((q.1.1 : ℝ) - Real.artanh c)) := by
  let s := (q.1.1 : ℝ) - Real.artanh c
  let r := Real.exp (-s)
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hrpos : 0 < r := Real.exp_pos _
  have hrhalf : r ≤ (1 / 2 : ℝ) := by
    dsimp [r]
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos s)).mpr
    have he := Real.add_one_le_exp s
    linarith
  have hr : r < 1 := by linarith
  let f := fun k : ℕ => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
    Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - v))
  have he (k : ℕ) : Real.exp (-((k + 1 : ℕ) : ℝ) * s) = r ^ k * r := by
    rw [show -((k + 1 : ℕ) : ℝ) * s = ((k + 1 : ℕ) : ℝ) * (-s) by ring,
      Real.exp_nat_mul, pow_succ]
  have hB : HasSum (fun k : ℕ => 2 * (r ^ k * r)) ((2 * r) * (1 - r)⁻¹) := by
    convert (hasSum_geometric_of_lt_one hrpos.le hr).mul_left (2 * r) using 1 <;> first | rfl | (funext k; ring)
  have hb : ∀ k : ℕ, ‖f k‖ ≤ 2 * (r ^ k * r) := by
    intro k
    rw [← he]
    exact boundaryPoleMode_far_exp_bound hc hc1 k _
  have hfn : Summable (fun k : ℕ => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb hB.summable
  have hcond : HasSum f (∑' k, f k) (SummationFilter.conditional ℕ) :=
    hfn.of_norm.hasSum.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))
  have hfc : (∑'[SummationFilter.conditional ℕ] k, f k) = ∑' k, f k := hcond.tsum_eq
  have hcenter : boundaryCylinderPoleField c v q - radialW q.1.1 / (2 * criticality c) = -(∑' k, f k) := by
    unfold boundaryCylinderPoleField
    change radialW q.1.1 / (2 * criticality c) - (∑'[SummationFilter.conditional ℕ] k, f k) -
      radialW q.1.1 / (2 * criticality c) = _
    rw [hfc]
    ring
  have hinv : (1 - r)⁻¹ ≤ (2 : ℝ) := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - r)).mpr (by linarith)
  rw [hcenter, abs_neg]
  calc
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' k : ℕ, 2 * (r ^ k * r) := hfn.tsum_le_tsum hb hB.summable
    _ = (2 * r) * (1 - r)⁻¹ := hB.tsum_eq
    _ ≤ (2 * r) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by dsimp [r,s]; ring


/-- Exact source d^10 radial scale on the ORIGINAL moving height. -/
theorem realizationCriticalHeight_exp_one_shift {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Real.exp (-(realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d))) =
      d ^ (10 : ℕ) * Real.exp (-x) := by
  have he : -(realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d)) =
      (10 : ℝ) * Real.log d + (-x) := by
    unfold realizationCriticalHeight
    rw [one_div, Real.log_inv]
    ring
  rw [he, Real.exp_add, show (10 : ℝ) * Real.log d = (10 : ℕ) * Real.log d by norm_num,
    Real.exp_nat_mul, Real.exp_log hd]

/-- ZERO-ORDER source O(d^10) estimate for the ACTUAL P minus its ORIGINAL
mean. It is uniform in bounded offsets, EVERY native source/evaluation
angle, and EVERY original interior point of the prescribed moving height.
There is no artificial extension or clipped moving-height carrier. -/
theorem boundaryCylinderPoleField_centered_critical_eventually_bound {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |x| ≤ M →
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      (p.1.1 : ℝ) = realizationCriticalHeight d + x → ∀ v : AddCircle (2 * Real.pi),
      |boundaryCylinderPoleField (realizationCriticalParameter d) v
        ⟨p.1, (boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩ -
          radialW p.1.1 / (2 * d)| ≤ (4 * Real.exp M) * d ^ (10 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hbound M hM, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hdomain hd0 hdhalf
  intro x hx p hp v
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0, by linarith⟩)).2
  have hfar : Real.artanh (realizationCriticalParameter d) + 1 ≤ (p.1.1 : ℝ) := by
    rw [hp]
    exact (hdomain x hx).1.le
  have hh := boundaryCylinderPoleField_centered_far_bound hc hc1 v
    ⟨p.1, (boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v).symm⟩ hfar
  rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)] at hh
  have he : Real.exp (-((p.1.1 : ℝ) - Real.artanh (realizationCriticalParameter d))) =
      d ^ (10 : ℕ) * Real.exp (-x) := by
    rw [hp]
    exact realizationCriticalHeight_exp_one_shift hd0 x
  rw [he] at hh
  have hxlow := (abs_le.mp hx).1
  have hexp : Real.exp (-x) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hexp (pow_nonneg hd0.le 10)]

/-- ZERO-ORDER source O(d^10) estimate for the ACTUAL I_p boundary trace,
uniform on every bounded offset set and ALL original native circle angles.
The original interior source and punctured boundary evaluation are explicit. -/
theorem interiorCylinderPoleField_boundary_critical_eventually_bound {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |x| ≤ M →
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      (p.1.1 : ℝ) = realizationCriticalHeight d + x → ∀ v : AddCircle (2 * Real.pi),
      |interiorCylinderPoleField (realizationCriticalParameter d) p
        ⟨boundaryCylinderPoint (realizationCriticalParameter d) v,
          boundaryCylinderPoint_ne_interiorPole (realizationCriticalParameter d) p v⟩| ≤
        (8 * Real.exp M) * d ^ (10 : ℕ) := by
  filter_upwards [boundaryCylinderPoleField_centered_critical_eventually_bound hM, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d hP hd0 hd1
  intro x hx p hp v
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  have he := interiorCylinderPoleField_boundary_eq_centered_boundaryPole hc.1 hc.2 p v
  rw [realizationCriticalParameter_criticality hd1.le] at he
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := hP x hx p hp v
  nlinarith

/-- The ORIGINAL native moving interior poles actually exist, at every
angle and simultaneously on bounded offsets. No artificial extension,
clipping, or empty moving carrier is used in the preceding estimates. -/
theorem realizationCriticalHeight_native_pole_eventually {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |x| ≤ M → ∀ theta : AddCircle (2 * Real.pi),
      ∃ p : InteriorCylinderPole (realizationCriticalParameter d),
        (p.1.1 : ℝ) = realizationCriticalHeight d + x ∧ p.1.2 = theta := by
  obtain ⟨C,hC,hbound⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hbound M hM] with d hd
  intro x hx theta
  have hfar := (hd x hx).1
  have hbase : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d + x := by linarith
  exact ⟨⟨(⟨realizationCriticalHeight d + x, hbase.le⟩, theta), hbase⟩, rfl, rfl⟩


end SteklovLean.Realization.Finite


