module

public import SteklovLean.Realization.Finite.GreenZeroPoleFirstJet
public import SteklovLean.Realization.Finite.PoleFieldRegularPart

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Convergence of ALL original directly regularized positive modes,
including the exceptional first frequency. -/
theorem greenRegularizedPositiveMode_summable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    Summable (fun k : ℕ => greenRegularizedHigherMode c (k + 1) s x) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    Summable.of_norm (greenRegularizedHigherMode_summable_norm hc hc1 hs x ht)

/-- Actual sum of the full regularized original positive-frequency series. -/
theorem greenRegularizedPositiveMode_hasSum {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    HasSum (fun k : ℕ => greenRegularizedHigherMode c (k + 1) s x)
      (greenRegularizedPositiveField c s x) := by
  have hh := greenRegularizedPositiveMode_summable hc hc1 hs x ht
  have he := hh.tsum_eq_zero_add
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at he
  change HasSum _ (greenRegularizedHigherMode c 1 s x +
    ∑' k : ℕ, greenRegularizedHigherMode c (k + 2) s x)
  rw [← he]
  exact hh.hasSum

/-- EXACT reconstruction from the former absolutely convergent Fourier
remainder and its reflected leading logarithm. Valid on the source radial
line too; no damping away from the pole is required. -/
theorem greenRegularizedPositiveField_eq_old_remainder {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    greenRegularizedPositiveField c s x =
      dampedLogKernel (x.1 + s - 2 * Real.artanh c) x.2 +
        2 * greenPositiveRemainderSum c x.1 s x.2 := by
  have hgap : 0 < x.1 + s - 2 * Real.artanh c := by linarith
  have hL := hasSum_dampedCosine_log hgap x.2
  have hR : Summable (fun k : ℕ => greenFourierRemainder c (k + 1) x.1 s *
      Real.cos (((k + 1 : ℕ) : ℝ) * x.2)) := by
    apply Summable.of_norm
    convert (greenFourierRemainder_modes_absolutely_summable hc hc1 ht hs.le x.2).comp_injective
      Nat.succ_injective using 1 <;> rfl
  have hh := hL.add (hR.hasSum.mul_left 2)
  have he : (fun k : ℕ => greenRegularizedHigherMode c (k + 1) s x) =
      (fun k : ℕ => -Real.exp (-((k + 1 : ℕ) : ℝ) * (x.1 + s - 2 * Real.artanh c)) *
        Real.cos (((k + 1 : ℕ) : ℝ) * x.2) / ((k + 1 : ℕ) : ℝ) +
        2 * (greenFourierRemainder c (k + 1) x.1 s * Real.cos (((k + 1 : ℕ) : ℝ) * x.2))) := by
    funext k
    unfold greenRegularizedHigherMode greenFourierRemainder
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hh' : HasSum (fun k : ℕ => greenRegularizedHigherMode c (k + 1) s x)
      (dampedLogKernel (x.1 + s - 2 * Real.artanh c) x.2 +
        2 * greenPositiveRemainderSum c x.1 s x.2) := by
    rw [he]
    exact hh
  exact (greenRegularizedPositiveMode_hasSum hc hc1 hs x ht).unique hh'

/-- Exact identification with the PREEXISTING regular part on the native
circle cylinder, with its actual source/target carriers retained. -/
theorem interiorCylinderPoleRegularPart_eq_fourier {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (q : HalfCylinder (Real.artanh c)) :
    interiorCylinderPoleRegularPart c p q =
      greenFourierPoleRegularPart c p.1.1 ((q.1 : ℝ), (cylinderPoleCoordinates p.1 q).2) := by
  rw [greenFourierPoleRegularPart, greenZeroLogRegularPart,
    greenRegularizedPositiveField_eq_old_remainder hc hc1 p.2
      ((q.1 : ℝ), (cylinderPoleCoordinates p.1 q).2) (Set.mem_Ici.mp q.1.2)]
  unfold interiorCylinderPoleRegularPart cylinderPoleCoordinates
  rw [robinGreenCoefficient_zero]
  ring

/-- The ACTUAL native-cylinder regular value is the source R1, not merely
the value of a separately chosen Fourier model. -/
theorem interiorCylinderPoleRegularPart_at_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) :
    interiorCylinderPoleRegularPart c p p.1 = selfForceR1 c p.1.1 := by
  rw [interiorCylinderPoleRegularPart_eq_fourier hc hc1, cylinderPoleCoordinates_self]
  exact greenFourierPoleRegularPart_at_pole hc hc1 p.2


/-- Literal flat-coordinate lift of the PREEXISTING native regular part.
This retains its old full remainder and reflected logarithm formula. -/
def interiorPoleRegularPartLift (c s : ℝ) (x : ℝ × ℝ) : ℝ :=
  (robinGreenCoefficient c 0 x.1 s - radialW s * upsilon c x.1 / criticality c) +
    dampedLogKernel (x.1 + s - 2 * Real.artanh c) x.2 +
    2 * greenPositiveRemainderSum c x.1 s x.2 + logarithmicPoleCorrection (x.1 - s, x.2)

/-- Exact pullback formula for the actual native-cylinder regular part. -/
theorem interiorCylinderPoleRegularPart_eq_lift (c : ℝ) (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) :
    interiorCylinderPoleRegularPart c p q =
      interiorPoleRegularPartLift c p.1.1 ((q.1 : ℝ), (cylinderPoleCoordinates p.1 q).2) := by
  rfl

/-- The old coordinate lift equals the differentiated expression throughout
the physical half-plane, including its boundary and pole radial line. -/
theorem interiorPoleRegularPartLift_eq_fourier {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) (x : ℝ × ℝ) (ht : Real.artanh c ≤ x.1) :
    interiorPoleRegularPartLift c s x = greenFourierPoleRegularPart c s x := by
  unfold interiorPoleRegularPartLift greenFourierPoleRegularPart greenZeroLogRegularPart
  rw [greenRegularizedPositiveField_eq_old_remainder hc hc1 hs x ht, robinGreenCoefficient_zero]
  ring

/-- ACTUAL two-variable derivative of the PREEXISTING native regular-part
formula in its flat-coordinate lift. Local equality, not substitution of a
model, transfers the proved infinite Fourier derivative. -/
theorem interiorPoleRegularPartLift_hasFDerivAt_pole {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    {s : ℝ} (hs : Real.artanh c < s) :
    HasFDerivAt (interiorPoleRegularPartLift c s)
      (((1 + deriv (selfForceR1 c) s) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
  apply (greenFourierPoleRegularPart_hasFDerivAt_pole hc hc1 hd hs).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (s, (0 : ℝ))) (Ioi_mem_nhds hs)] with x hx
  exact interiorPoleRegularPartLift_eq_fourier hc hc1 hs x hx.le

end SteklovLean.Realization.Finite


