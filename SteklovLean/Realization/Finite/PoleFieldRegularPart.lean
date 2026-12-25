module

public import SteklovLean.Realization.Finite.CylinderGreenField
public import SteklovLean.Realization.Finite.LogarithmicPoleRegularPart

@[expose] public section

/-! Continuous complete Green remainder and actual local coordinate tools
for the full pole-field regular part. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

def greenPositiveRemainderSum (c t s φ : ℝ) : ℝ :=
  ∑' k : ℕ, greenFourierRemainder c (k + 1) t s * Real.cos (((k + 1 : ℕ) : ℝ) * φ)

theorem greenPositiveRemainderSum_split {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t s : ℝ} (ht : Real.artanh c ≤ t) (hs : Real.artanh c ≤ s) (φ : ℝ) :
    greenPositiveRemainderSum c t s φ = greenFourierRemainder c 1 t s * Real.cos φ +
      ∑' k : ℕ, greenFourierRemainder c (k + 2) t s * Real.cos (((k + 2 : ℕ) : ℝ) * φ) := by
  have ha : Summable (fun k : ℕ => |greenFourierRemainder c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ)|) :=
    (greenFourierRemainder_modes_absolutely_summable hc hc1 ht hs φ).comp_injective Nat.succ_injective
  have hsum : Summable (fun k : ℕ => greenFourierRemainder c (k + 1) t s *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ)) := Summable.of_norm (by simpa only [Real.norm_eq_abs] using ha)
  simpa only [greenPositiveRemainderSum, Nat.zero_add, Nat.cast_one, one_mul,
    Nat.add_assoc, Nat.reduceAdd] using hsum.tsum_eq_zero_add

/-- The COMPLETE positive-mode remainder, including exceptional n=1,
is continuous on the whole closed physical half-plane. -/
theorem greenPositiveRemainderSum_continuousOn {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c ≤ s) :
    ContinuousOn (fun x : ℝ × ℝ => greenPositiveRemainderSum c x.1 s x.2)
      {x : ℝ × ℝ | Real.artanh c ≤ x.1} := by
  have hfirst : Continuous (fun x : ℝ × ℝ => greenFourierRemainder c 1 x.1 s * Real.cos x.2) :=
    ((greenFourierRemainder_continuous c 1 s).comp continuous_fst).mul
      (Real.continuous_cos.comp continuous_snd)
  apply (hfirst.continuousOn.add (greenFourierRemainder_tail_continuousOn hc hc1 hs)).congr
  intro x hx
  exact greenPositiveRemainderSum_split hc hc1 hx hs x.2


/-- Native angle toReal is the local real angular coordinate near zero.
This proof uses the actual quotient interval section, not a new chart axiom. -/
theorem angle_toReal_continuousAt_of_ne_cut {θ : Real.Angle}
    (hne : θ ≠ ((-Real.pi : ℝ) : Real.Angle)) : ContinuousAt Real.Angle.toReal θ := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hc := AddCircle.continuousAt_equivIoc (p := 2 * Real.pi) (a := -Real.pi) hne
  have he : (fun θ : Real.Angle => ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ :
      Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) : ℝ)) = Real.Angle.toReal := by
    funext θ
    let r := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ
    have hr : ((r : ℝ) : Real.Angle) = θ := AddCircle.coe_equivIoc
    have hbounds : -Real.pi < (r : ℝ) ∧ (r : ℝ) ≤ Real.pi := by
      constructor
      · exact r.2.1
      · linarith [r.2.2]
    have hval := Real.Angle.toReal_coe_eq_self_iff.mpr hbounds
    rw [hr] at hval
    exact hval.symm
  have hsection : ContinuousAt (fun θ : Real.Angle =>
      ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) : ℝ)) θ :=
    continuous_subtype_val.continuousAt.comp hc
  rwa [he] at hsection


theorem angle_toReal_continuousAt_zero : ContinuousAt Real.Angle.toReal 0 := by
  apply angle_toReal_continuousAt_of_ne_cut
  rw [Real.Angle.coe_neg]
  exact (neg_ne_zero.mpr Real.Angle.pi_ne_zero).symm

/-- Actual local flat coordinate difference on the EXISTING circle
cylinder; the angular section is continuous near the pole. -/
def cylinderPoleCoordinates {T : ℝ} (p q : HalfCylinder T) : ℝ × ℝ :=
  ((q.1 : ℝ) - p.1, Real.Angle.toReal ((q.2 : Real.Angle) - (p.2 : Real.Angle)))

theorem cylinderPoleCoordinates_self {T : ℝ} (p : HalfCylinder T) :
    cylinderPoleCoordinates p p = (0, 0) := by
  simp [cylinderPoleCoordinates, Real.Angle.toReal_zero]


theorem cylinderPoleCoordinates_ne_zero {T : ℝ} (p q : HalfCylinder T) (hne : q ≠ p) :
    cylinderPoleCoordinates p q ≠ (0, 0) := by
  intro he
  have hr := congrArg Prod.fst he
  have ha := congrArg Prod.snd he
  change (q.1 : ℝ) - p.1 = 0 at hr
  change Real.Angle.toReal ((q.2 : Real.Angle) - (p.2 : Real.Angle)) = 0 at ha
  apply hne
  apply Prod.ext
  · exact Subtype.ext (sub_eq_zero.mp hr)
  · exact sub_eq_zero.mp (Real.Angle.toReal_eq_zero_iff.mp ha)

/-- The actual flat Euclidean radius in local cylinder coordinates,
with the angular difference chosen in (-π,π]. -/
def cylinderFlatPoleRadius {T : ℝ} (p q : HalfCylinder T) : ℝ :=
  Real.sqrt ((cylinderPoleCoordinates p q).1 ^ 2 + (cylinderPoleCoordinates p q).2 ^ 2)

/-- The regular part is explicitly assembled from actual mode zero,
reflected logarithm, complete positive remainder and the proved leading
logarithm correction. Its continuity is a theorem below, not a field. -/
def interiorCylinderPoleRegularPart (c : ℝ) (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  (robinGreenCoefficient c 0 q.1 p.1.1 - radialW p.1.1 * upsilon c q.1 / criticality c) +
    dampedLogKernel ((q.1 : ℝ) + p.1.1 - 2 * Real.artanh c) (cylinderPoleCoordinates p.1 q).2 +
    2 * greenPositiveRemainderSum c q.1 p.1.1 (cylinderPoleCoordinates p.1 q).2 +
    logarithmicPoleCorrection (cylinderPoleCoordinates p.1 q)


theorem cylinderPoleCoordinates_continuousAt_of_ne_cut {T : ℝ} (p q : HalfCylinder T)
    (hcut : (q.2 : Real.Angle) - (p.2 : Real.Angle) ≠ ((-Real.pi : ℝ) : Real.Angle)) :
    ContinuousAt (cylinderPoleCoordinates p) q := by
  have hr : Continuous (fun q : HalfCylinder T => (q.1 : ℝ) - p.1) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hd : Continuous (fun q : HalfCylinder T => (q.2 : Real.Angle) - (p.2 : Real.Angle)) :=
    continuous_snd.sub continuous_const
  exact hr.continuousAt.prodMk ((angle_toReal_continuousAt_of_ne_cut hcut).comp
    (f := fun q : HalfCylinder T => (q.2 : Real.Angle) - (p.2 : Real.Angle)) hd.continuousAt)


end SteklovLean.Realization.Finite


