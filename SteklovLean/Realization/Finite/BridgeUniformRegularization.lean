module

public import SteklovLean.Realization.Finite.BridgeGapIdentity
public import SteklovLean.Realization.Finite.BridgeRadiusUniformLog
public import SteklovLean.Realization.Finite.DoublingResidualNormalization

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- The exact Green self-pole regularization holds on one common cylinder
coordinate neighborhood for every admissible parameter and interior pole. -/
theorem interiorPole_uniform_native_regularization :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ (c : ℝ), 0 < c → c < 1 →
      ∀ (p : InteriorCylinderPole c) (q : HalfCylinder (Real.artanh c)),
        cylinderPoleCoordinates p.1 q = h → ∀ hne : q ≠ p.1,
        interiorCylinderPoleField c p ⟨q,hne⟩-Real.log (cylinderFlatPoleRadius p.1 q) =
          interiorCylinderPoleRegularPart c p q := by
  filter_upwards [dampedLogKernel_local_regular_part] with h hlocal c hc hc1 p q he hne
  have hloc := hlocal (by rw [← he]; exact cylinderPoleCoordinates_ne_zero p.1 q hne)
  have hθ : ((cylinderPoleCoordinates p.1 q).2 : Real.Angle) =
      (q.2 : Real.Angle)-(p.1.2 : Real.Angle) := Real.Angle.coe_toReal _
  have hreg : (q.1 : ℝ) ≠ p.1.1 ∨ ((cylinderPoleCoordinates p.1 q).2 : Real.Angle) ≠ 0 := by
    rw [hθ]
    exact halfCylinder_ne_pole_separation p.1 q hne
  have hsum := greenAngleNonzeroSum_coe_log_decomposition hc hc1 q.1.2 p.1.1.2 hreg
  change (robinGreenCoefficient c 0 q.1 p.1.1 - radialW p.1.1 * upsilon c q.1 / criticality c +
    greenAngleNonzeroSum c q.1 p.1.1 ((q.2 : Real.Angle)-(p.1.2 : Real.Angle)))-
      Real.log (cylinderFlatPoleRadius p.1 q) = _
  rw [← hθ,hsum]
  rw [← he] at hloc
  dsimp only [interiorCylinderPoleRegularPart,cylinderFlatPoleRadius,cylinderPoleCoordinates,
    greenPositiveRemainderSum] at hloc ⊢
  linear_combination hloc

/-- The original finite doubling field has the same exact logarithmic
regularization on the common neighborhood, with the original pole weight. -/
theorem finiteDoublingField_uniform_native_regularization :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ {I J : Type} [Fintype I] [Fintype J]
      (c : ℝ), 0 < c → c < 1 → ∀ (τ d : ℝ) (A : FiniteDoublingData c I J) (i : I)
      (q : HalfCylinder (Real.artanh c)), cylinderPoleCoordinates (A.fullPole i).1 q = h →
      q ≠ (A.fullPole i).1 →
      finiteDoublingField τ d A q-(τ*A.fullWeight i)*Real.log (cylinderFlatPoleRadius (A.fullPole i).1 q) =
        τ*finiteDoublingFullRegularPart d A i q := by
  classical
  filter_upwards [interiorPole_uniform_native_regularization] with h hh I J hI hJ c hc hc1 τ d A i q hq hne
  have he := hh c hc hc1 (A.fullPole i) q hq hne
  unfold finiteDoublingField finiteDoublingFullRegularPart
  rw [interiorCylinderPoleFieldExtension,dite_eq_right hne]
  linear_combination τ*A.fullWeight i*he

/-- On a common coordinate neighborhood, the actual gap field equals the
regular field increment minus the actual physical logarithmic correction. -/
theorem finiteDoublingField_uniform_gap_regularization :
    ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ {I J : Type} [Fintype I] [Fintype J]
      (c : ℝ), 0 < c → c < 1 → ∀ (τ d : ℝ), 0 < τ → d ≠ 0 →
      ∀ (A : FiniteDoublingData c I J) (i : I), 0 < A.fullWeight i →
      finiteDoublingFullHeightResidual (d*Real.log τ) d A i = 0 →
      ∀ (q : HalfCylinder (Real.artanh c)), cylinderPoleCoordinates (A.fullPole i).1 q = h →
      q ≠ (A.fullPole i).1 →
      let p := (A.fullPole i).1
      let a := τ*A.fullWeight i
      finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q) =
        τ*(finiteDoublingFullRegularPart d A i q-finiteDoublingFullRegularPart d A i p)-
          a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2) := by
  obtain ⟨_,_,hgeo⟩ := annulusPhysicalPoleRadius_uniform_log_expansion
  filter_upwards [finiteDoublingField_uniform_native_regularization,hgeo]
    with h hreg hgeo' I J hI hJ c hc hc1 τ d hτ hd A i hw hheight q hq hne p a
  have hv := (finiteDoublingFullHeightResidual_eq_zero_iff hc hc1 hτ hd A i hw).mp hheight
  have hcoords : h ≠ (0,0) := by rw [← hq]; exact cylinderPoleCoordinates_ne_zero p q hne
  have hpos := (hgeo' c p.1 (Real.Angle.toReal p.2) hc hc1 hcoords).1
  have hh : 0 < projectedRadius p q := by
    change 0 < annulusPhysicalPoleRadius c p.1 (Real.Angle.toReal p.2) (cylinderPoleCoordinates p q)
    rw [hq]
    exact hpos
  have he := gap_remainder_identity hc hc1 (mul_pos hτ hw) p q hne hh (finiteDoublingField τ d A q)
  have hn := hreg c hc hc1 τ d A i q hq hne
  rw [hn,← hv,hq] at he
  linarith

end SteklovLean.Realization.Finite.BridgeScale


