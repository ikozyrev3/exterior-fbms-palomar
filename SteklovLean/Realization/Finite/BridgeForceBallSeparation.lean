module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Finite.CylinderPoleChordGeometry
public import SteklovLean.Realization.Finite.ForceBallBranch

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

private theorem angleChord_eq_phase_exp_difference (x y : ℝ) :
    angleChord ((x-y : ℝ) : Real.Angle) =
      ‖Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I)‖ := by
  have hfactor : Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I) =
      Complex.exp ((y : ℂ)*Complex.I) *
        (Complex.exp (((x-y : ℝ) : ℂ)*Complex.I)-1) := by
    calc
      _ = Complex.exp ((y : ℂ)*Complex.I) *
          Complex.exp (((x-y : ℝ) : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = _ := by ring
  rw [angleChord_coe, hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_sub_rev]

/-- A small change of two real angular lifts changes their unit-circle chord
by at most the sum of the two lift errors. -/
private theorem angleChord_lift_change_lower (x y x₀ y₀ : ℝ) :
    angleChord ((x-y : ℝ) : Real.Angle) ≥
      angleChord ((x₀-y₀ : ℝ) : Real.Angle)-(|x-x₀|+|y-y₀|) := by
  let u := Complex.exp ((x : ℂ)*Complex.I)
  let v := Complex.exp ((y : ℂ)*Complex.I)
  let u₀ := Complex.exp ((x₀ : ℂ)*Complex.I)
  let v₀ := Complex.exp ((y₀ : ℂ)*Complex.I)
  have hdiff : ‖(u-v)-(u₀-v₀)‖ ≤ |x-x₀|+|y-y₀| := by
    have heq : (u-v)-(u₀-v₀) = (u-u₀)-(v-v₀) := by
      simp only [u,v,u₀,v₀]
      ring
    calc
      _ = ‖(u-u₀)-(v-v₀)‖ := congrArg norm heq
      _ ≤ ‖u-u₀‖+‖v-v₀‖ := norm_sub_le _ _
      _ = angleChord ((x-x₀ : ℝ) : Real.Angle)+
          angleChord ((y-y₀ : ℝ) : Real.Angle) := by
        rw [angleChord_eq_phase_exp_difference,angleChord_eq_phase_exp_difference]
      _ ≤ |x-x₀|+|y-y₀| := add_le_add (angleChord_coe_le_abs _) (angleChord_coe_le_abs _)
  have hnorm := norm_sub_norm_le (u₀-v₀) (u-v)
  rw [← angleChord_eq_phase_exp_difference, ← angleChord_eq_phase_exp_difference] at hnorm
  rw [norm_sub_rev] at hnorm
  linarith

/-- Distinct original cyclic indices have a strictly positive source chord. -/
theorem regularPolygonPairChord_pos (gamma : ℕ) [NeZero gamma]
    (i j : ZMod gamma) (hij : i ≠ j) :
    0 < angleChord (((regularPolygonPhase gamma j-regularPolygonPhase gamma i : ℝ) :
      Real.Angle)) := by
  have hchordne : angleChord (((regularPolygonPhase gamma j-
      regularPolygonPhase gamma i : ℝ) : Real.Angle)) ≠ 0 := by
    intro hz
    have hexp : Complex.exp (((regularPolygonPhase gamma j-
        regularPolygonPhase gamma i : ℝ) : ℂ)*Complex.I) = 1 := by
      rw [angleChord_coe] at hz
      exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
    have heq : Complex.exp ((regularPolygonPhase gamma j : ℂ)*Complex.I) =
        Complex.exp ((regularPolygonPhase gamma i : ℂ)*Complex.I) := by
      have he : ((regularPolygonPhase gamma j : ℂ)*Complex.I) =
          ((regularPolygonPhase gamma i : ℂ)*Complex.I)+
            ((regularPolygonPhase gamma j-regularPolygonPhase gamma i : ℝ) : ℂ)*Complex.I := by
        push_cast
        ring
      rw [he,Complex.exp_add,hexp,mul_one]
    exact hij ((regularPolygonComplex_injective gamma) heq).symm
  have hnonneg : 0 ≤ angleChord (((regularPolygonPhase gamma j-
      regularPolygonPhase gamma i : ℝ) : Real.Angle)) := by
    unfold angleChord
    positivity
  exact lt_of_le_of_ne hnonneg (Ne.symm hchordne)


/-- A regular polygon has one positive chord lower bound for all distinct
full-pole index pairs, including the singleton case. -/
theorem regularPolygon_uniform_chord_gap (γ : ℕ) [NeZero γ] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ZMod γ, i ≠ j →
      4*ε ≤ angleChord (((regularPolygonPhase γ j-regularPolygonPhase γ i : ℝ) : Real.Angle)) := by
  let pairs : Finset (ZMod γ × ZMod γ) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  by_cases hpairs : pairs.Nonempty
  · let gaps : Finset ℝ := pairs.image fun p =>
      angleChord (((regularPolygonPhase γ p.2-regularPolygonPhase γ p.1 : ℝ) : Real.Angle))
    have hgaps : gaps.Nonempty := by
      obtain ⟨p,hp⟩ := hpairs
      exact ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
    have hminpos : 0 < gaps.min' hgaps := by
      have hv := Finset.min'_mem gaps hgaps
      rcases Finset.mem_image.mp hv with ⟨p,hp,hv⟩
      rw [← hv]
      exact regularPolygonPairChord_pos γ p.1 p.2 (Finset.mem_filter.mp hp).2
    refine ⟨gaps.min' hgaps/4,by positivity,?_⟩
    intro i j hij
    have h := Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨(i,j),by simp [pairs,hij],rfl⟩)
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro i j hij
    exact (hpairs ⟨(i,j),by simp [pairs,hij]⟩).elim

/-- The original exact force-ball roots may be chosen with uniformly
separated full-pole angles and a uniform positive lower bound on every
full weight. No separation is assumed of the perturbed data. -/
theorem forceBall_exists_uniform_separation (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r L ε : ℝ, 0 < r ∧ r = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < ε ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i j : ZMod γ, i ≠ j → ε ≤ angleChord
            (((doublingAngle z.1 j-doublingAngle z.1 i : ℝ) : Real.Angle))) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
  let r := ForceBallField.branchRadius γ b
  have hchosen : r = ForceBallField.branchRadius γ b := rfl
  obtain ⟨L,hr,hL,e,he,hdata⟩ := Classical.choose_spec (ForceBallField.estimates γ b)
  generalize hx : Classical.choose (ForceBallField.estimates γ b) = x at hdata hr
  have hxr : x = r := hx.symm
  rw [hxr] at hdata hr
  obtain ⟨ε,hε,hpolygon⟩ := regularPolygon_uniform_chord_gap γ
  refine ⟨r,L,ε,hr,hchosen,hL,hε,?_⟩
  have hΓ : 0 < doublingSourceGamma γ b := doublingSourceGamma_pos γ b
  filter_upwards [hdata,he.eventually_lt_const (show 0 < min ε (1/2) by positivity),
    he.eventually_lt_const (half_pos hΓ)] with d hd heps herr F hF
  obtain ⟨hscale,hclose,z,hz,hres,hpos,hbg,hbd,hfull⟩ := hd F hF
  have hscalelower : doublingSourceGamma γ b / 2 ≤ d * scale γ b r d F := by
    have hh := abs_le.mp hscale
    linarith
  have hclose' : ‖z.1-regularPolygonDoublingCoordinates γ b‖ < min ε (1/2) := by rw [hz]; exact hclose.trans_lt heps
  have hangle (i : ZMod γ) : |doublingAngle z.1 i-regularPolygonPhase γ i| ≤ ε := by
    have hh := (doublingCoordinateDifference_abs_le z.1 (regularPolygonDoublingCoordinates γ b)).2.2.2.2.2.1 i
    have hh' : |doublingAngle z.1 i-regularPolygonPhase γ i| ≤ ‖z.1-regularPolygonDoublingCoordinates γ b‖ := by simpa [regularPolygonDoublingCoordinates,doublingAngle] using hh
    exact hh'.trans (hclose'.le.trans (min_le_left _ _))
  refine ⟨z,hz,hres,hscalelower,?_,?_,hpos,hbg,hbd,hfull⟩
  · intro i
    have hh := (doublingCoordinateDifference_abs_le z.1 (regularPolygonDoublingCoordinates γ b)).2.2.1 i
    have hh' : |doublingFullWeight z.1 i-1| ≤ ‖z.1-regularPolygonDoublingCoordinates γ b‖ := by simpa [regularPolygonDoublingCoordinates,doublingFullWeight] using hh
    change 1/2 ≤ doublingFullWeight z.1 i
    have := abs_le.mp (hh'.trans (hclose'.le.trans (min_le_right _ _)))
    linarith
  · intro i j hij
    have hh := angleChord_lift_change_lower (doublingAngle z.1 j) (doublingAngle z.1 i)
      (regularPolygonPhase γ j) (regularPolygonPhase γ i)
    linarith [hpolygon i j hij,hangle i,hangle j]

end SteklovLean.Realization.Finite.BridgeScale


