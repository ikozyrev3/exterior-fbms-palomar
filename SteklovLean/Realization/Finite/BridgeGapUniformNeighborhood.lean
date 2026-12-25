module

public import SteklovLean.Realization.Finite.BridgeForceBallSeparation
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFamilyC1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Chord distances between two lifted angles are symmetric. -/
theorem angleChord_lift_sub_symmetric (x y : ℝ) :
    angleChord (((x-y : ℝ) : Real.Angle)) = angleChord (((y-x : ℝ) : Real.Angle)) := by
  have he (u v : ℝ) : angleChord (((u-v : ℝ) : Real.Angle)) =
      ‖Complex.exp ((u : ℂ)*Complex.I)-Complex.exp ((v : ℂ)*Complex.I)‖ := by
    have hfactor : Complex.exp ((u : ℂ)*Complex.I)-Complex.exp ((v : ℂ)*Complex.I) =
        Complex.exp ((v : ℂ)*Complex.I) *
          (Complex.exp (((u-v : ℝ) : ℂ)*Complex.I)-1) := by
      calc
        _ = Complex.exp ((v : ℂ)*Complex.I) * Complex.exp (((u-v : ℝ) : ℂ)*Complex.I)-Complex.exp ((v : ℂ)*Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        _ = _ := by ring
    rw [angleChord_coe,hfactor,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_sub_rev]
  rw [he,he,norm_sub_rev]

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


/-- An angular chord gap persists under a small target-angle displacement,
independently of the target and source heights. -/
theorem native_chord_gap_near_selected {κ θ α β T S : ℝ}
    (hgap : κ ≤ angleChord (((β-α : ℝ) : Real.Angle))) (hθ : |θ| ≤ κ/2) :
    κ/2 ≤ articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates T S (α+θ) ((β : ℝ) : AddCircle (2*Real.pi))) := by
  have hlower := angleChord_lift_change_lower (α+θ) β α β
  have hsmall : |(α+θ)-α| + |β-β| = |θ| := by
    rw [show (α+θ)-α = θ by ring,sub_self,abs_zero,add_zero]
  rw [hsmall] at hlower
  have heq : angleChord ((((α+θ)-Real.Angle.toReal (((β : ℝ) : AddCircle (2*Real.pi)) : Real.Angle) : ℝ) : Real.Angle)) =
      angleChord ((((α+θ)-β : ℝ) : Real.Angle)) := by
    apply congrArg angleChord
    simp only [Real.Angle.coe_sub]
    rw [Real.Angle.coe_toReal]
    rfl
  change κ/2 ≤ |T-S| + angleChord ((((α+θ)-Real.Angle.toReal (((β : ℝ) : AddCircle (2*Real.pi)) : Real.Angle) : ℝ) : Real.Angle))
  rw [heq]
  rw [angleChord_lift_sub_symmetric α β] at hlower
  linarith [abs_nonneg (T-S)]

open ForceBallField

/-- On one exact balanced branch, every selected full pole has a common
positive native gap from all other full poles throughout a fixed angular
neighborhood, uniformly over the entire prescribed force ball. -/
theorem forceBall_exists_uniform_other_pole_neighborhood (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r L ε : ℝ, 0 < r ∧ r = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < ε ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ T : ℝ, |θ| ≤ ε/2 →
            ε/2 ≤ articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates T ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
  obtain ⟨r,L,ε,hr,hchosen,hL,hε,hbranch⟩ := forceBall_exists_uniform_separation γ b
  refine ⟨r,L,ε,hr,hchosen,hL,hε,?_⟩
  filter_upwards [hbranch] with d hd F hF
  obtain ⟨z,hz,hres,hscale,hw,hgap,hpos,hbg,hbd,hfull⟩ := hd F hF
  refine ⟨z,hz,hres,hscale,hw,?_,hpos,hbg,hbd,hfull⟩
  intro i j hij θ T hθ
  have hh := native_chord_gap_near_selected (κ := ε) (θ := θ)
    (α := doublingAngle z.1 i) (β := doublingAngle z.1 j) (T := T)
    (S := (((criticalFiniteDoublingData d z.1 z.2.2.2).fullPole j).1.1 : ℝ)) (hgap i j hij) hθ
  simpa only [criticalFiniteDoublingData] using hh

end SteklovLean.Realization.Finite.BridgeScale


