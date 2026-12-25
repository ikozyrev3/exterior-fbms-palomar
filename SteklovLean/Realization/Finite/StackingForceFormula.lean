module

public import SteklovLean.Realization.Finite.StackingContinuity
public import SteklovLean.Realization.Finite.StackingInterfaceForce

@[expose] public section

noncomputable section
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact source force formula for the actual odd regular trace. Own even
cusp contributes zero; all other terms have genuine native derivatives. -/
theorem stackingForce_eq_kernel (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell)
    (hself : ∀ k, k ≠ j → angle i j ≠ angle i k)
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, angle i j ≠ angle (i-1) k)
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, angle i j ≠ angle (i+1) k) :
    stackingForce ell n angle waist alpha i j =
      ((∑ k ∈ Finset.univ.erase j, waist i k * deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle i k))) -
      ((if 0 < i-1 ∧ i-1 < ell then ∑ k : Fin (n (i-1)), waist (i-1) k *
        deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle (i-1) k)) else 0) +
       (if 0 < i+1 ∧ i+1 < ell then ∑ k : Fin (n (i+1)), waist (i+1) k *
        deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle (i+1) k)) else 0))/2) / waist i j := by
  classical
  let B : ℝ → ℝ := fun phi => ∑ k ∈ Finset.univ.erase j, waist i k *
    boundaryCylinderPoleFieldExtension (4/5) (angle i k)
      (boundaryCylinderPoint (4/5) (angle i j+(phi : Real.Angle)))
  have hB := HasDerivAt.fun_sum (u := Finset.univ.erase j) (fun k hk =>
    (stackingOtherPole_hasDerivAt (angle i k) (angle i j)
      (hself k (Finset.mem_erase.mp hk).1)).const_mul (waist i k))
  have hp := stackingInterfaceField_trace_hasDerivAt ell n angle waist (i-1) (angle i j) hprev
  have hn := stackingInterfaceField_trace_hasDerivAt ell n angle waist (i+1) (angle i j) hnext
  have hs := (boundaryCylinderPoleRegularPart_odd_hasDerivAt (c := (4/5:ℝ)) (angle i j)).const_mul (waist i j)
  have hb := poleOddPart_hasDerivAt hB
  have hp' := poleOddPart_hasDerivAt hp
  have hn' := poleOddPart_hasDerivAt hn
  have hd := (hb.add hs).sub ((hp'.add hn').div_const 2)
  have he : poleOddPart (fun phi : ℝ => stackingHalfGapRegularPart ell n angle waist alpha i j
      (boundaryCylinderPoint (4/5) (angle i j+(phi : Real.Angle)))) =
      fun phi => poleOddPart B phi + waist i j * poleOddPart (fun x : ℝ =>
        boundaryCylinderPoleRegularPart (4/5) (angle i j)
          (boundaryCylinderPoint (4/5) (angle i j+(x : Real.Angle)))) phi -
        (poleOddPart (fun x : ℝ => stackingInterfaceField ell n angle waist (i-1)
          (boundaryCylinderPoint (4/5) (angle i j+(x : Real.Angle)))) phi +
         poleOddPart (fun x : ℝ => stackingInterfaceField ell n angle waist (i+1)
          (boundaryCylinderPoint (4/5) (angle i j+(x : Real.Angle)))) phi)/2 := by
    funext phi
    unfold poleOddPart B
    dsimp only
    rw [stackingHalfGapRegularPart_expansion ell n angle waist alpha i j hi,
      stackingHalfGapRegularPart_expansion ell n angle waist alpha i j hi]
    simp only [boundaryCylinderPoint]
    ring
  unfold stackingForce
  rw [he]
  have hd' := hd.deriv
  simp only [mul_zero,add_zero] at hd'
  exact congrArg (fun x : ℝ => x / waist i j) hd'

end SteklovLean.Realization.Finite

