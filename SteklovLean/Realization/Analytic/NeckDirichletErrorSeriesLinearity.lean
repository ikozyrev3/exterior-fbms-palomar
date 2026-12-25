module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleLinearity
public import SteklovLean.Realization.Analytic.NeckBoundaryErrorLinearity
public import SteklovLean.Realization.Analytic.NeckDirichletErrorJetMap

@[expose] public section

/-! # Linearity of the actual convergent higher boundary error series -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem higherDirichletErrorC1Term_add {S : ℝ} (hS : 0 < S)
    (f g f' g' : C(AddCircle (2 * Real.pi), ℝ)) (sine right : Bool)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (k : ℕ) :
    higherDirichletErrorC1Term S (f + f') (g + g') sine right α hα k =
      higherDirichletErrorC1Term S f g sine right α hα k +
        higherDirichletErrorC1Term S f' g' sine right α hα k := by
  have hc (j : ℕ) (a b c d : ℝ) : modeDirichletErrorCoefficient right (j + 2) S (a + c) (b + d) =
      modeDirichletErrorCoefficient right (j + 2) S a b + modeDirichletErrorCoefficient right (j + 2) S c d :=
    modeDirichletErrorCoefficient_add hS (by omega) right a b c d
  unfold higherDirichletErrorC1Term finiteDirichletErrorC1Jet
  dsimp only
  rw [← finiteAngularC1Jet_add]
  congr 1
  funext j
  calc
    _ = modeDirichletErrorCoefficient right (j + 2) S
        (2 * (angularMoment (2 * Real.pi) f sine ((j + 2 : ℕ) : ℤ) + angularMoment (2 * Real.pi) f' sine ((j + 2 : ℕ) : ℤ)))
        (2 * (angularMoment (2 * Real.pi) g sine ((j + 2 : ℕ) : ℤ) + angularMoment (2 * Real.pi) g' sine ((j + 2 : ℕ) : ℤ))) :=
      congrArg₂ (modeDirichletErrorCoefficient right (j + 2) S)
        (congrArg (fun x : ℝ => 2 * x) (angularMoment_continuous_add f f' sine _))
        (congrArg (fun x : ℝ => 2 * x) (angularMoment_continuous_add g g' sine _))
    _ = _ := by rw [mul_add, mul_add, hc]

theorem higherDirichletErrorC1Term_smul {S : ℝ} (hS : 0 < S)
    (f g : C(AddCircle (2 * Real.pi), ℝ)) (c : ℝ) (sine right : Bool)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (k : ℕ) :
    higherDirichletErrorC1Term S (c • f) (c • g) sine right α hα k =
      c • higherDirichletErrorC1Term S f g sine right α hα k := by
  have he (x : ℝ) : 2 * (c * x) = c * (2 * x) := by ring
  have hc (j : ℕ) (a b : ℝ) : modeDirichletErrorCoefficient right (j + 2) S (c * a) (c * b) =
      c * modeDirichletErrorCoefficient right (j + 2) S a b :=
    modeDirichletErrorCoefficient_smul hS (by omega) right c a b
  unfold higherDirichletErrorC1Term finiteDirichletErrorC1Jet
  dsimp only
  rw [← finiteAngularC1Jet_smul]
  congr 1
  funext j
  calc
    _ = modeDirichletErrorCoefficient right (j + 2) S
        (2 * (c * angularMoment (2 * Real.pi) f sine ((j + 2 : ℕ) : ℤ)))
        (2 * (c * angularMoment (2 * Real.pi) g sine ((j + 2 : ℕ) : ℤ))) :=
      congrArg₂ (modeDirichletErrorCoefficient right (j + 2) S)
        (congrArg (fun x : ℝ => 2 * x) (angularMoment_continuous_smul f c sine _))
        (congrArg (fun x : ℝ => 2 * x) (angularMoment_continuous_smul g c sine _))
    _ = _ := by rw [he, he, hc]

theorem summable_higherDirichletErrorC1Term_jets {S : ℝ} (hS : 1 ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (sine right : Bool) :
    Summable (higherDirichletErrorC1Term S f.val.1 g.val.1 sine right α hα) :=
  Summable.of_norm (summable_norm_higherDirichletErrorC1Term_endpoint hS hα
    f.val.1 f.val.2.1 g.val.1 g.val.2.1 f.val.2.2 g.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f)
    (circleC2Jet_first_hasDerivAt g) (circleC2Jet_second_hasDerivAt g) sine right)

theorem higherDirichletErrorC1Sum_add_jets {S : ℝ} (hS : 1 ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (f g f' g' : CircleC2Jet α) (sine right : Bool) :
    higherDirichletErrorC1Sum S (f.val.1 + f'.val.1) (g.val.1 + g'.val.1) sine right α hα =
      higherDirichletErrorC1Sum S f.val.1 g.val.1 sine right α hα +
        higherDirichletErrorC1Sum S f'.val.1 g'.val.1 sine right α hα := by
  unfold higherDirichletErrorC1Sum
  simp_rw [higherDirichletErrorC1Term_add (show 0 < S by linarith)]
  exact (summable_higherDirichletErrorC1Term_jets hS α hα f g sine right).tsum_add
    (summable_higherDirichletErrorC1Term_jets hS α hα f' g' sine right)

theorem higherDirichletErrorC1Sum_smul_jets {S : ℝ} (hS : 1 ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (c : ℝ) (sine right : Bool) :
    higherDirichletErrorC1Sum S (c • f.val.1) (c • g.val.1) sine right α hα =
      c • higherDirichletErrorC1Sum S f.val.1 g.val.1 sine right α hα := by
  unfold higherDirichletErrorC1Sum
  simp_rw [higherDirichletErrorC1Term_smul (show 0 < S by linarith)]
  exact ((summable_higherDirichletErrorC1Term_jets hS α hα f g sine right).hasSum.const_smul c).tsum_eq

theorem higherDirichletErrorJetMap_add {S : ℝ} (hS : 1 ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (f g f' g' : CircleC2Jet α) (right : Bool) :
    higherDirichletErrorJetMap hS α hα right (f + f') (g + g') =
      higherDirichletErrorJetMap hS α hα right f g + higherDirichletErrorJetMap hS α hα right f' g' := by
  apply Subtype.ext
  change higherDirichletErrorC1All S (f.val.1 + f'.val.1) (g.val.1 + g'.val.1) right α hα = _
  unfold higherDirichletErrorC1All
  rw [higherDirichletErrorC1Sum_add_jets hS, higherDirichletErrorC1Sum_add_jets hS]
  change (_ + _) + (_ + _) = (_ + _) + (_ + _)
  abel

theorem higherDirichletErrorJetMap_smul {S : ℝ} (hS : 1 ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (f g : CircleC2Jet α) (c : ℝ) (right : Bool) :
    higherDirichletErrorJetMap hS α hα right (c • f) (c • g) =
      c • higherDirichletErrorJetMap hS α hα right f g := by
  apply Subtype.ext
  change higherDirichletErrorC1All S (c • f.val.1) (c • g.val.1) right α hα = _
  unfold higherDirichletErrorC1All
  rw [higherDirichletErrorC1Sum_smul_jets hS, higherDirichletErrorC1Sum_smul_jets hS]
  exact (smul_add c _ _).symm

end Steklov.Realization.Analytic.Neck
