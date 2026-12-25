module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.GenusZeroForces

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Literal source regular polygon on the Fin interface labels used by the
native recursive construction, transported by the actual cyclic equivalence. -/
def stackingFirstPolygon (n : ℕ) [NeZero n] (j : Fin n) : Real.Angle :=
  (regularPolygonPhase n (ZMod.finEquiv n j) : Real.Angle)

theorem stackingFirstPolygon_injective (n : ℕ) [NeZero n] :
    Function.Injective (stackingFirstPolygon n) :=
  (regularPolygonPhase_injective n).comp (ZMod.finEquiv n).injective

/-- The first phase is the actual source fixed rotational gauge zero. -/
theorem stackingFirstPolygon_zero (n : ℕ) [NeZero n] : stackingFirstPolygon n 0 = 0 := by
  simp [stackingFirstPolygon,regularPolygonPhase]

/-- Actual c=4/5 first-interface polygon equilibrium in native phase
representatives. Its diagonal derivative is proved zero by original oddness. -/
theorem stackingFirstPolygon_force_zero (n : ℕ) [NeZero n] (i : Fin n) :
    (∑ j : Fin n, deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (stackingFirstPolygon n i)-Real.Angle.toReal (stackingFirstPolygon n j))) = 0 := by
  classical
  let e := (ZMod.finEquiv n).toEquiv
  have hd0 : deriv (boundaryArticleKernel (4/5)) 0 = 0 := by
    have hh := boundaryArticleKernel_deriv_neg (4/5) 0
    simp only [neg_zero] at hh
    linarith
  have heterm (j : Fin n) : deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (stackingFirstPolygon n i)-Real.Angle.toReal (stackingFirstPolygon n j)) =
      if e i=e j then 0 else deriv (boundaryArticleKernel (4/5))
        (regularPolygonPhase n (e i)-regularPolygonPhase n (e j)) := by
    by_cases hij : i=j
    · subst j
      simp only [sub_self,hd0,ite_true]
    · rw [ite_eq_right (fun h => hij (e.injective h))]
      apply boundaryArticleKernel_deriv_eq_of_coe_eq
      simp only [Real.Angle.coe_sub,Real.Angle.coe_toReal]
      rfl
  simp_rw [heterm]
  calc
    _ = ∑ k : ZMod n, if e i=k then (0:ℝ) else deriv (boundaryArticleKernel (4/5))
        (regularPolygonPhase n (e i)-regularPolygonPhase n k) := by
      convert! e.sum_comp (fun k => if e i=k then (0:ℝ) else deriv (boundaryArticleKernel (4/5))
        (regularPolygonPhase n (e i)-regularPolygonPhase n k)) using 1
    _ = 0 := regularPolygon_article_derivative_sum_zero (4/5) n (e i)

end SteklovLean.Realization.Finite


