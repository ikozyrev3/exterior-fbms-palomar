module

public import SteklovLean.Realization.Finite.StackingNextFrechet
public import SteklovLean.Realization.Finite.StackingPinnedKernel

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual finite family of source phase velocities with precisely the
first centre fixed. Counts are n(i)+1, allowing every positive count. -/
def StackingFinitePhases (n : ℕ → ℕ) (m : ℕ) :
    Submodule ℝ ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) where
  carrier := {x | x 0 0 = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x 0 0+y 0 0=0; rw [hx,hy,add_zero]
  smul_mem' := by intro a x hx; change a*x 0 0=0; rw [hx,mul_zero]

/-- Finite assembly of the actual native q=0 source phase derivative
blocks. Its first block is the literal regular polygon derivative; later
blocks use v. Identification with one full force map requires v(0) to be
that polygon. First phase equation is omitted by setting its output coordinate
zero; later blocks retain the full preceding-phase coupling. -/
def stackingFiniteAmbientDerivative (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) :
    ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) →L[ℝ]
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) :=
  let P (i : Fin (m+1)) :
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) →L[ℝ] (Fin (n i.val+1) → ℝ) :=
    ContinuousLinearMap.proj i
  ContinuousLinearMap.pi (fun i => if hi : i=0 then
    ContinuousLinearMap.pi (fun j => if j=0 then 0 else
      ∑ k, stackingFirstPhaseWeight (n i.val+1) j k •
        ((ContinuousLinearMap.proj j).comp (P i)-
          (ContinuousLinearMap.proj k).comp (P i)))
    else
      (stackingNextJointDerivative (v (i.val-1)) (v i.val)).comp
        ((P (⟨i.val-1,by omega⟩ : Fin (m+1))).prod (P i)))

/-- The assembled original derivative on the exact gauge-fixed source
space. The omitted row is zero by construction, not an extra equation. -/
def stackingFinitePhaseDerivative (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) :
    StackingFinitePhases n m →ₗ[ℝ] StackingFinitePhases n m :=
  (stackingFiniteAmbientDerivative n m v).toLinearMap.restrict (by
    intro x hx
    change stackingFiniteAmbientDerivative n m v x 0 0 = 0
    simp [stackingFiniteAmbientDerivative])

/-- The complete finite triangular operator is injective. First block
uses the proved pinned polygon kernel; all subsequent blocks use the
actual native current-interface inverse and the preceding zero rows. -/
theorem stackingFinitePhaseDerivative_injective (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    Function.Injective (stackingFinitePhaseDerivative n m v) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hh : stackingFiniteAmbientDerivative n m v x.1 = 0 := congrArg Subtype.val hx
  have hfirst : x.1 0 = 0 := by
    apply stackingFirstPhase_pinned_kernel_zero (n 0+1) (x.1 0) x.2
    intro j hj
    have he := congrFun (congrFun hh 0) j
    convert! he using 1 <;> simp [stackingFiniteAmbientDerivative,hj] <;> rfl
  have hz : ∀ a (ha : a<m+1), x.1 ⟨a,ha⟩ = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      by_cases ha0 : a=0
      · subst a
        exact hfirst
      · let p : Fin (m+1) := ⟨a-1,by omega⟩
        let i : Fin (m+1) := ⟨a,ha⟩
        have hp : x.1 p = 0 := ih (a-1) (by omega) p.isLt
        have hi0 : i ≠ 0 := by intro h; have := congrArg Fin.val h; exact ha0 this
        have he := congrFun hh i
        have he' : stackingNextJointDerivative (v (a-1)) (v a) (x.1 p,x.1 i) = 0 := by
          convert! he using 1 <;>
            simp [stackingFiniteAmbientDerivative,hi0,p,i]
        rw [hp] at he'
        have hs : ∀ j k, v a j ≠ v (a-1) k := by
          have heq : a-1+1=a := by omega
          have hs := hsep (a-1)
          rw [heq] at hs
          exact hs
        apply (stackingNextCurrentDerivative_bijective (v (a-1)) (v a) hs).injective
        change stackingNextJointDerivative (v (a-1)) (v a) (0,x.1 i) =
          stackingNextCurrentDerivative (v (a-1)) (v a) 0
        rw [he',map_zero]
  apply Subtype.ext
  funext i
  exact hz i.val i.isLt

theorem stackingFinitePhaseDerivative_bijective (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    Function.Bijective (stackingFinitePhaseDerivative n m v) :=
  ⟨stackingFinitePhaseDerivative_injective n m v hsep,
    LinearMap.injective_iff_surjective.mp (stackingFinitePhaseDerivative_injective n m v hsep)⟩

/-- Continuous linear inverse of the FULL finite original block operator,
with arbitrary positive interface counts and any number of interfaces. -/
def stackingFinitePhaseEquiv (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m :=
  (LinearEquiv.ofBijective (stackingFinitePhaseDerivative n m v)
    (stackingFinitePhaseDerivative_bijective n m v hsep)).toContinuousLinearEquiv


end SteklovLean.Realization.Finite


