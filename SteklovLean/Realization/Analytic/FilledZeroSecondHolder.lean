module

public import SteklovLean.Realization.Analytic.FilledZeroWeightedPotential
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzHolder

@[expose] public section

/-! Actual Holder difference estimates for the weighted second derivative of
the zero mode, with the weighted source Holder bound stated explicitly. -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem filledZeroWeightedPotential_holder_bound {c d δ A a α x y : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0≤α) (hα1 : α≤1) (hx : a≤x) (hy : a≤y)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroWeightedPotential c d δ a q x-filledZeroWeightedPotential c d δ a q y| ≤
      ((1+26*filledZeroSizeConstant δ d)*A)*|x-y|^α := by
  have hK : 0≤filledZeroSizeConstant δ d := by unfold filledZeroSizeConstant; positivity
  have hl := filledZeroWeightedPotential_lipschitzOn hd hc ha hδ hδ2 hA hq hdecay
  have hb (s : Ici a) : |filledZeroWeightedPotential c d δ a q s.val|≤4*filledZeroSizeConstant δ d*A :=
    filledZeroWeightedPotential_abs_bound hd hc ha s.property hδ hδ2 hA hq hdecay
  have h := Holder.bounded_lipschitz_holder_bound
    (f := fun s : Ici a => filledZeroWeightedPotential c d δ a q s.val)
    (B := 4*filledZeroSizeConstant δ d*A) (L := (1+26*filledZeroSizeConstant δ d)*A)
    (by positivity) (by nlinarith only [mul_nonneg hK hA,hA]) hα0 hα1 hb
    (fun s t => by
      simpa only [Real.dist_eq,Subtype.dist_eq,NNReal.coe_mk] using! hl.dist_le_mul s.val s.property t.val t.property)
    ⟨x,hx⟩ ⟨y,hy⟩
  simpa only [Subtype.dist_eq,Real.dist_eq] using h

theorem filledZeroCandidate_second_weighted_holder_bound {c d δ A a α H x y : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0≤α) (hα1 : α≤1) (hx : a≤x) (hy : a≤y)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : ∀ s t : ℝ, a≤s → a≤t →
      |Real.exp (δ*s)*q s-Real.exp (δ*t)*q t|≤H*|s-t|^α) :
    |Real.exp (δ*x)*derivWithin (filledZeroCandidateDerivative c d a q) (Ici a) x-
      Real.exp (δ*y)*derivWithin (filledZeroCandidateDerivative c d a q) (Ici a) y| ≤
        (H+2*((1+26*filledZeroSizeConstant δ d)*A))*|x-y|^α := by
  have hp := filledZeroWeightedPotential_holder_bound hd hc ha hδ hδ2 hA hα0 hα1 hx hy hq hdecay
  have hs := hholder x y hx hy
  have he (s : ℝ) (ht : a≤s) :
      Real.exp (δ*s)*derivWithin (filledZeroCandidateDerivative c d a q) (Ici a) s =
        Real.exp (δ*s)*q s-2*filledZeroWeightedPotential c d δ a q s := by
    rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA ht hq hdecay).derivWithin
      (uniqueDiffOn_Ici a s ht)]
    unfold filledZeroWeightedPotential
    ring
  rw [he x hx,he y hy]
  have hr : (Real.exp (δ*x)*q x-2*filledZeroWeightedPotential c d δ a q x)-
      (Real.exp (δ*y)*q y-2*filledZeroWeightedPotential c d δ a q y) =
      (Real.exp (δ*x)*q x-Real.exp (δ*y)*q y)-
        2*(filledZeroWeightedPotential c d δ a q x-filledZeroWeightedPotential c d δ a q y) := by ring
  rw [hr]
  have h := abs_sub (Real.exp (δ*x)*q x-Real.exp (δ*y)*q y)
    (2*(filledZeroWeightedPotential c d δ a q x-filledZeroWeightedPotential c d δ a q y))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  nlinarith only [h,hs,hp]


end Steklov.Realization.Analytic
