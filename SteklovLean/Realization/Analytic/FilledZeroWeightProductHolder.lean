module

public import SteklovLean.Realization.Analytic.FilledZeroSecondHolder
public import SteklovLean.Realization.Analytic.FilledZeroWeightedResidual
public import SteklovLean.Realization.Analytic.Holder.HalfLineDerivativeHolder
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Holder control of the actual weight-product terms in the second derivative
of exp(delta*t)*(u-C), including the lower endpoint. -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem filledZero_weight_product_holder_bounds {c d δ A a α x y : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0≤α) (hα1 : α≤1) (hx : a≤x) (hy : a≤y)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledZeroWeightedResidual c d δ a q x-filledZeroWeightedResidual c d δ a q y|≤
      ((6+65*filledZeroSizeConstant δ d)*A)*|x-y|^α ∧
    |filledZeroWeightedFirst c d δ a q x-filledZeroWeightedFirst c d δ a q y|≤
      ((6+65*filledZeroSizeConstant δ d)*A)*|x-y|^α := by
  have hK : 0≤filledZeroSizeConstant δ d := by unfold filledZeroSizeConstant; positivity
  have hL : 0≤(6+65*filledZeroSizeConstant δ d)*A := by positivity
  have h0 (t : ℝ) (ht : a≤t) :
      |filledZeroWeightedResidual c d δ a q t|≤filledZeroSizeConstant δ d*A := by
    have h := filledZeroCandidate_uniform_size hd hc ha ht hδ hδ2 hA q hq hdecay
    unfold filledZeroWeightedResidual
    rw [abs_mul,abs_of_pos (Real.exp_pos (δ*t))]
    change |filledZeroEndConstant c d a q|+_≤filledZeroSizeConstant δ d*A at h
    nlinarith only [h,abs_nonneg (filledZeroEndConstant c d a q)]
  have hv (t : ℝ) (ht : a≤t) :
      |filledZeroWeightedFirst c d δ a q t|≤(1+10*filledZeroSizeConstant δ d)*A := by
    simpa only [filledZeroWeightedFirst,abs_mul,abs_of_pos (Real.exp_pos (δ*t))]
      using filledZeroCandidate_first_weighted_bound hd hc ha ht hδ hδ2 hA hq hdecay
  constructor
  · apply Holder.halfLine_derivative_holder_bound hL (B := filledZeroSizeConstant δ d*A)
      (by nlinarith only [hK,hA,mul_nonneg hK hA]) hα0 hα1
      (fun t ht => hasDerivWithinAt_filledZeroWeightedResidual hd hc hδ hA ht hq hdecay)
      (fun t ht => h0 t ht) ?_ hx hy
    intro t ht
    have h := filledZeroWeightedResidual_C2_size_bound hd hc ha ht hδ hδ2 hA hq hdecay
    nlinarith only [h,abs_nonneg (filledZeroEndConstant c d a q),
      abs_nonneg (filledZeroWeightedResidual c d δ a q t),abs_nonneg (filledZeroWeightedResidualSecond c d δ a q t)]
  · apply Holder.halfLine_derivative_holder_bound hL (B := (1+10*filledZeroSizeConstant δ d)*A)
      (by nlinarith only [hK,hA,mul_nonneg hK hA]) hα0 hα1
      (fun t ht => hasDerivWithinAt_filledZeroWeightedFirst hd hc hδ hA ht hq hdecay)
      (fun t ht => hv t ht) ?_ hx hy
    intro t ht
    have h2 := filledZeroCandidate_second_weighted_bound hd hc ha ht hδ hδ2 hA hq hdecay
    rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA ht hq hdecay).derivWithin
      (uniqueDiffOn_Ici a t ht)] at h2
    have hQ : |Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t)|≤
        (1+8*filledZeroSizeConstant δ d)*A := by
      simpa only [abs_mul,abs_of_pos (Real.exp_pos (δ*t))] using h2
    have h := abs_add_le (δ*filledZeroWeightedFirst c d δ a q t)
      (Real.exp (δ*t)*(q t-2*neckPotential t*filledZeroCandidate c d a q t))
    rw [abs_mul,abs_of_pos hδ] at h
    have hm := mul_le_mul_of_nonneg_right hδ2 (abs_nonneg (filledZeroWeightedFirst c d δ a q t))
    nlinarith only [h,hm,hQ,hv t ht,hK,hA,mul_nonneg hK hA]

theorem filledZeroWeightedResidualSecond_holder_bound {c d δ A a α H x y : ℝ}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0≤α) (hα1 : α≤1) (hx : a≤x) (hy : a≤y)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : ∀ s t : ℝ, a≤s → a≤t →
      |Real.exp (δ*s)*q s-Real.exp (δ*t)*q t|≤H*|s-t|^α) :
    |filledZeroWeightedResidualSecond c d δ a q x-filledZeroWeightedResidualSecond c d δ a q y|≤
      (H+(50+572*filledZeroSizeConstant δ d)*A)*|x-y|^α := by
  obtain ⟨hR,hV⟩ := filledZero_weight_product_holder_bounds hd hc ha hδ hδ2 hA hα0 hα1 hx hy hq hdecay
  have hQ := filledZeroCandidate_second_weighted_holder_bound hd hc ha hδ hδ2 hA hα0 hα1 hx hy hq hdecay hholder
  rw [(hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA hx hq hdecay).derivWithin
    (uniqueDiffOn_Ici a x hx),
    (hasDerivWithinAt_filledZeroCandidateDerivative hd hc hδ hA hy hq hdecay).derivWithin
    (uniqueDiffOn_Ici a y hy)] at hQ
  have hr : filledZeroWeightedResidualSecond c d δ a q x-filledZeroWeightedResidualSecond c d δ a q y =
      δ^2*(filledZeroWeightedResidual c d δ a q x-filledZeroWeightedResidual c d δ a q y)+
      2*δ*(filledZeroWeightedFirst c d δ a q x-filledZeroWeightedFirst c d δ a q y)+
      (Real.exp (δ*x)*(q x-2*neckPotential x*filledZeroCandidate c d a q x)-
        Real.exp (δ*y)*(q y-2*neckPotential y*filledZeroCandidate c d a q y)) := by
    unfold filledZeroWeightedResidualSecond
    ring
  rw [hr]
  have h0 := abs_add_le
    (δ^2*(filledZeroWeightedResidual c d δ a q x-filledZeroWeightedResidual c d δ a q y))
    (2*δ*(filledZeroWeightedFirst c d δ a q x-filledZeroWeightedFirst c d δ a q y))
  have h1 := abs_add_le
    (δ^2*(filledZeroWeightedResidual c d δ a q x-filledZeroWeightedResidual c d δ a q y)+
      2*δ*(filledZeroWeightedFirst c d δ a q x-filledZeroWeightedFirst c d δ a q y))
    (Real.exp (δ*x)*(q x-2*neckPotential x*filledZeroCandidate c d a q x)-
      Real.exp (δ*y)*(q y-2*neckPotential y*filledZeroCandidate c d a q y))
  simp only [abs_mul,abs_pow,abs_of_pos hδ,abs_of_pos (by norm_num : (0:ℝ)<2)] at h0
  have hd2 : δ^2≤4 := by nlinarith only [hδ,hδ2]
  have hmR := mul_le_mul hd2 hR
    (abs_nonneg (filledZeroWeightedResidual c d δ a q x-filledZeroWeightedResidual c d δ a q y))
    (by norm_num : (0:ℝ)≤4)
  have hmV := mul_le_mul hδ2 hV
    (abs_nonneg (filledZeroWeightedFirst c d δ a q x-filledZeroWeightedFirst c d δ a q y))
    (by norm_num : (0:ℝ)≤2)
  nlinarith only [h0,h1,hmR,hmV,hQ]

theorem filledZeroWeightedResidualSecond_holderWith {c d δ A a : ℝ} {α H : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα1 : (α : ℝ)≤1) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    HolderWith ⟨(H : ℝ)+(50+572*filledZeroSizeConstant δ d)*A,
      by unfold filledZeroSizeConstant; positivity⟩ α
      (fun s : Ici a => filledZeroWeightedResidualSecond c d δ a q s.val) := by
  apply Holder.holderWith_of_real_bound
  intro x y
  have hraw (s t : ℝ) (hs : a≤s) (ht : a≤t) :
      |Real.exp (δ*s)*q s-Real.exp (δ*t)*q t|≤(H : ℝ)*|s-t|^(α : ℝ) := by
    simpa only [Subtype.dist_eq,Real.dist_eq] using! hholder.dist_le ⟨s,hs⟩ ⟨t,ht⟩
  simpa only [Subtype.dist_eq,Real.dist_eq] using!
    filledZeroWeightedResidualSecond_holder_bound hd hc ha hδ hδ2 hA α.coe_nonneg hα1
      x.property y.property hq hdecay hraw

end Steklov.Realization.Analytic
