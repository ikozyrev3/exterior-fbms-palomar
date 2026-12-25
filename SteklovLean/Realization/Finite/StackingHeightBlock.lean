module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingContinuity

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact source waist normalization on ALL original interface labels. -/
def StackingZeroMean (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {x | ∑ j, x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ j, (x j+y j))=0
    rw [Finset.sum_add_distrib,hx,hy,add_zero]
  smul_mem' := by
    intro a x hx
    change (∑ j, a*x j)=0
    rw [← Finset.mul_sum,hx,mul_zero]

/-- Actual uniform mean over ALL original interface centres. -/
def stackingHeightMean (I : Type*) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (Fintype.card I : ℝ)⁻¹ * ∑ j, f j
  map_add' f g := by simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,RingHom.id_apply]
    ring

/-- Literal source limiting height block hhat-xi with sum xi=0. -/
def stackingHeightBlock (I : Type*) [Fintype I] :
    (ℝ × StackingZeroMean I) →ₗ[ℝ] (I → ℝ) where
  toFun p j := p.1-p.2.val j
  map_add' p q := by funext j; change (p.1+q.1)-(p.2.val j+q.2.val j)=(p.1-p.2.val j)+(q.1-q.2.val j); ring
  map_smul' a p := by funext j; change a*p.1-a*p.2.val j=a*(p.1-p.2.val j); ring

theorem stackingHeightMean_block (I : Type*) [Fintype I] [Nonempty I]
    (p : ℝ × StackingZeroMean I) : stackingHeightMean I (stackingHeightBlock I p) = p.1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx : ∑ j, p.2.val j = 0 := p.2.property
  change (Fintype.card I : ℝ)⁻¹ * (∑ j, (p.1-p.2.val j)) = p.1
  rw [Finset.sum_sub_distrib,hx,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- Explicit inverse: hhat=mean(f), xi=mean(f)-f. Neither a desired inverse
nor a reflected symmetry constraint is assumed. -/
def stackingHeightBlockEquiv (I : Type*) [Fintype I] [Nonempty I] :
    (ℝ × StackingZeroMean I) ≃ₗ[ℝ] (I → ℝ) where
  toFun := stackingHeightBlock I
  invFun f := (stackingHeightMean I f,⟨fun j => stackingHeightMean I f-f j,by
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change (∑ j, (stackingHeightMean I f-f j))=0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (Fintype.card I : ℝ)*((Fintype.card I : ℝ)⁻¹ * ∑ j, f j)-(∑ j, f j)=0
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul,sub_self]⟩)
  left_inv p := by
    apply Prod.ext
    · exact stackingHeightMean_block I p
    · apply Subtype.ext
      funext j
      change stackingHeightMean I (stackingHeightBlock I p)-(stackingHeightBlock I p) j=p.2.val j
      rw [stackingHeightMean_block]
      change p.1-(p.1-p.2.val j)=p.2.val j
      ring
  right_inv f := by
    funext j
    change stackingHeightMean I f-(stackingHeightMean I f-f j)=f j
    ring
  map_add' := map_add (stackingHeightBlock I)
  map_smul' := map_smul (stackingHeightBlock I)

def stackingHeightBlockContinuousEquiv (I : Type*) [Fintype I] [Nonempty I] :
    (ℝ × StackingZeroMean I) ≃L[ℝ] (I → ℝ) :=
  (stackingHeightBlockEquiv I).toContinuousLinearEquiv

/-- Actual finite dependent collection of all source height diagonal
blocks, with every positive count n(i)+1 and every finite sheet count. -/
def stackingFiniteHeightEquiv (n : ℕ → ℕ) (m : ℕ) :
    ((i : Fin (m+1)) → ℝ × StackingZeroMean (Fin (n i.val+1))) ≃L[ℝ]
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) :=
  ContinuousLinearEquiv.piCongrRight (fun i => stackingHeightBlockContinuousEquiv _)


/-- Actual geometric regular kernel combination at a source bridge centre.
Independent of radial growth alpha; every field and own regular part is
on the ORIGINAL c=4/5 native cylinder. -/
def stackingHeightKernelValue (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (i : ℕ) (j : Fin (n i)) : ℝ :=
  let q := boundaryCylinderPoint (4/5) (angle i j)
  (∑ k ∈ Finset.univ.erase j, waist i k * boundaryCylinderPoleFieldExtension (4/5) (angle i k) q)+
    waist i j * boundaryCylinderPoleRegularPart (4/5) (angle i j) q-
    (stackingInterfaceField ell n angle waist (i-1) q+stackingInterfaceField ell n angle waist (i+1) q)/2

/-- Exact ORIGINAL unscaled height formula: radial height plus actual
regular kernel value minus the physical logarithmic waist term. -/
theorem stackingHeightResidual_eq_kernelValue (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell) :
    stackingHeightResidual ell n angle waist alpha i j =
      stackingHalfGapHeight alpha i+stackingHeightKernelValue ell n angle waist i j-
        waist i j*Real.log (2*(4/5:ℝ)/waist i j) := by
  rw [stackingHeightResidual,stackingHalfGapRegularPart_expansion ell n angle waist alpha i j hi]
  have hu : upsilon (4/5) (Real.artanh (4/5:ℝ))=1 :=
    upsilon_boundary (by norm_num) (by norm_num)
  change stackingHalfGapHeight alpha i * upsilon (4/5) (Real.artanh (4/5:ℝ))+_+_-_-_=_
  rw [hu,mul_one]
  unfold stackingHeightKernelValue
  ring

/-- Genuine interface fields scale linearly with their ORIGINAL waists,
including inactive source endpoints. -/
theorem stackingInterfaceField_scale (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (t : ℝ) (i : ℕ)
    (q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh (4/5:ℝ))) :
    stackingInterfaceField ell n angle (fun i j => t*waist i j) i q =
      t*stackingInterfaceField ell n angle waist i q := by
  unfold stackingInterfaceField
  split_ifs
  · simp only [Finset.mul_sum,mul_assoc]
  · simp

/-- The ACTUAL regular kernel value is homogeneous in all waists. This
justifies removing the common tau scale, not an assumed normalization. -/
theorem stackingHeightKernelValue_scale (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (t : ℝ) (i : ℕ) (j : Fin (n i)) :
    stackingHeightKernelValue ell n angle (fun i j => t*waist i j) i j =
      t*stackingHeightKernelValue ell n angle waist i j := by
  dsimp only [stackingHeightKernelValue]
  rw [stackingInterfaceField_scale,stackingInterfaceField_scale]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

/-- Exact tau-scaled ORIGINAL geometric height residual before taking any
singular limit or applying the height implicit function theorem. -/
theorem stackingHeightResidual_eq_scaled_kernelValue (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (t : ℝ) (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell) :
    stackingHeightResidual ell n angle (fun i j => t*waist i j) alpha i j =
      stackingHalfGapHeight alpha i+t*stackingHeightKernelValue ell n angle waist i j-
        (t*waist i j)*Real.log (2*(4/5:ℝ)/(t*waist i j)) := by
  rw [stackingHeightResidual_eq_kernelValue ell n angle _ alpha i j hi,
    stackingHeightKernelValue_scale]


end SteklovLean.Realization.Finite


