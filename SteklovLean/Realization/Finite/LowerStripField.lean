module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryCollarKernel
public import SteklovLean.Realization.Finite.BulkReflection
public import SteklovLean.Realization.Finite.UniformGeometryRadialField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.LowerStrip
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {I J : Type*} [Fintype I] [Fintype J] {c : ℝ}

/-- Absolute height and angular lift, with a smooth extension across the physical boundary. -/
def field (d : ℝ) (A : FiniteDoublingData c I J) (z : ℝ × ℝ) : ℝ :=
  A.background / d * upsilon c z.1 +
    (∑ j, A.boundaryWeight j * BoundaryCollar.field c z.1
      (-Real.Angle.toReal (A.boundaryAngle j) + z.2)) +
    ∑ i, A.fullWeight i * BulkInterior.extensionField c (A.fullPole i).1.1
      (z.1,-Real.Angle.toReal (A.fullPole i).1.2 + z.2)

theorem angle (v : AddCircle (2*Real.pi)) (θ : ℝ) :
    v + ((-Real.Angle.toReal v + θ : ℝ) : AddCircle (2*Real.pi)) =
      (θ : AddCircle (2*Real.pi)) := by
  change ((show Real.Angle from v) + ((-Real.Angle.toReal v + θ : ℝ) : Real.Angle) ) = (θ : Real.Angle)
  rw [Real.Angle.coe_add,Real.Angle.coe_neg,Real.Angle.coe_toReal,add_neg_cancel_left]

theorem interior_eq (p : InteriorCylinderPole c) (t θ : ℝ) (ht : Real.artanh c ≤ t) :
    interiorCylinderTwoPointPullback c p.1.2 t p.1.1 (-Real.Angle.toReal p.1.2 + θ) =
      interiorCylinderPoleFieldExtension c p (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) := by
  classical
  rw [interiorCylinderTwoPointPullback,dite_eq_left p.2,dite_eq_left ht]
  have he : twoPointNativeEvaluation c p.1.2 t ht (-Real.Angle.toReal p.1.2 + θ) =
      (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) := by
    rw [twoPointNativeEvaluation,angle]
  have hp : twoPointNativePole c p.1.2 p.1.1 p.2 = p := rfl
  simp only [he,hp,interiorCylinderPoleFieldExtension]
  split_ifs <;> first | rfl | contradiction

theorem weighted (n : ℕ) (w β : I → ℝ) (f : I → ℝ × ℝ → ℝ) (t θ B : ℝ)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) (t,β i+θ) ∧
      ‖iteratedFDeriv ℝ n (f i) (t,β i+θ)‖ ≤ B) :
    let F := fun z : ℝ × ℝ => ∑ i, w i * f i (z.1,β i+z.2)
    ContDiffAt ℝ ∞ F (t,θ) ∧ ‖iteratedFDeriv ℝ n F (t,θ)‖ ≤ (∑ i, |w i|)*B := by
  have hs (i : I) : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => f i (z.1,β i+z.2)) (t,θ) :=
    (h i).1.comp (t,θ) (f := fun z : ℝ × ℝ => (z.1,β i+z.2)) (by fun_prop)
  have hm (i : I) (_ : i ∈ Finset.univ) : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => w i * f i (z.1,β i+z.2)) (t,θ) := contDiffAt_const.mul (hs i)
  refine ⟨ContDiffAt.sum hm,?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hm i hi).of_le (by simp)),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => w i • f i (z.1,β i+z.2)) (t,θ)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hs i).of_le (by simp)),norm_smul,Real.norm_eq_abs]
  have hh := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f i) n (0,β i) (t,θ)
  simp only [Prod.mk_add_mk,zero_add] at hh
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show (fun z : ℝ × ℝ => f i (z.1,β i+z.2)) = (fun z => f i ((0,β i)+z)) by
    funext ⟨a,b⟩; simp,hh]
  exact (h i).2

theorem background (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ a t θ : ℝ, Real.artanh (realizationCriticalParameter d) ≤ t →
      t ≤ realizationCriticalHeight d + 3 →
      ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => a/d * upsilon (realizationCriticalParameter d) z.1)
        (t,θ)‖ ≤ |a|/d*C := by
  obtain ⟨C,hC,h⟩ := finiteDoublingUpsilon_iteratedDeriv_window_bound_through_last_patch n
  refine ⟨C,hC,?_⟩
  intro d hd hd1 a t θ ht ht'
  let c := realizationCriticalParameter d
  unfold realizationCriticalHeight at ht'
  have hh := h d hd hd1 (t-Real.artanh c) (sub_nonneg.mpr ht) (by unfold c; linarith)
  change |iteratedDeriv n (upsilon c) (Real.artanh c + (t-Real.artanh c))| ≤ C at hh
  rw [add_sub_cancel] at hh
  let f := fun u : ℝ => a/d * upsilon c u
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hf : ContDiffAt ℝ ∞ f (L (t,θ)) := by unfold f; fun_prop
  apply (linearPullback_iteratedFDeriv_norm_bound_at L n (t,θ) hf).trans
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_fst_le ..)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  unfold f
  rw [iteratedDeriv_const_mul_field,abs_mul,abs_div,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left hh (by positivity)


