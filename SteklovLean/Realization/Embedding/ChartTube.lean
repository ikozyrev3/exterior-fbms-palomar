module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleNormalPieces

@[expose] public section

/-! The two conditions of the abstract tube on one parametrized patch, with an explicit
constant in terms of the first derivative and its Lipschitz constant. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale


/-- The hypothesis of `normal_map_injective` at one pair of points. -/
def tubeCondition (κ : ℝ) (P Q N M : ExteriorAmbient) : Prop :=
  |⟪Q-P,N⟫| ≤ κ*‖P-Q‖^2 ∧ ‖N-M‖ ≤ κ*‖P-Q‖

theorem tubeCondition.mono {κ κ' : ℝ} {P Q N M : ExteriorAmbient} (h : tubeCondition κ P Q N M)
    (hk : κ ≤ κ') : tubeCondition κ' P Q N M :=
  ⟨h.1.trans (by gcongr),h.2.trans (by gcongr)⟩

/-- A common change of sign of the normals. -/
theorem tubeCondition.neg {κ : ℝ} {P Q N M : ExteriorAmbient} (h : tubeCondition κ P Q N M) :
    tubeCondition κ P Q (-N) (-M) := by
  refine ⟨?_,?_⟩
  · rw [inner_neg_right,abs_neg]; exact h.1
  · rw [neg_sub_neg,norm_sub_rev]; exact h.2

/-- A common isometry. -/
theorem tubeCondition.isometry {κ : ℝ} {P Q N M : ExteriorAmbient} (h : tubeCondition κ P Q N M)
    (T : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (p : ExteriorAmbient) :
    tubeCondition κ (p+T P) (p+T Q) (T N) (T M) := by
  unfold tubeCondition
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← map_sub,← map_sub,← map_sub,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]
  exact h

theorem cross_norm_sq (u v : ExteriorAmbient) :
    ‖articleAmbientCross u v‖^2 = ‖u‖^2*‖v‖^2 - ⟪u,v⟫^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.inner_apply]
  simp [articleAmbientCross,cross_apply]
  ring

theorem cross_norm_le (u v : ExteriorAmbient) : ‖articleAmbientCross u v‖ ≤ ‖u‖*‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [cross_norm_sq,mul_pow]
  linarith [sq_nonneg (⟪u,v⟫ : ℝ)]

theorem cross_sub (u v u' v' : ExteriorAmbient) :
    articleAmbientCross u v - articleAmbientCross u' v' =
      articleAmbientCross (u-u') v + articleAmbientCross u' (v-v') := by
  ext i
  fin_cases i <;> simp [articleAmbientCross,cross_apply] <;> ring

/-- A linear map with lower bound `m` spans a parallelogram of area at least `m²`. -/
theorem crossOf_lower {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} {m : ℝ} (hm : 0 < m)
    (h : ∀ w, m*‖w‖ ≤ ‖D w‖) : m^2 ≤ ‖crossOf D‖ := by
  let u := D (1,0)
  let v := D (0,1)
  have hv : m ≤ ‖v‖ := by simpa using h (0,1)
  have v0 : 0 < ‖v‖ := hm.trans_le hv
  let t : ℝ := ⟪u,v⟫/‖v‖^2
  have hu : m ≤ ‖u - t • v‖ := by
    have h1 := h (1,-t)
    have e : D (1,-t) = u - t • v := by
      rw [show ((1:ℝ),-t) = (1,0) - t • ((0:ℝ),(1:ℝ)) by simp,map_sub,map_smul]
    rw [e] at h1
    have : (1:ℝ) ≤ ‖((1:ℝ),-t)‖ := by simpa using norm_fst_le ((1:ℝ),-t)
    nlinarith
  have id : ‖crossOf D‖^2 = ‖v‖^2*‖u - t • v‖^2 := by
    change ‖articleAmbientCross u v‖^2 = _
    rw [cross_norm_sq,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs]
    unfold t
    field_simp
    ring
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [id,show (m^2)^2 = m^2*m^2 by ring]
  gcongr

theorem unit_sub_le {x y : ExteriorAmbient} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2*‖x-y‖/‖x‖ := by
  have x0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have y0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x-y) + (‖x‖⁻¹-‖y‖⁻¹) • y := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(‖x‖⁻¹-‖y‖⁻¹) • y‖ = |‖y‖-‖x‖|/‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,show ‖x‖⁻¹-‖y‖⁻¹ = (‖y‖-‖x‖)/(‖x‖*‖y‖) by field_simp,
      abs_div,abs_of_pos (mul_pos x0 y0)]
    field_simp
  rw [h1,norm_smul,norm_inv,norm_norm]
  have h2 := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h2
  rw [inv_mul_eq_div,← add_div]
  gcongr
  linarith

/-- The unit normals of two linear maps. -/
theorem unitCross_sub_le {D D' : ℝ × ℝ →L[ℝ] ExteriorAmbient} {m L : ℝ} (hm : 0 < m)
    (h : ∀ w, m*‖w‖ ≤ ‖D w‖) (h' : ∀ w, m*‖w‖ ≤ ‖D' w‖) (hL : ‖D‖ ≤ L) (hL' : ‖D'‖ ≤ L) :
    ‖unitCross D - unitCross D'‖ ≤ 4*L/m^2*‖D-D'‖ := by
  have c1 := crossOf_lower hm h
  have c2 := crossOf_lower hm h'
  have p1 : 0 < ‖crossOf D‖ := (by positivity : 0 < m^2).trans_le c1
  have p2 : 0 < ‖crossOf D'‖ := (by positivity : 0 < m^2).trans_le c2
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have one1 : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp
  have one2 : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp
  have d : ‖crossOf D - crossOf D'‖ ≤ 2*L*‖D-D'‖ := by
    unfold crossOf
    rw [cross_sub]
    refine (norm_add_le _ _).trans ?_
    have a1 := cross_norm_le (D (1,0) - D' (1,0)) (D (0,1))
    have a2 := cross_norm_le (D' (1,0)) (D (0,1) - D' (0,1))
    have b1 : ‖D (1,0) - D' (1,0)‖ ≤ ‖D-D'‖ := by
      simpa [one1] using (D-D').le_opNorm (1,0)
    have b2 : ‖D (0,1) - D' (0,1)‖ ≤ ‖D-D'‖ := by
      simpa [one2] using (D-D').le_opNorm (0,1)
    have b3 : ‖D (0,1)‖ ≤ L := (by simpa [one2] using D.le_opNorm (0,1) : _ ≤ ‖D‖).trans hL
    have b4 : ‖D' (1,0)‖ ≤ L := (by simpa [one1] using D'.le_opNorm (1,0) : _ ≤ ‖D'‖).trans hL'
    have e1 := a1.trans (mul_le_mul b1 b3 (norm_nonneg _) (norm_nonneg _))
    have e2 := a2.trans (mul_le_mul b4 b2 (norm_nonneg _) hL0)
    linarith
  unfold unitCross
  refine (unit_sub_le (norm_pos_iff.mp p1) (norm_pos_iff.mp p2)).trans ?_
  calc 2*‖crossOf D - crossOf D'‖/‖crossOf D‖ ≤ 2*(2*L*‖D-D'‖)/m^2 := by gcongr
    _ = _ := by ring

/-- **One patch.** A parametrization on a convex set whose derivative is `Λ`-Lipschitz, bounded
by `L`, and at distance at most `m` from a linear map with lower bound `2m`. -/
theorem patch_condition {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {Φ : ℝ × ℝ → ExteriorAmbient}
    {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ExteriorAmbient} {A : ℝ × ℝ →L[ℝ] ExteriorAmbient} {m L Λ : ℝ}
    (hm : 0 < m) (hΛ : 0 ≤ Λ) (hA : ∀ w, 2*m*‖w‖ ≤ ‖A w‖)
    (hD : ∀ x ∈ S, HasFDerivWithinAt Φ (D x) S x) (near : ∀ x ∈ S, ‖D x - A‖ ≤ m)
    (hL : ∀ x ∈ S, ‖D x‖ ≤ L) (lip : ∀ x ∈ S, ∀ y ∈ S, ‖D x - D y‖ ≤ Λ*‖x-y‖) :
    ∀ x ∈ S, ∀ y ∈ S, m*‖x-y‖ ≤ ‖Φ x - Φ y‖ ∧
      tubeCondition (Λ/m^2+4*L*Λ/m^3) (Φ x) (Φ y) (unitCross (D x)) (unitCross (D y)) := by
  intro x hx y hy
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x hx)
  have low (z) (hz : z ∈ S) (w) : m*‖w‖ ≤ ‖D z w‖ := by
    have h1 := (D z - A).le_opNorm w
    have h2 := mul_le_mul_of_nonneg_right (near z hz) (norm_nonneg w)
    have h3 := norm_sub_norm_le (A w) (D z w)
    rw [norm_sub_rev] at h3
    change ‖D z w - A w‖ ≤ _ at h1
    linarith [hA w]
  have lo : m*‖x-y‖ ≤ ‖Φ x - Φ y‖ := by
    have h1 := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le' hD near hy hx
    have h2 := norm_sub_norm_le (A (x-y)) (Φ x - Φ y)
    rw [norm_sub_rev (A (x-y))] at h2
    linarith [hA (x-y)]
  have quad : ‖Φ y - Φ x - D x (y-x)‖ ≤ Λ*‖x-y‖*‖y-x‖ := by
    have seg := hS.segment_subset hx hy
    refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := D)
      (fun z hz => (hD z (seg hz)).mono seg) (fun z hz => ?_) (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)
    refine (lip z (seg hz) x hx).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
    have e : a • x + b • y - x = b • (y-x) := by
      rw [show a = 1-b by linarith]; module
    rw [e,norm_smul,Real.norm_of_nonneg hb,norm_sub_rev x y]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  let d := ‖x-y‖
  let r := ‖Φ x - Φ y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have dr : d ≤ r/m := by rw [le_div_iff₀ hm]; linarith [show m*d ≤ r from lo]
  have k1 : 0 ≤ Λ/m^2 := by positivity
  have k2 : 0 ≤ 4*L*Λ/m^3 := by positivity
  have inj : Function.Injective (D x) := by
    refine (injective_iff_map_eq_zero (D x)).mpr fun w hw => ?_
    have h1 := low x hx w
    rw [hw,norm_zero] at h1
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
  refine ⟨lo,?_,?_⟩
  · have e : ⟪Φ y - Φ x,unitCross (D x)⟫ = ⟪Φ y - Φ x - D x (y-x),unitCross (D x)⟫ := by
      rw [inner_sub_left (Φ y - Φ x),unitCross_orthogonal,sub_zero]
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [unitCross_norm inj,mul_one]
    refine quad.trans ?_
    rw [norm_sub_rev y x]
    change Λ*d*d ≤ _*r^2
    calc Λ*d*d ≤ Λ*(r/m)*(r/m) := by gcongr
      _ = Λ/m^2*r^2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · refine (unitCross_sub_le hm (low x hx) (low y hy) (hL x hx) (hL y hy)).trans ?_
    calc 4*L/m^2*‖D x - D y‖ ≤ 4*L/m^2*(Λ*(r/m)) := by
          gcongr
          exact (lip x hx y hy).trans (mul_le_mul_of_nonneg_left dr hΛ)
      _ = 4*L*Λ/m^3*r := by field_simp
      _ ≤ _ := by gcongr; linarith

end SteklovLean.Realization.Embedding
