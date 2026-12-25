module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Finite.ArticleForcedExtendedRectangle

@[expose] public section

/-! Exact sphere contact in the coordinates of the attached rectangle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

def rectangleExterior (F : RectMap) :=
  ∀ p, 1 ≤ ‖F p‖ ∧ (‖F p‖ = 1 ↔ |p.2.val| = Real.pi/2)

theorem rectangleExterior.append {F G : RectMap} (h : rectangleExterior F)
    (g : rectangleExterior G) : rectangleExterior (appendRect F G) := by
  intro p
  unfold appendRect
  split
  · exact h _
  · exact g _

theorem rectangleExterior_of_chart (F : RectMap)
    (h : ∀ p, ∃ Y : ExteriorAmbient, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Y.ofLp 0 = Real.cos p.2.val * r ∧ F p = sphereChart Y) :
    rectangleExterior F := by
  intro p
  obtain ⟨Y,r,hr,hr1,hx,he⟩ := h p
  rw [he]
  have hl : 0 ≤ Y.ofLp 0 := hx.symm ▸ mul_nonneg
    (Real.cos_nonneg_of_mem_Icc p.2.property) hr.le
  have hd : 0 < sphereChartDenom Y := by
    unfold sphereChartDenom
    linarith [sq_nonneg ‖Y‖,mul_le_of_le_one_left hr.le (Real.cos_le_one p.2.val)]
  have H := sphereChart_norm_sq_sub_one Y hd.ne'
  have hu : 1 ≤ ‖sphereChart Y‖ := by
    have hp : 0 ≤ 2*Y.ofLp 0 / sphereChartDenom Y := by positivity
    nlinarith [norm_nonneg (sphereChart Y)]
  refine ⟨hu,?_,?_⟩
  · intro e
    by_contra hn
    have hφ := (abs_le.mpr p.2.property).lt_of_ne hn
    have hpos := mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)) hr
    rw [e,hx] at H
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hpos) hd]
  · intro e
    have hz : Real.cos p.2.val = 0 := by
      rw [← Real.cos_abs,e,Real.cos_pi_div_two]
    rw [hx,hz,zero_mul,mul_zero,zero_div] at H
    nlinarith

theorem collarRectangle_exterior {ρ : ℝ} (hp : 0 < ρ) (hs : 4*ρ < 1)
    (rev : Bool) (f : ℝ × ℝ → ℝ) : rectangleExterior (collarRectangle ρ rev f) := by
  apply rectangleExterior_of_chart
  intro p
  obtain ⟨hl,hu⟩ := radial_window hp rev p
  refine ⟨articlePregluingVerticalGraphPoint f (radialPoint ρ rev p),_,
    hp.trans_le hl,hu.trans_lt hs,?_,rfl⟩
  rw [articlePregluingVerticalGraphPoint_coord0]
  simp only [radialPoint,ray,mul_comm]

theorem extendedRectangle_exterior {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hsmall : 4*ρ < 1)
    (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :
    rectangleExterior (extendedRectangle χ a k c ρ B gap outer) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  refine ((collarRectangle_exterior hp hsmall true _).append ?_).append
    (collarRectangle_exterior hp hsmall false _)
  apply rectangleExterior_of_chart
  intro p
  let s := longitudinal χ a k c ρ p
  have hl := (forced_factor_bounds hc he hs hn hm ha (σ := s) (k := k) (c := c)
    (by nlinarith [abs_nonneg k]) (by linarith) (abs_le.mpr p.2.property)).1
  have hu : forcedFactor χ a k c s p.2 ≤ ρ :=
    (straighten hc he hs hn hm ha hk hb hr p).property.2
  exact ⟨_,_,lt_of_lt_of_le (by positivity) hl,hu.trans_lt (by linarith),
    forced_first χ a k c B s p.2,rfl⟩

def sideAngle (b : Bool) : coreAngles :=
  ⟨edgeAngle b,by cases b <;> simp [edgeAngle,neg_div] <;> linarith [Real.pi_pos]⟩

def rectangleSide (F : RectMap) (b : Bool) (t : Icc (0:ℝ) 1) := F (t,sideAngle b)

theorem rectangleExterior.slice {F : RectMap} (h : rectangleExterior F) :
    range F ∩ {X | ‖X‖ = 1} = ⋃ b, range (rectangleSide F b) := by
  ext X
  constructor
  · rintro ⟨⟨⟨t,φ⟩,rfl⟩,hx⟩
    have he : |φ.val| = Real.pi/2 := (h (t,φ)).2.mp hx
    rcases (abs_eq (by positivity : 0 ≤ Real.pi/2)).mp he with e|e
    · exact mem_iUnion.mpr ⟨true,t,congrArg (fun ψ => F (t,ψ)) (Subtype.ext e.symm)⟩
    · have eq : sideAngle false = φ := Subtype.ext (by simp [sideAngle,edgeAngle,e,neg_div])
      exact mem_iUnion.mpr ⟨false,t,congrArg (fun ψ => F (t,ψ)) eq⟩
  · intro hx
    obtain ⟨b,t,rfl⟩ := mem_iUnion.mp hx
    refine ⟨⟨(t,sideAngle b),rfl⟩,(h (t,sideAngle b)).2.mpr ?_⟩
    cases b <;> simp [sideAngle,edgeAngle,neg_div] <;> positivity


end SteklovLean.Realization.Finite.BridgeScale
