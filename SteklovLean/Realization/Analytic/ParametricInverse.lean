module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.ArticleFullMatchedData
public import SteklovLean.Realization.Finite.InitialFullEndpoint
public import SteklovLean.Realization.Finite.StackingChartRotation

@[expose] public section

/-! **lem:continuity: the middle graphs of the bridges and the force.** The pregluing chooses the graphs of the middle surface for every force by an existence statement. Here the choice is shown to be
unique: the graph is read in an explicit chart of the middle surface, which depends smoothly on the centre. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **An inverse of a chart with parameters is smooth jointly in the parameters and the point**, however it was chosen: it is enough that it takes values in a set on which the charts are injective. -/
theorem contDiffAt_parametric_inverse {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {H : P × W → W} {g : P × W → W} {z : P × W} {A : W ≃L[ℝ] W} {V : Set W} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hH : ContDiffAt ℝ n H (z.1, g z)) (hA : HasFDerivAt (fun w => H (z.1, w)) (A : W →L[ℝ] W) (g z))
    (hV : V ∈ 𝓝 (g z)) (inj : ∀ᶠ p in 𝓝 z.1, InjOn (fun w => H (p, w)) V) (hg : ∀ᶠ y in 𝓝 z, g y ∈ V ∧ H (y.1, g y) = y.2) : ContDiffAt ℝ n g z := by
  have n0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  let w := g z
  let D := fderiv ℝ H (z.1, w)
  have dH : HasFDerivAt H D (z.1, w) := (hH.differentiableAt n0).hasFDerivAt
  have eA : D.comp (ContinuousLinearMap.inr ℝ P W) = A := (dH.comp w (hasFDerivAt_prodMk_right z.1 w)).unique hA
  let f : P × W → P × W := fun y => (y.1, H y)
  let E : (P × W) ≃L[ℝ] (P × W) := (ContinuousLinearEquiv.refl ℝ P).skewProd A (D.comp (ContinuousLinearMap.inl ℝ P W))
  have hE : (E : P × W →L[ℝ] P × W) = (ContinuousLinearMap.fst ℝ P W).prod D := by
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    change A v.2 + D (v.1, 0) = D v
    have e2 : A v.2 = D (0, v.2) := by
      have := congrArg (fun L : W →L[ℝ] W => L v.2) eA
      exact this.symm
    rw [e2, ← map_add]
    simp
  have cf : ContDiffAt ℝ n f (z.1, w) := contDiffAt_fst.prodMk hH
  have df : HasFDerivAt f (E : P × W →L[ℝ] P × W) (z.1, w) := by rw [hE]; exact hasFDerivAt_fst.prodMk dH
  have fz : f (z.1, w) = z := Prod.ext rfl hg.self_of_nhds.2
  let k := cf.localInverse df n0
  have ck : ContDiffAt ℝ n k z := by have := cf.to_localInverse df n0; rwa [fz] at this
  have kz : k z = (z.1, w) := by
    have := cf.localInverse_apply_image df n0
    rwa [fz] at this
  have hs := cf.hasStrictFDerivAt' df n0
  have right : ∀ᶠ y in 𝓝 z, f (k y) = y := by have := hs.eventually_right_inverse; rwa [fz] at this
  have inV : ∀ᶠ y in 𝓝 z, (k y).2 ∈ V := (continuousAt_snd.comp ck.continuousAt).preimage_mem_nhds (by change V ∈ 𝓝 (k z).2; rw [kz]; exact hV)
  refine (contDiffAt_snd.comp z ck).congr_of_eventuallyEq ?_
  filter_upwards [right, inV, hg, continuousAt_fst.eventually inj] with y h1 h2 h3 h4
  have h1' : ((k y).1, H (k y)) = y := h1
  have a1 : (k y).1 = y.1 := (Prod.ext_iff.mp h1').1
  have a2 : H (k y) = y.2 := (Prod.ext_iff.mp h1').2
  refine h4 h3.1 h2 (h3.2.trans ?_)
  change y.2 = H (y.1, (k y).2)
  rw [← a1]
  exact a2.symm

theorem nativeBoundaryChartHeight_rotate (c θ : ℝ) : nativeBoundaryChartHeight c θ = nativeBoundaryChartHeight c 0 := by
  funext w
  simp only [nativeBoundaryChartHeight, articleAnnulusVerticalParam, articleActualAnnulusChart_rotate, zero_add]


/-- The height of the middle surface over its tangent plane at the centre with parameter `t`, in the coordinates `(δt, δθ)`. -/
def middleHeight (c : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  neckScale c * Real.tanh z.1 * z.2.1 - (annulusRadius c (z.1 + z.2.1) * Real.cos z.2.2 - annulusRadius c z.1) / Real.cosh z.1

theorem middleHeight_contDiff (c : ℝ) : ContDiff ℝ ∞ (middleHeight c) := by
  unfold middleHeight annulusRadius
  have h : ∀ z : ℝ × ℝ × ℝ, Real.cosh z.1 ≠ 0 := fun z => (Real.cosh_pos _).ne'
  have e : (fun z : ℝ × ℝ × ℝ => Real.tanh z.1) = fun z => Real.sinh z.1 / Real.cosh z.1 := funext fun z => Real.tanh_eq_sinh_div_cosh _
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Real.tanh z.1 := by rw [e]; exact contDiff_fst.sinh.div contDiff_fst.cosh h
  exact ((contDiff_const.mul ht).mul (contDiff_fst.comp contDiff_snd)).sub ((((contDiff_const.mul (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).cosh).mul (contDiff_snd.comp contDiff_snd).cos).sub
    (contDiff_const.mul contDiff_fst.cosh)).div contDiff_fst.cosh h)

theorem normalizedCoordinates_joint : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => physicalRadiusNormalizedCoordinates z.1 z.2 := by
  unfold physicalRadiusNormalizedCoordinates
  have h : ∀ z : ℝ × ℝ × ℝ, Real.cosh z.1 ≠ 0 := fun z => (Real.cosh_pos _).ne'
  have e : (fun z : ℝ × ℝ × ℝ => Real.tanh z.1) = fun z => Real.sinh z.1 / Real.cosh z.1 := funext fun z => Real.tanh_eq_sinh_div_cosh _
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Real.tanh z.1 := by rw [e]; exact contDiff_fst.sinh.div contDiff_fst.cosh h
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 := contDiff_snd.comp contDiff_snd
  have hm := h1.cosh.add (ht.mul h1.sinh)
  exact ((ht.mul ((hm.mul h2.cos).sub contDiff_const)).add (h1.div (contDiff_fst.cosh.pow 2) fun z => pow_ne_zero 2 (h z))).prodMk (hm.mul h2.sin)

/-- The middle graph of a full bridge with the centre parameter `t`, as a function of `(t, x)`; `δ` is the radius of the ball in which the point of the surface is taken. -/
def fullMiddle (c δ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := middleHeight c (y.1, invFunOn (physicalRadiusNormalizedCoordinates y.1) (ball 0 δ) ((annulusRadius c y.1)⁻¹ • y.2))

/-- The point of the middle surface over `x`, as an increment of the coordinates at the centre, is smooth jointly in the centre and `x`; it lies in the ball of radius `δ` and solves the equation. -/
theorem exists_middlePoint_contDiffAt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {c δ : ℝ}, 0 < c → c < 1 → 0 < δ → δ ≤ δ₀ →
    (∀ t, InjOn (physicalRadiusNormalizedCoordinates t) (ball 0 δ)) ∧ ∀ y : ℝ × ℝ × ℝ, ‖y.2‖ < δ / 4 * annulusRadius c y.1 →
      ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => invFunOn (physicalRadiusNormalizedCoordinates y.1) (ball 0 δ) ((annulusRadius c y.1)⁻¹ • y.2)) y ∧
      invFunOn (physicalRadiusNormalizedCoordinates y.1) (ball 0 δ) ((annulusRadius c y.1)⁻¹ • y.2) ∈ ball (0 : ℝ × ℝ) δ ∧
      physicalRadiusNormalizedCoordinates y.1 (invFunOn (physicalRadiusNormalizedCoordinates y.1) (ball 0 δ) ((annulusRadius c y.1)⁻¹ • y.2)) = (annulusRadius c y.1)⁻¹ • y.2 := by
  obtain ⟨_, δ₁, _, h₁, surj⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ₂, h₂, near⟩ := normalizedCoordinates_near
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun {c δ} hc hc1 hδ hδ' => ?_⟩
  have mem {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) δ) : ‖x‖ ≤ δ₂ := (mem_ball_zero_iff.mp hx).le.trans (hδ'.trans (min_le_right _ _))
  have inj (t : ℝ) : InjOn (physicalRadiusNormalizedCoordinates t) (ball 0 δ) := fun x hx y hy e => by
    have h := near t x y (mem hx) (mem hy)
    rw [e, sub_self, zero_sub, norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (x - y)]) (norm_nonneg _)))
  refine ⟨inj, fun y hy => ?_⟩
  let H : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => physicalRadiusNormalizedCoordinates z.1 z.2
  let q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => (y.1, (annulusRadius c y.1)⁻¹ • y.2)
  let g : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => invFunOn (physicalRadiusNormalizedCoordinates z.1) (ball 0 δ) z.2
  have cL : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => annulusRadius c y.1 := contDiff_const.mul contDiff_fst.cosh
  have cq : ContDiff ℝ ∞ q := contDiff_fst.prodMk ((cL.inv fun y => (annulusRadius_pos hc hc1 y.1).ne').smul contDiff_snd)
  have small : ‖(q y).2‖ < δ / 4 := by
    change ‖(annulusRadius c y.1)⁻¹ • y.2‖ < δ / 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (annulusRadius_pos hc hc1 y.1)), inv_mul_lt_iff₀ (annulusRadius_pos hc hc1 y.1)]
    linarith
  have gs (z : ℝ × ℝ × ℝ) (hz : ‖z.2‖ < δ / 4) : g z ∈ ball (0 : ℝ × ℝ) δ ∧ H (z.1, g z) = z.2 := by
    have := (surj z.1 δ hδ (hδ'.trans (min_le_left _ _))).1 z.2 (mem_ball_zero_iff.mpr hz)
    exact ⟨this.1, this.2.1⟩
  have ev : ∀ᶠ z in 𝓝 (q y), g z ∈ ball (0 : ℝ × ℝ) δ ∧ H (z.1, g z) = z.2 :=
    ((continuous_snd.norm.continuousAt (x := q y)).eventually (gt_mem_nhds small)).mono gs
  let w := g (q y)
  have hw : w ∈ ball (0 : ℝ × ℝ) δ := (gs _ small).1
  let N := physicalRadiusNormalizedCoordinates y.1
  let D := fderiv ℝ N w
  have hD : HasFDerivAt N D w := ((physicalRadiusNormalizedCoordinates_contDiff y.1).differentiable (by simp) w).hasFDerivAt
  have lip : LipschitzOnWith (1 / 8) (fun x => N x - x) (ball 0 δ) := LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]
    simpa using near y.1 a b (mem ha) (mem hb)
  have bd : ‖D - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 / 8 := by simpa using (hD.sub (hasFDerivAt_id w)).le_of_lipschitzOn (isOpen_ball.mem_nhds hw) lip
  have Di : Function.Injective (D : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := (D - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_of_opNorm_le bd v
    change ‖D v - v‖ ≤ 1 / 8 * ‖v‖ at h
    rw [show D v = 0 from hv, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg v))
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveEndo _ Di).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun x => H ((q y).1, x)) (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w := by
    have : (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = D := ContinuousLinearMap.ext fun _ => rfl
    rw [this]
    exact hD
  have cg : ContDiffAt ℝ ∞ g (q y) := contDiffAt_parametric_inverse (by simp) normalizedCoordinates_joint.contDiffAt hA (isOpen_ball.mem_nhds hw) (Eventually.of_forall fun t => inj t) ev
  exact ⟨cg.comp y cq.contDiffAt, gs _ small⟩

/-- **The middle graph of a full bridge is smooth jointly in the centre and the point.** -/
theorem exists_fullMiddle_contDiffAt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {c δ : ℝ}, 0 < c → c < 1 → 0 < δ → δ ≤ δ₀ →
    (∀ t, InjOn (physicalRadiusNormalizedCoordinates t) (ball 0 δ)) ∧ ∀ y : ℝ × ℝ × ℝ, ‖y.2‖ < δ / 4 * annulusRadius c y.1 → ContDiffAt ℝ ∞ (fullMiddle c δ) y := by
  obtain ⟨δ₀, h₀, H⟩ := exists_middlePoint_contDiffAt
  refine ⟨δ₀, h₀, fun {c δ} hc hc1 hδ hδ' => ⟨(H hc hc1 hδ hδ').1, fun y hy => ?_⟩⟩
  exact (middleHeight_contDiff c).contDiffAt.comp y (contDiffAt_fst.prodMk ((H hc hc1 hδ hδ').2 y hy).1)

section matched
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false

/-- The height of the middle graph over the tangent plane at a full centre is `middleHeight`. -/
theorem height_eq_middleHeight {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (z : ℝ × ℝ) :
    height c p (extChartAt (𝓡∂ 2) p p + increment z) = middleHeight c (p.1, z) := by
  have x0 : extChartAt (𝓡∂ 2) p p 0 = (p.1 : ℝ) - Real.artanh c := rfl
  have e₁ : (extChartAt (𝓡∂ 2) p p + increment z) 0 + Real.artanh c = p.1 + z.1 := by
    change extChartAt (𝓡∂ 2) p p 0 + z.1 + _ = _
    rw [x0]; ring
  have e₂ : (extChartAt (𝓡∂ 2) p p + increment z) 1 = extChartAt (𝓡∂ 2) p p 1 + z.2 := rfl
  have e₃ : extChartAt (𝓡∂ 2) p p 0 + Real.artanh c = p.1 := by rw [x0]; ring
  have e₄ := ext_position hc hc1 p p.1 0
  rw [add_zero, add_zero] at e₄
  unfold height
  rw [reading_position hc hc1, reading_position hc hc1, ext_normal hc hc1 p, e₁, e₂, e₃, ext_position hc hc1 p, e₄]
  have hC := (Real.cosh_pos (p.1 : ℝ)).ne'
  have t2 := Real.sin_sq_add_cos_sq (Real.Angle.toReal p.2)
  simp only [annulusPosition, annulusNormal, annulusCoordinates, annulusHeight, middleHeight, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.cos_add, Real.sin_add]
  field_simp
  linear_combination (-(annulusRadius c (p.1 + z.1) * Real.cos z.2 - annulusRadius c p.1)) * t2

/-- **The middle graph of a full bridge is `fullMiddle`**, whatever graph the pregluing chose. -/
theorem exists_fullMatched_eq : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {u : ℝ} {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData u U V) {τ d α K δ : ℝ} (i : U) {B gap : ℝ × ℝ → ℝ}, 0 < u → u < 1 → 0 < τ → δ ≤ δ₀ →
    16 * articleInitialErrorMatchingRadius τ ≤ δ * annulusRadius u (A.fullPole i).val.1 → fullMatchedData A τ d α K i B gap →
      ∀ x : ℝ × ℝ, ‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ → B x = fullMiddle u δ ((A.fullPole i).val.1, x) := by
  obtain ⟨_, δ₁, _, h₁, surj⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ₂, h₂, smooth⟩ := exists_fullMiddle_contDiffAt
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun {u U V} _ _ A {τ d α K δ} i {B gap} hu hu1 hτ hδ hR hB x hx => ?_⟩
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let R := articleInitialErrorMatchingRadius τ
  have hL : 0 < L := annulusRadius_pos hu hu1 _
  have hR0 : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr hτ)
  have hr0 : 0 < 16 * (R / L) := by positivity
  have hrδ : 16 * (R / L) ≤ δ := by rw [← mul_div_assoc, div_le_iff₀ hL]; exact hR
  have hδ0 : 0 < δ := hr0.trans_le hrδ
  have hy : ‖L⁻¹ • x‖ < 16 * (R / L) / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL]
    have : L * (16 * (R / L) / 4) = 4 * R := by field_simp; norm_num
    rw [this]
    linarith
  have s1 := (surj p.1 _ hr0 (hrδ.trans (hδ.trans (min_le_left _ _)))).1 (L⁻¹ • x) (mem_ball_zero_iff.mpr hy)
  have s2 := (surj p.1 δ hδ0 (hδ.trans (min_le_left _ _))).1 (L⁻¹ • x) (mem_ball_zero_iff.mpr (hy.trans_le (by linarith)))
  have e : invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16 * (R / L))) (L⁻¹ • x) = invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 δ) (L⁻¹ • x) :=
    (smooth hu hu1 hδ0 (hδ.trans (min_le_right _ _))).1 p.1 (ball_subset_ball hrδ s1.1) s2.1 (s1.2.1.trans s2.2.1.symm)
  obtain ⟨-, -, -, -, -, -, -, -, g, -⟩ := hB
  have h := (g x (mem_closedBall_zero_iff.mpr hx)).1
  refine h.trans ((height_eq_middleHeight hu hu1 p _).trans ?_)
  exact congrArg (fun w => middleHeight u (p.1, w)) e
end matched


end Steklov.Realization.Analytic
