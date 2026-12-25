module

public import SteklovLean.Realization.Analytic.ParametricInverse
public import SteklovLean.Realization.Finite.ArticleUniformGraphFamily

@[expose] public section

/-! **lem:continuity: a graph over a smooth family of surfaces is a smooth function of the parameters.** `S (π, x)` is a family of surfaces in `E × ℝ` whose horizontal part is close to the identity for `π` near a compact set. The graph
of `S (π, ·)` over a small ball is unique and is smooth jointly in `π` and the point. It applies to the middle graphs of the half bridges of the stacking. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The point of the ball of radius `κ` over which the surface `S (π, ·)` lies above `y`. -/
def graphPoint (S : P × E → E × ℝ) (κ : ℝ) (z : P × E) : E := invFunOn (fun x => (S (z.1, x)).1) (ball 0 κ) z.2

/-- The height of the surface `S (π, ·)` above `y`. -/
def jointGraph (S : P × E → E × ℝ) (κ : ℝ) (z : P × E) : ℝ := (S (z.1, graphPoint S κ z)).2

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- Near a compact set of parameters the horizontal part is close to the identity on one ball. -/
theorem near_identity_family {S : P × E → E × ℝ} {K : Set P} (hK : IsCompact K) (hS : ∀ π ∈ K, ∀ᶠ z in 𝓝 (π, (0 : E)), ContDiffAt ℝ ∞ S z)
    (hd : ∀ π ∈ K, HasFDerivAt (fun x => (S (π, x)).1) (ContinuousLinearMap.id ℝ E) 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ π ∈ thickening κ K, (∀ x ∈ ball (0 : E) κ, ContDiffAt ℝ ∞ S (π, x)) ∧
      LipschitzOnWith (1 / 8) (fun x => (S (π, x)).1 - x) (ball 0 κ) := by
  let g : P × E → E := fun z => (S z).1 - z.2
  let R : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let O : Set (P × E) := interior {z | ContDiffAt ℝ ∞ S z ∧ ‖(fderiv ℝ g z).comp R‖ < 1 / 8}
  have cg {z : P × E} (h : ContDiffAt ℝ ∞ S z) : ContDiffAt ℝ ∞ g z := h.fst.sub contDiffAt_snd
  have sub : (fun π => (π, (0 : E))) '' K ⊆ O := by
    rintro _ ⟨π, hπ, rfl⟩
    refine mem_interior_iff_mem_nhds.mpr ?_
    have c := cg (hS π hπ).self_of_nhds
    have e : (fderiv ℝ g (π, 0)).comp R = 0 := by
      have h1 := (c.differentiableAt (by simp)).hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right π (0 : E))
      have h2 := (hd π hπ).sub (hasFDerivAt_id (0 : E))
      rw [sub_self] at h2
      exact h1.unique h2
    have c' : ContinuousAt (fun z => ‖(fderiv ℝ g z).comp R‖) (π, 0) := by
      have h := (c.fderiv_right (m := 0) (by simp)).continuousAt
      exact (h.clm_comp continuousAt_const).norm
    have h0 : ‖(fderiv ℝ g (π, 0)).comp R‖ < 1 / 8 := by rw [e, norm_zero]; norm_num
    exact (hS π hπ).and (c'.eventually_lt_const h0)
  obtain ⟨κ, hκ, th⟩ := (hK.image (by fun_prop)).exists_thickening_subset_open isOpen_interior sub
  refine ⟨κ, hκ, fun π hπ => ?_⟩
  have mem (x : E) (hx : x ∈ ball (0 : E) κ) : ContDiffAt ℝ ∞ S (π, x) ∧ ‖(fderiv ℝ g (π, x)).comp R‖ < 1 / 8 := by
    obtain ⟨π₀, h₀, hd₀⟩ := mem_thickening_iff.mp hπ
    have h : ((π, x) : P × E) ∈ O := th (mem_thickening_iff.mpr ⟨(π₀, 0), ⟨π₀, h₀, rfl⟩, max_lt hd₀ hx⟩)
    exact interior_subset (s := {z | ContDiffAt ℝ ∞ S z ∧ ‖(fderiv ℝ g z).comp R‖ < 1 / 8}) h
  refine ⟨fun x hx => (mem x hx).1, ?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℝ) (f' := fun x => (fderiv ℝ g (π, x)).comp R) (fun x hx => ?_) (fun x hx => ?_) (convex_ball _ _)
  · exact (((cg (mem x hx).1).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right π x)).hasFDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (mem x hx).2.le.trans (by norm_num)

/-- **The graph over the family is unique and smooth jointly in the parameter and the point.** -/
theorem exists_jointGraph {S : P × E → E × ℝ} {K : Set P} (hK : IsCompact K) (hS : ∀ π ∈ K, ∀ᶠ z in 𝓝 (π, (0 : E)), ContDiffAt ℝ ∞ S z) (h0 : ∀ π ∈ K, (S (π, 0)).1 = 0)
    (hd : ∀ π ∈ K, HasFDerivAt (fun x => (S (π, x)).1) (ContinuousLinearMap.id ℝ E) 0) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ π ∈ thickening r K, (∀ y ∈ ball (0 : E) r, ContDiffAt ℝ ∞ (jointGraph S κ) (π, y)) ∧
      ∀ (X : E → E) (B : E → ℝ) (y : E), ‖X y‖ < κ → S (π, X y) = (y, B y) → B y = jointGraph S κ (π, y) := by
  obtain ⟨κ, hκ, near⟩ := near_identity_family hK hS hd
  obtain ⟨ε, C, hε, -, fam⟩ := uniform_graph_family hK (fun π hπ => (hS π hπ).self_of_nhds) h0 hd 1 hκ
  have sub : thickening (min κ ε) K ⊆ thickening κ K := thickening_mono (min_le_left _ _) K
  have sub' : thickening (min κ ε) K ⊆ thickening ε K := thickening_mono (min_le_right _ _) K
  have low {π : P} (hπ : π ∈ thickening κ K) {a b : E} (ha : a ∈ ball (0 : E) κ) (hb : b ∈ ball (0 : E) κ) : ‖((S (π, a)).1 - a) - ((S (π, b)).1 - b)‖ ≤ 1 / 8 * ‖a - b‖ := by
    simpa [dist_eq_norm] using (near π hπ).2.dist_le_mul a ha b hb
  have inj {π : P} (hπ : π ∈ thickening κ K) : InjOn (fun x => (S (π, x)).1) (ball 0 κ) := fun a ha b hb e => by
    have h := low hπ ha hb
    rw [show (S (π, a)).1 = (S (π, b)).1 from e, sub_sub_sub_cancel_left, norm_sub_rev] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (a - b)]) (norm_nonneg _)))
  have spec (z : P × E) (h1 : z.1 ∈ thickening (min κ ε) K) (h2 : z.2 ∈ ball (0 : E) (min κ ε)) : graphPoint S κ z ∈ ball (0 : E) κ ∧ (S (z.1, graphPoint S κ z)).1 = z.2 := by
    obtain ⟨X, G, g⟩ := fam z.1 (sub' h1)
    have hy := ball_subset_ball (min_le_right κ ε) h2
    have ex : ∃ a ∈ ball (0 : E) κ, (S (z.1, a)).1 = z.2 := ⟨X z.2, mem_ball_zero_iff.mpr (g.base _ hy), by rw [g.graph _ hy]⟩
    exact ⟨invFunOn_mem ex, invFunOn_eq ex⟩
  refine ⟨κ, min κ ε, hκ, lt_min hκ hε, fun π hπ => ⟨fun y hy => ?_, fun X B y hX e => ?_⟩⟩
  · obtain ⟨hw, -⟩ := spec (π, y) hπ hy
    set w := graphPoint S κ (π, y) with ew
    have cS := (near π (sub hπ)).1 w hw
    let N : E → E := fun x => (S (π, x)).1
    have cN : ContDiffAt ℝ ∞ N w := ContDiffAt.comp (g := fun z : P × E => (S z).1) w cS.fst (contDiffAt_const.prodMk contDiffAt_id)
    let D := fderiv ℝ N w
    have hD : HasFDerivAt N D w := (cN.differentiableAt (by simp)).hasFDerivAt
    have bd : ‖D - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 8 := by simpa using (hD.sub (hasFDerivAt_id w)).le_of_lipschitzOn (isOpen_ball.mem_nhds hw) (near π (sub hπ)).2
    have Di : Function.Injective (D : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).mpr fun v hv => by
      have h := (D - ContinuousLinearMap.id ℝ E).le_of_opNorm_le bd v
      change ‖D v - v‖ ≤ 1 / 8 * ‖v‖ at h
      rw [show D v = 0 from hv, zero_sub, norm_neg] at h
      exact norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg v))
    let A : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo _ Di).toContinuousLinearEquiv
    have hA : HasFDerivAt (fun x => (S (π, x)).1) (A : E →L[ℝ] E) w := by
      have : (A : E →L[ℝ] E) = D := ContinuousLinearMap.ext fun _ => rfl
      rw [this]
      exact hD
    have nb : thickening (min κ ε) K ∈ 𝓝 π := isOpen_thickening.mem_nhds hπ
    have cg : ContDiffAt ℝ ∞ (graphPoint S κ) (π, y) := contDiffAt_parametric_inverse (H := fun z : P × E => (S z).1) (by simp) cS.fst hA (isOpen_ball.mem_nhds hw)
      (mem_of_superset nb fun p hp => inj (sub hp)) (mem_of_superset (prod_mem_nhds nb (isOpen_ball.mem_nhds hy)) fun z hz => spec z hz.1 hz.2)
    exact (ContDiffAt.comp (g := S) (f := fun z : P × E => (z.1, graphPoint S κ z)) (π, y) cS (contDiffAt_fst.prodMk cg)).snd
  · have ex : ∃ a ∈ ball (0 : E) κ, (S (π, a)).1 = y := ⟨X y, mem_ball_zero_iff.mpr hX, by rw [e]⟩
    have h : graphPoint S κ (π, y) = X y := inj (sub hπ) (invFunOn_mem ex) (mem_ball_zero_iff.mpr hX) ((invFunOn_eq ex).trans (congrArg Prod.fst e).symm)
    unfold jointGraph
    rw [h, e]


end Steklov.Realization.Analytic
