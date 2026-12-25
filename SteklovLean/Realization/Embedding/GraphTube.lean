module

public import SteklovLean.Realization.Embedding.ChartTube
public import SteklovLean.Realization.Finite.ArticlePregluingGraphPatch
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! The tube condition on a vertical graph, after a chart that is the identity to first order at
the origin. It is used with the identity (full bridges) and with the sphere chart (half bridges).
The constant is linear in the bound of the second derivative of the height. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

/-- The horizontal inclusion. -/
def flatInclusion : ℝ × ℝ →L[ℝ] ExteriorAmbient :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The derivative of a vertical graph whose height has the derivative `l`. -/
def graphDerivative (l : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →L[ℝ] ExteriorAmbient :=
  flatInclusion + l.smulRight (EuclideanSpace.single 2 1)

theorem flatInclusion_lower (w : ℝ × ℝ) : ‖w‖ ≤ ‖flatInclusion w‖ := by
  have h₁ := PiLp.norm_apply_le (flatInclusion w) (0 : Fin 3)
  have h₂ := PiLp.norm_apply_le (flatInclusion w) (1 : Fin 3)
  have e₁ : (flatInclusion w).ofLp 0 = w.1 := by simp [flatInclusion]
  have e₂ : (flatInclusion w).ofLp 1 = w.2 := by simp [flatInclusion]
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact max_le h₁ h₂

theorem flatInclusion_norm : ‖flatInclusion‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  change ‖w.1 • EuclideanSpace.single (0 : Fin 3) (1:ℝ) +
    w.2 • EuclideanSpace.single (1 : Fin 3) (1:ℝ)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,PiLp.norm_single,PiLp.norm_single,norm_one,mul_one,
    mul_one]
  linarith [norm_fst_le w,norm_snd_le w]

theorem graphDerivative_sub (l l' : ℝ × ℝ →L[ℝ] ℝ) :
    ‖graphDerivative l-graphDerivative l'‖ ≤ ‖l-l'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have e : (graphDerivative l-graphDerivative l') w =
      ((l-l') w) • EuclideanSpace.single (2 : Fin 3) (1:ℝ) := by
    change (flatInclusion w+l w • EuclideanSpace.single (2 : Fin 3) (1:ℝ))-
      (flatInclusion w+l' w • EuclideanSpace.single (2 : Fin 3) (1:ℝ)) =
        (l w-l' w) • EuclideanSpace.single (2 : Fin 3) (1:ℝ)
    module
  rw [e,norm_smul,PiLp.norm_single,norm_one,mul_one]
  exact (l-l').le_opNorm w

theorem graph_hasFDerivWithinAt {h : ℝ × ℝ → ℝ} {l : ℝ × ℝ →L[ℝ] ℝ} {S : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (H : HasFDerivWithinAt h l S x) :
    HasFDerivWithinAt (articlePregluingVerticalGraphPoint h) (graphDerivative l) S x := by
  have h₁ := flatInclusion.hasFDerivWithinAt (s := S) (x := x)
  have h₂ := H.smul_const (EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  exact h₁.add h₂

/-- **The tube condition on a graph.** `Ψ` is the identity to first order at the origin. -/
theorem graph_tube {Ψ : ExteriorAmbient → ExteriorAmbient} (hΨ : ContDiffAt ℝ 2 Ψ 0)
    (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ ExteriorAmbient) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {S : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ}
      {l : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {Λ : ℝ}, Convex ℝ S → 0 ≤ Λ →
      (∀ x ∈ S, HasFDerivWithinAt h (l x) S x) → (∀ x ∈ S, ‖l x‖ ≤ ε) →
      (∀ x ∈ S, ∀ y ∈ S, ‖l x-l y‖ ≤ Λ*‖x-y‖) →
      (∀ x ∈ S, ‖articlePregluingVerticalGraphPoint h x‖ < ε) →
      let G := articlePregluingVerticalGraphPoint h
      let D := fun x => (fderiv ℝ Ψ (G x)).comp (graphDerivative (l x))
      (∀ x ∈ S, HasFDerivWithinAt (Ψ ∘ G) (D x) S x) ∧
      ∀ x ∈ S, ∀ y ∈ S, 1/2*‖x-y‖ ≤ ‖Ψ (G x)-Ψ (G y)‖ ∧
        tubeCondition (C*(1+Λ)) (Ψ (G x)) (Ψ (G y)) (unitCross (D x)) (unitCross (D y)) := by
  obtain ⟨K,t,ht,hK⟩ := (hΨ.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have dif : ∀ᶠ X in 𝓝 (0:ExteriorAmbient), DifferentiableAt ℝ Ψ X :=
    (hΨ.eventually (by simp)).mono fun X h => h.differentiableAt (by simp)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht dif)
  have K0 : (0:ℝ) ≤ K := K.2
  let ε := min r (1/(6*(K:ℝ)+2))
  have hε : 0 < ε := by positivity
  have εr : ε ≤ r := min_le_left _ _
  have εK : ε*(6*(K:ℝ)+2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ε1 : ε ≤ 1 := by nlinarith [mul_nonneg hε.le K0]
  refine ⟨ε,196*(9*(K:ℝ)+2),hε,by positivity,?_⟩
  intro S h l Λ hS hΛ hd hl lip small G D
  have mem (x : ℝ × ℝ) (hx : x ∈ S) : G x ∈ ball (0:ExteriorAmbient) r := by
    rw [mem_ball_zero_iff]; exact (small x hx).trans_le εr
  have dG (x : ℝ × ℝ) (hx : x ∈ S) := graph_hasFDerivWithinAt (hd x hx)
  have nJ (x : ℝ × ℝ) (hx : x ∈ S) : ‖graphDerivative (l x)-flatInclusion‖ ≤ ε := by
    have h₁ := graphDerivative_sub (l x) 0
    have h₂ : graphDerivative 0 = flatInclusion := by
      refine ContinuousLinearMap.ext fun w => ?_
      change flatInclusion w+(0:ℝ) • EuclideanSpace.single (2 : Fin 3) (1:ℝ) = _
      rw [zero_smul,add_zero]
    rw [h₂,sub_zero] at h₁
    exact h₁.trans (hl x hx)
  have nG (x : ℝ × ℝ) (hx : x ∈ S) : ‖graphDerivative (l x)‖ ≤ 3 := by
    have h₁ := norm_add_le (graphDerivative (l x)-flatInclusion) flatInclusion
    rw [sub_add_cancel] at h₁
    linarith [nJ x hx,flatInclusion_norm]
  have lG (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) : ‖G x-G y‖ ≤ 3*‖x-y‖ :=
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le dG nG hy hx
  have lΨ (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      ‖fderiv ℝ Ψ (G x)-fderiv ℝ Ψ (G y)‖ ≤ K*(3*‖x-y‖) := by
    have h₁ := hK.dist_le_mul _ (sub (mem x hx)).1 _ (sub (mem y hy)).1
    rw [dist_eq_norm,dist_eq_norm] at h₁
    exact h₁.trans (by gcongr; exact lG x hx y hy)
  have nΨ (x : ℝ × ℝ) (hx : x ∈ S) :
      ‖fderiv ℝ Ψ (G x)-ContinuousLinearMap.id ℝ ExteriorAmbient‖ ≤ K*ε := by
    have h₁ := hK.dist_le_mul _ (sub (mem x hx)).1 _ (sub (mem_ball_self hr)).1
    rw [dist_eq_norm,dist_eq_norm,sub_zero,hid] at h₁
    exact h₁.trans (by gcongr; exact (small x hx).le)
  have bΨ (x : ℝ × ℝ) (hx : x ∈ S) : ‖fderiv ℝ Ψ (G x)‖ ≤ 2 := by
    have h₁ := norm_add_le (fderiv ℝ Ψ (G x)-ContinuousLinearMap.id ℝ ExteriorAmbient)
      (ContinuousLinearMap.id ℝ ExteriorAmbient)
    rw [sub_add_cancel] at h₁
    have h₂ : ‖ContinuousLinearMap.id ℝ ExteriorAmbient‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [nΨ x hx]
  have dΦ (x : ℝ × ℝ) (hx : x ∈ S) : HasFDerivWithinAt (Ψ ∘ G) (D x) S x :=
    ((sub (mem x hx)).2 : DifferentiableAt ℝ Ψ (G x)).hasFDerivAt.comp_hasFDerivWithinAt x (dG x hx)
  refine ⟨dΦ,?_⟩
  have key := patch_condition hS (Φ := Ψ ∘ G) (D := D) (A := flatInclusion) (m := 1/2) (L := 6)
    (Λ := 9*(K:ℝ)+2*Λ) (by norm_num) (by positivity)
    (fun w => by rw [mul_one_div_cancel two_ne_zero,one_mul]; exact flatInclusion_lower w) dΦ
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy => ?_)
  · intro x hx y hy
    obtain ⟨k₁,k₂⟩ := key x hx y hy
    refine ⟨k₁,k₂.mono ?_⟩
    have e : (9*(K:ℝ)+2*Λ)/(1/2)^2+4*6*(9*(K:ℝ)+2*Λ)/(1/2)^3 = 196*(9*(K:ℝ)+2*Λ) := by ring
    have KΛ := mul_nonneg K0 hΛ
    rw [e]
    linarith
  · have e : D x-flatInclusion =
        (fderiv ℝ Ψ (G x)-ContinuousLinearMap.id ℝ ExteriorAmbient).comp (graphDerivative (l x))+
          (graphDerivative (l x)-flatInclusion) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change fderiv ℝ Ψ (G x) (graphDerivative (l x) w)-flatInclusion w =
        (fderiv ℝ Ψ (G x) (graphDerivative (l x) w)-graphDerivative (l x) w)+
          (graphDerivative (l x) w-flatInclusion w)
      abel
    rw [e]
    have i₁ := (ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ Ψ (G x)-ContinuousLinearMap.id ℝ ExteriorAmbient) (graphDerivative (l x))).trans
      (mul_le_mul (nΨ x hx) (nG x hx) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add i₁ (nJ x hx)).trans ?_)
    nlinarith
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (2:ℝ)*3 := mul_le_mul (bΨ x hx) (nG x hx) (norm_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  · have e : D x-D y =
        (fderiv ℝ Ψ (G x)-fderiv ℝ Ψ (G y)).comp (graphDerivative (l x))+
          (fderiv ℝ Ψ (G y)).comp (graphDerivative (l x)-graphDerivative (l y)) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change fderiv ℝ Ψ (G x) (graphDerivative (l x) w)-fderiv ℝ Ψ (G y) (graphDerivative (l y) w) =
        (fderiv ℝ Ψ (G x) (graphDerivative (l x) w)-fderiv ℝ Ψ (G y) (graphDerivative (l x) w))+
          fderiv ℝ Ψ (G y) (graphDerivative (l x) w-graphDerivative (l y) w)
      rw [map_sub]
      abel
    rw [e]
    have i₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Ψ (G x)-fderiv ℝ Ψ (G y))
      (graphDerivative (l x))).trans
      (mul_le_mul (lΨ x hx y hy) (nG x hx) (norm_nonneg _) (by positivity))
    have i₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Ψ (G y))
      (graphDerivative (l x)-graphDerivative (l y))).trans
      (mul_le_mul (bΨ y hy) ((graphDerivative_sub _ _).trans (lip x hx y hy)) (norm_nonneg _)
        (by norm_num))
    refine (norm_add_le _ _).trans ?_
    linarith

/-- The sphere chart is smooth at the origin with the identity as derivative. -/
theorem sphereChart_first_order : ContDiffAt ℝ 2 sphereChart 0 ∧
    fderiv ℝ sphereChart 0 = ContinuousLinearMap.id ℝ ExteriorAmbient := by
  have d0 : sphereChartDenom 0 = 1 := by simp [sphereChartDenom]
  have n0 : sphereChartNumerator 0 = 0 := by simp [sphereChartNumerator]
  have sq : ContDiff ℝ ∞ (fun Y : ExteriorAmbient => ‖Y‖^2) := contDiff_norm_sq ℝ
  have cD : ContDiff ℝ ∞ sphereChartDenom :=
    (contDiff_const.sub sphereChartFirstCoordinateCLM.contDiff).add (sq.div_const 4)
  have cN : ContDiff ℝ ∞ sphereChartNumerator :=
    contDiff_id.sub ((sq.div_const 2).smul contDiff_const)
  have dN : HasFDerivAt sphereChartNumerator (ContinuousLinearMap.id ℝ ExteriorAmbient) 0 := by
    have h₁ : HasFDerivAt (fun Y : ExteriorAmbient => ‖Y‖^2)
        (2 • innerSL ℝ (0 : ExteriorAmbient)) 0 := (hasStrictFDerivAt_norm_sq _).hasFDerivAt
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) (0:ExteriorAmbient)).sub
      ((h₁.mul_const (1/2)).smul_const sphereChartXAxis)
    refine (h₂.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun Y => ?_)
    · ext w; simp
    · simp only [sphereChartNumerator,Pi.sub_apply,id]
      congr 2
      ring
  have hD : HasFDerivAt sphereChartDenom (fderiv ℝ sphereChartDenom 0) 0 :=
    ((cD.differentiable (by simp)) 0).hasFDerivAt
  constructor
  · exact (contDiffAt_const.add ((cD.contDiffAt.inv (by rw [d0]; norm_num)).smul
      cN.contDiffAt)).of_le (by simp)
  · have hi := (hasDerivAt_inv (by rw [d0]; norm_num :
      sphereChartDenom 0 ≠ 0)).comp_hasFDerivAt (0:ExteriorAmbient) hD
    have h := (hi.smul dN).const_add sphereChartXAxis
    refine (h.congr_fderiv ?_).fderiv
    ext w
    simp [d0,n0]

end SteklovLean.Realization.Embedding
