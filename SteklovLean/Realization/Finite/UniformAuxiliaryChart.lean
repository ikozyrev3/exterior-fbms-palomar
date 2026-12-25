module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleNormalPieces
public import SteklovLean.Realization.Finite.SmoothOrientedNormal
public import SteklovLean.Realization.Finite.UniformAuxiliaryFlow
public import SteklovLean.Realization.Finite.UniformAuxiliaryImmersion

@[expose] public section

/-!
# Auxiliary normal graphs in a chart, with thresholds from the jet of the chart

The preglued surfaces are sets with `C²` charts. Here the uniform estimate of the auxiliary normal graph is proved in a
chart `Φ`, also on a set with a rim (`chart_graph_differential`). If `|DΦ v| ≥ m|v|` and `|D²Φ| ≤ B`, then the unit normal
`n` satisfies `|Dn v| ≤ (B/m²)|DΦ v|` (`normal_derivative_le`), so the graph of `u` is immersed as soon as
`|u|(1+B/m²) ≤ c` and `|Du v| ≤ c|DΦ v|` (`chart_graph_immersion`), with a universal constant `c`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open BridgeScale
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The auxiliary normal graph of `u` over the parametrized surface `Φ` with unit normal `n`. -/
def auxiliaryChartGraph {E : Type*} (β : Phase × ℝ → Phase) (Φ n : E → ExteriorAmbient) (u : E → ℝ) (y : E) :
    ExteriorAmbient := (β ((Φ y,(Ω (Φ y))⁻¹ • n y),u y)).1

/-- **Differential of an auxiliary normal graph in a chart, with universal constants.** -/
theorem chart_graph_differential : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
      auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      ∀ {Φ n : E → ExteriorAmbient} {u : E → ℝ} {D : Set E} {y : E} {Φ' n' : E →L[ℝ] ExteriorAmbient} {u' : E →L[ℝ] ℝ}
        {K δ : ℝ}, HasFDerivWithinAt Φ Φ' D y → HasFDerivWithinAt n n' D y → HasFDerivWithinAt u u' D y →
        1 ≤ ‖Φ y‖ → ‖n y‖ = 1 → (Φ y,(Ω (Φ y))⁻¹ • n y) ∈ V → 0 ≤ K → 0 ≤ δ → (∀ v, ‖n' v‖ ≤ K*‖Φ' v‖) →
        (∀ v, |u' v| ≤ δ*‖Φ' v‖) → |u y| < η → |u y| ≤ c →
        ∃ G' : E →L[ℝ] ExteriorAmbient, HasFDerivWithinAt (auxiliaryChartGraph β Φ n u) G' D y ∧
          ∀ v, ‖G' v-Φ' v‖ ≤ C*(|u y| * (1+K)+δ)*‖Φ' v‖ := by
  obtain ⟨c,C,hc,hC,flow⟩ := uniform_flow
  obtain ⟨L,hL,deriv⟩ := inverse_multiplier_derivative
  refine ⟨c,C*(4+L)+(3+C*c),hc,by positivity,?_⟩
  intro E _ _ η V β fl smooth Φ n u D y Φ' n' u' K δ dΦ dn du r1 hn hp hK hδ bn bu hη hle
  set t := u y with ht
  set z : Phase := (Φ y,(Ω (Φ y))⁻¹ • n y) with hz
  let g : ExteriorAmbient → ℝ := fun x => (Ω x)⁻¹
  have dg : HasFDerivWithinAt (fun y => g (Φ y)) ((fderiv ℝ g (Φ y)).comp Φ') D y :=
    ((inverse_multiplier_smooth.differentiable (by simp)) (Φ y)).hasFDerivAt.comp_hasFDerivWithinAt y dΦ
  let P : E →L[ℝ] Phase := Φ'.prod (g (Φ y) • n'+((fderiv ℝ g (Φ y)).comp Φ').smulRight (n y))
  have dP : HasFDerivWithinAt (fun y => ((Φ y,(Ω (Φ y))⁻¹ • n y) : Phase)) P D y := dΦ.prodMk (dg.smul dn)
  have tm : t ∈ ball (0 : ℝ) η := by rwa [mem_ball,Real.dist_eq,sub_zero]
  have hβ : HasFDerivAt β (fderiv ℝ β (z,t)) (z,t) :=
    ((smooth.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hp,tm⟩)).differentiableAt (by simp)).hasFDerivAt
  have s₁ : fderiv ℝ (fun q => β (q,t)) z = (fderiv ℝ β (z,t)).comp (ContinuousLinearMap.inl ℝ Phase ℝ) :=
    (hβ.comp z (hasFDerivAt_prodMk_left z t)).fderiv
  have s₂ : fderiv ℝ β (z,t) (0,1) = articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z,t)) :=
    (hβ.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))).unique (fl.2.2.2 z hp t tm).2
  have dG := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).hasFDerivAt.comp_hasFDerivWithinAt y
    (HasFDerivAt.comp_hasFDerivWithinAt y (show HasFDerivAt β _ (z,t) from hβ) (dP.prodMk du))
  refine ⟨_,dG,fun v => ?_⟩
  set a := ‖Φ' v‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have O0 : 0 < g (Φ y) := inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _)
  have O3 : g (Φ y) ≤ 3 := inverse_multiplier_le r1
  have z₂ : ‖z.2‖ ≤ 3 := by
    change ‖g (Φ y) • n y‖ ≤ 3
    rw [norm_smul,hn,mul_one,Real.norm_of_nonneg O0.le]
    exact O3
  obtain ⟨f₁,f₂⟩ := flow fl z hp r1 z₂ t hη hle
  have split : ((fderiv ℝ β (z,t)) (P v,u' v)).1 =
      (fderiv ℝ (fun q => β (q,t)) z (P v)).1+(u' v) • (β (z,t)).2 := by
    have : ((P v,u' v) : Phase × ℝ) = (P v,0)+(u' v) • ((0,1) : Phase × ℝ) := by
      simp
    rw [this,map_add,map_smul,s₂,s₁]
    rfl
  have nw : ‖P v‖ ≤ (1+L+3*K)*a := by
    have w₂ : ‖(P v).2‖ ≤ (L+3*K)*a := by
      change ‖g (Φ y) • n' v+(fderiv ℝ g (Φ y) (Φ' v)) • n y‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,hn,mul_one,Real.norm_of_nonneg O0.le]
      have t₁ := mul_le_mul O3 (bn v) (norm_nonneg _) (by norm_num)
      have t₂ := (ContinuousLinearMap.le_opNorm (fderiv ℝ g (Φ y)) (Φ' v)).trans
        (mul_le_mul_of_nonneg_right (deriv (Φ y)) a0)
      rw [← ha] at t₁
      linarith
    rw [Prod.norm_def]
    refine max_le ?_ (w₂.trans ?_)
    · change a ≤ _
      nlinarith [mul_nonneg hL.le a0,mul_nonneg hK a0]
    · nlinarith
  have b₁ : ‖(fderiv ℝ (fun q => β (q,t)) z (P v)).1-Φ' v‖ ≤ C*|t| * ((1+L+3*K)*a) := by
    have : (fderiv ℝ (fun q => β (q,t)) z (P v)).1-Φ' v =
        ((fderiv ℝ (fun q => β (q,t)) z-ContinuousLinearMap.id ℝ Phase) (P v)).1 := rfl
    rw [this]
    exact (norm_fst_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul f₁ nw (norm_nonneg _) (by positivity)))
  have b₂ : ‖(β (z,t)).2‖ ≤ 3+C*c := by
    have h₁ : ‖(β (z,t)).2-z.2‖ ≤ C*|t| := (norm_snd_le (β (z,t)-z)).trans f₂
    have h₂ := mul_le_mul_of_nonneg_left hle hC.le
    have h₃ := norm_add_le ((β (z,t)).2-z.2) z.2
    rw [sub_add_cancel] at h₃
    linarith
  change ‖((fderiv ℝ β (z,t)) (P v,u' v)).1-Φ' v‖ ≤ _
  rw [split,add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have b₃ := mul_le_mul (bu v) b₂ (norm_nonneg _) (by positivity)
  rw [← ha] at b₃
  have ua := mul_nonneg (mul_nonneg hC.le (abs_nonneg t)) a0
  have uK := mul_nonneg ua hK
  have uL := mul_nonneg uK hL.le
  have dL := mul_nonneg (mul_nonneg (mul_nonneg hC.le (show 0 ≤ 4+L by positivity)) hδ) a0
  have uD : 0 ≤ (3+C*c)*(|t| * (1+K))*a := by positivity
  nlinarith [b₁]

/-- In a surface, a vector orthogonal to the normal is tangent. -/
theorem tangent_of_orthogonal {L : Plane →L[ℝ] ExteriorAmbient} (inj : Injective L) {n : ExteriorAmbient} (hn : ‖n‖ = 1)
    (o : ∀ v, ⟪n,L v⟫ = 0) {w : ExteriorAmbient} (hw : ⟪n,w⟫ = 0) : ∃ v, L v = w := by
  have n0 : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have le : LinearMap.range L.toLinearMap ≤ (ℝ ∙ n)ᗮ := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (o v)
  have d₁ : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj inj]; simp
  have d₂ : Module.finrank ℝ (ℝ ∙ n)ᗮ = 2 := by
    have := (ℝ ∙ n).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton n0,finrank_euclideanSpace_fin] at this
    omega
  have e := Submodule.eq_of_le_of_finrank_eq le (d₁.trans d₂.symm)
  have : w ∈ LinearMap.range L.toLinearMap := e ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
  exact this

/-- **The differential of the unit normal of a chart**, bounded by the jet of the chart. -/
theorem normal_derivative_le {Φ n : Plane → ExteriorAmbient} {y : Plane} {n' : Plane →L[ℝ] ExteriorAmbient} {m B : ℝ}
    (hm : 0 < m) (smooth : ContDiffAt ℝ 2 Φ y) (low : ∀ v, m*‖v‖ ≤ ‖fderiv ℝ Φ y v‖)
    (up : ∀ v w, ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ ≤ B*(‖v‖*‖w‖)) (dn : HasFDerivAt n n' y)
    (unit : ∀ᶠ z in 𝓝 y, ‖n z‖ = 1) (orth : ∀ᶠ z in 𝓝 y, ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0) (v : Plane) :
    ‖n' v‖ ≤ B/m^2*‖fderiv ℝ Φ y v‖ := by
  have inj : Injective (fderiv ℝ Φ y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := low v
    rw [hv,norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v])
  have d2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y :=
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e₁ : ⟪n y,n' v⟫ = 0 := by
    have h := (dn.inner ℝ dn).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ))
      (unit.mono fun z hz => by simp [real_inner_self_eq_norm_sq,hz])
    have := congrArg (fun T : Plane →L[ℝ] ℝ => T v) (h.unique (hasFDerivAt_const (1 : ℝ) y))
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
      ContinuousLinearMap.zero_apply,real_inner_comm (n y) (n' v)] at this
    linarith [real_inner_comm (n y) (n' v)]
  obtain ⟨w,hw⟩ := tangent_of_orthogonal inj unit.self_of_nhds orth.self_of_nhds e₁
  have e₂ : ⟪n' v,fderiv ℝ Φ y w⟫ = -⟪n y,fderiv ℝ (fderiv ℝ Φ) y v w⟫ := by
    have dw : HasFDerivAt (fun z => fderiv ℝ Φ z w) ((ContinuousLinearMap.apply ℝ ExteriorAmbient w).comp
        (fderiv ℝ (fderiv ℝ Φ) y)) y :=
      (ContinuousLinearMap.apply ℝ ExteriorAmbient w).hasFDerivAt.comp y d2
    have h := (dn.inner ℝ dw).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (orth.mono fun z hz => (hz w).symm)
    have := congrArg (fun T : Plane →L[ℝ] ℝ => T v) (h.unique (hasFDerivAt_const (0 : ℝ) y))
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.apply_apply] at this
    linarith
  rw [hw,real_inner_self_eq_norm_sq] at e₂
  have b₁ : ‖n' v‖^2 ≤ B*(‖v‖*‖w‖) := by
    rw [e₂]
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [unit.self_of_nhds,one_mul]
    exact up v w
  have lv := low v
  have lw := low w
  rw [hw] at lw
  rcases (norm_nonneg v).eq_or_lt with v0 | v0
  · have : v = 0 := norm_eq_zero.mp v0.symm
    simp [this]
  have B0 : 0 ≤ B := by
    by_contra hB
    rcases (norm_nonneg w).eq_or_lt with w0 | w0
    · have := up v v
      nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ Φ) y v v),mul_pos v0 v0]
    · nlinarith [mul_pos v0 w0,sq_nonneg ‖n' v‖]
  rcases (norm_nonneg (n' v)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have b₂ : ‖n' v‖*(m^2*‖n' v‖) ≤ ‖n' v‖*(B*‖fderiv ℝ Φ y v‖) := by
    calc ‖n' v‖*(m^2*‖n' v‖) = m^2*‖n' v‖^2 := by ring
      _ ≤ m^2*(B*(‖v‖*‖w‖)) := by gcongr
      _ = B*((m*‖v‖)*(m*‖w‖)) := by ring
      _ ≤ B*(‖fderiv ℝ Φ y v‖*‖n' v‖) := by gcongr
      _ = _ := by ring
  have b₃ := le_of_mul_le_mul_left b₂ h0
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

/-- The normalized cross product is a differentiable unit normal field near a point of an immersed chart. -/
theorem chart_normal {Φ : Plane → ExteriorAmbient} {y : Plane} (smooth : ContDiffAt ℝ 2 Φ y)
    (inj : Injective (fderiv ℝ Φ y)) : ContDiffAt ℝ 1 (fun z => unitCross (fderiv ℝ Φ z)) y ∧
      (∀ᶠ z in 𝓝 y, ‖unitCross (fderiv ℝ Φ z)‖ = 1) ∧ ∀ᶠ z in 𝓝 y, ∀ v, ⟪unitCross (fderiv ℝ Φ z),fderiv ℝ Φ z v⟫ = 0 := by
  have d1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) y := smooth.fderiv_right (by norm_num)
  have c : ContDiffAt ℝ 1 (fun z => crossOf (fderiv ℝ Φ z)) y :=
    (articleAmbientCross_contDiff.of_le (by simp)).contDiffAt.comp y
      ((d1.clm_apply contDiffAt_const).prodMk (d1.clm_apply contDiffAt_const))
  have nz := crossOf_ne_zero inj
  refine ⟨((c.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul c,?_,
    Eventually.of_forall fun z v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v⟩
  filter_upwards [c.continuousAt.eventually_ne nz] with z hz
  have := norm_ne_zero_iff.mpr hz
  simp [unitCross,norm_smul,this]

/-- **Threshold of the immersion property in a chart**, from the jet of the chart. -/
theorem chart_graph_immersion : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ n : Plane → ExteriorAmbient} {u : Plane → ℝ} {D : Set Plane} {y : Plane} {n' : Plane →L[ℝ] ExteriorAmbient}
      {u' : Plane →L[ℝ] ℝ} {m B : ℝ}, 0 < m → 0 ≤ B → ContDiffAt ℝ 2 Φ y → (∀ v, m*‖v‖ ≤ ‖fderiv ℝ Φ y v‖) →
      (∀ v w, ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ ≤ B*(‖v‖*‖w‖)) → HasFDerivAt n n' y → (∀ᶠ z in 𝓝 y, ‖n z‖ = 1) →
      (∀ᶠ z in 𝓝 y, ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0) → HasFDerivWithinAt u u' D y → 1 ≤ ‖Φ y‖ →
      (Φ y,(Ω (Φ y))⁻¹ • n y) ∈ V → (∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) → |u y| < η → |u y| * (1+B/m^2) ≤ c →
      ∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt (auxiliaryChartGraph β Φ n u) G' D y ∧ Injective G' ∧
        ∀ v, ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖ := by
  obtain ⟨c,C,hc,hC,main⟩ := chart_graph_differential
  refine ⟨min c (1/(4*C)),by positivity,?_⟩
  intro η V β fl smooth Φ n u D y n' u' m B hm hB hΦ low up dn unit orth du r1 hp bu hη hle
  have K0 : 0 ≤ B/m^2 := by positivity
  have hu1 : |u y| ≤ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans (hle.trans (min_le_left _ _))
  obtain ⟨G',dG,est⟩ := main fl smooth (hΦ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    dn.hasFDerivWithinAt du r1 unit.self_of_nhds hp K0 (show (0 : ℝ) ≤ min c (1/(4*C)) by positivity)
    (normal_derivative_le hm hΦ low up dn unit orth) bu hη hu1
  have small : C*(|u y| * (1+B/m^2)+min c (1/(4*C))) ≤ 1/2 := by
    have h := hle.trans (min_le_right c (1/(4*C)))
    have h' := min_le_right c (1/(4*C))
    calc C*(|u y| * (1+B/m^2)+min c (1/(4*C))) ≤ C*(1/(4*C)+1/(4*C)) := by gcongr
      _ = 1/2 := by field_simp; norm_num
  have half (v : Plane) : ‖G' v-fderiv ℝ Φ y v‖ ≤ 1/2*‖fderiv ℝ Φ y v‖ :=
    (est v).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  refine ⟨G',dG,?_,half⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := half v
  rw [hv,zero_sub,norm_neg] at h
  have h₁ := low v
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v,norm_nonneg (fderiv ℝ Φ y v)])

end SteklovLean.Realization.Finite.FreeBoundary
