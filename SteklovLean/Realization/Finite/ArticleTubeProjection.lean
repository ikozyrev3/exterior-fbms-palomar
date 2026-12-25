module

public import SteklovLean.Realization.Finite.ArticleExactAuxiliaryNormalTube
public import SteklovLean.Realization.Finite.ArticleProperTube

@[expose] public section

/-! The normal projection of an arbitrary given tubular neighbourhood.  Nothing
is assumed about the surface away from the free boundary condition: no
properness, embeddedness or minimality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.FreeBoundary
open ProperTube
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)

local notation "spray" => articleSectionTwoAuxiliaryAmbientGeodesicSpray


/-- The derivative of a flow in the initial data solves the linearized equation
as long as the flow is defined. -/
theorem linearized_flow {α : SprayFlow} {V : Set Phase} {η : ℝ}
    (o : IsOpen V) (sm : ContDiffOn ℝ ∞ α (V ×ˢ ball (0:ℝ) η))
    (flow : ∀ q ∈ V, ∀ t ∈ ball (0:ℝ) η, (α (q,t)).1 ≠ 0 ∧
      HasDerivAt (fun s => α (q,s)) (spray (α (q,t))) t)
    {q : Phase} (hq : q ∈ V) {t : ℝ} (ht : t ∈ ball (0:ℝ) η) (w : Phase) :
    HasDerivAt (fun s => fderiv ℝ α (q,s) (w,0))
      (fderiv ℝ articleSectionTwoAuxiliaryAmbientGeodesicSpray (α (q,t))
        (fderiv ℝ α (q,t) (w,0))) t := by
  have op := o.prod (isOpen_ball (x := (0:ℝ)) (ε := η))
  have x : (q,t) ∈ V ×ˢ ball (0:ℝ) η := ⟨hq,ht⟩
  have a : ContDiffAt ℝ ∞ α (q,t) := sm.contDiffAt (op.mem_nhds x)
  have d2 : DifferentiableAt ℝ (fderiv ℝ α) (q,t) :=
    (a.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have sym := a.isSymmSndFDerivAt (by simp)
  have line : HasDerivAt (fun s : ℝ => (q,s)) ((0:Phase),(1:ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
  have h1 : HasDerivAt (fun s => fderiv ℝ α (q,s) (w,0))
      (fderiv ℝ (fderiv ℝ α) (q,t) (0,1) (w,0)) t :=
    (ContinuousLinearMap.apply ℝ Phase (w,(0:ℝ))).hasFDerivAt.comp_hasDerivAt t
      (d2.hasFDerivAt.comp_hasDerivAt t line)
  have time (y : Phase × ℝ) (hy : y ∈ V ×ˢ ball (0:ℝ) η) :
      fderiv ℝ α y (0,1) = spray (α y) := by
    have da := (sm.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have l : HasDerivAt (fun s : ℝ => (y.1,s)) ((0:Phase),(1:ℝ)) y.2 :=
      (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
    exact (da.hasFDerivAt.comp_hasDerivAt y.2 l).unique (flow y.1 hy.1 y.2 hy.2).2
  have eq : (fun y => fderiv ℝ α y (0,1)) =ᶠ[𝓝 (q,t)] fun y => spray (α y) := by
    filter_upwards [op.mem_nhds x] with y hy using time y hy
  have ds : DifferentiableAt ℝ articleSectionTwoAuxiliaryAmbientGeodesicSpray (α (q,t)) :=
    (articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
      (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds (flow q hq t ht).1)).differentiableAt
        (by simp)
  have h2 : fderiv ℝ (fderiv ℝ α) (q,t) (w,0) (0,1) =
      fderiv ℝ articleSectionTwoAuxiliaryAmbientGeodesicSpray (α (q,t))
        (fderiv ℝ α (q,t) (w,0)) := by
    have e1 : HasFDerivAt (fun y => fderiv ℝ α y (0,1))
        ((ContinuousLinearMap.apply ℝ Phase ((0:Phase),(1:ℝ))).comp
          (fderiv ℝ (fderiv ℝ α) (q,t))) (q,t) :=
      (ContinuousLinearMap.apply ℝ Phase ((0:Phase),(1:ℝ))).hasFDerivAt.comp _ d2.hasFDerivAt
    have e2 := ds.hasFDerivAt.comp (q,t) (a.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (e1.unique (e2.congr_of_eventuallyEq eq)) (w,0)
  exact h1.congr_deriv ((sym _ _).trans h2)

/-- The radial Jacobi field on the whole existence interval. -/
theorem jacobi_fibre {α : SprayFlow} {V : Set Phase} {η : ℝ} (hη : 0 < η)
    (o : IsOpen V) (sm : ContDiffOn ℝ ∞ α (V ×ˢ ball (0:ℝ) η))
    (zero : ∀ q ∈ V, α (q,0) = q)
    (flow : ∀ q ∈ V, ∀ t ∈ ball (0:ℝ) η, (α (q,t)).1 ≠ 0 ∧
      HasDerivAt (fun s => α (q,s)) (spray (α (q,t))) t)
    {x v : ExteriorAmbient} (hq : (x,v) ∈ V) (unit : ‖x‖ = 1) (tan : inner ℝ x v = 0)
    (k : ℝ) {t : ℝ} (ht : t ∈ ball (0:ℝ) η) :
    (fderiv ℝ α ((x,v),t) ((-x,k•x-v),0)).1 = (k*t-1) • (α ((x,v),t)).1 := by
  let q : Phase := (x,v)
  let γ := fun s => α (q,s)
  let w : Phase := (-x,k•x-v)
  let Q := fun s => fderiv ℝ α (q,s) (w,0)
  let R : ℝ → Phase := fun s => ((k*s-1)•(γ s).1,(k*s-1)•(γ s).2+k•(γ s).1)
  let A := fun s => fderiv ℝ articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ s)
  have g0 : γ 0 = q := zero q hq
  have uq : inner ℝ q.1 q.1 = 1 := by
    change inner ℝ x x = 1
    rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have sph := articleSectionTwoAuxiliaryAmbientGeodesicSpray_preserves_unitSphere
    η V α hη zero flow q hq uq tan
  have op := o.prod (isOpen_ball (x := (0:ℝ)) (ε := η))
  have dQ (s) (hs : s ∈ ball (0:ℝ) η) : HasDerivAt Q (A s (Q s)) s :=
    linearized_flow o sm flow hq hs w
  have dR (s) (hs : s ∈ ball (0:ℝ) η) : HasDerivAt R (A s (R s)) s := by
    obtain ⟨u,p⟩ := sph s hs
    have n : ‖(γ s).1‖ = 1 := by
      have : ‖(γ s).1‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact u
      nlinarith [norm_nonneg (γ s).1]
    have near : articleSectionTwoAuxiliaryAmbientGeodesicSpray =ᶠ[𝓝 (γ s)]
        articleAuxiliaryAmbientGeodesicSpray := by
      have c : ContinuousAt (fun z : Phase => ‖z.1‖) (γ s) := by fun_prop
      filter_upwards [c.eventually_mem (show Ioo (1/2:ℝ) 2 ∈ 𝓝 ‖(γ s).1‖ by
        rw [n]; exact Ioo_mem_nhds (by norm_num) (by norm_num))] with z hz
      exact articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_cylinder_on_open_collar
        z.1 z.2 hz.1 hz.2
    have f := (flow q hq s hs).2
    rw [near.self_of_nhds] at f
    have h := articleAuxiliaryAmbientGeodesicSpray_radialTangent_linearized γ k s f u p
    change HasDerivAt R (fderiv ℝ articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ s) (R s)) s
    rw [near.fderiv_eq]
    exact h
  have e0 : Q 0 = R 0 := by
    have a := (sm.contDiffAt (op.mem_nhds
      (show (q,(0:ℝ)) ∈ V ×ˢ ball (0:ℝ) η from ⟨hq,mem_ball_self hη⟩))).differentiableAt (by simp)
    have l : HasFDerivAt (fun y : Phase => (y,(0:ℝ)))
        (ContinuousLinearMap.inl ℝ Phase ℝ) q := (ContinuousLinearMap.inl ℝ Phase ℝ).hasFDerivAt
    have h := a.hasFDerivAt.comp q l
    have i : (fun y => α (y,(0:ℝ))) =ᶠ[𝓝 q] id := by
      filter_upwards [o.mem_nhds hq] with y hy using zero y hy
    have j := DFunLike.congr_fun (h.unique ((hasFDerivAt_id q).congr_of_eventuallyEq i)) w
    have : Q 0 = w := j
    rw [this]
    simp only [R,g0,mul_zero,zero_sub,neg_smul,one_smul]
    ext1
    · rfl
    · change k•x-v = -v+k•x
      abel
  obtain ⟨r,hr,hrη⟩ := exists_between (show |t| < η by simpa [Real.dist_eq] using ht)
  have r0 : 0 < r := (abs_nonneg t).trans_lt hr
  have sub : Icc (-r) r ⊆ ball (0:ℝ) η := by
    intro s hs
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hs).trans_lt hrη
  have cA : ContinuousOn A (Icc (-r) r) := by
    intro s hs
    have ds := (articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
      (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds
        (flow q hq s (sub hs)).1)).fderiv_right (m := 0) (by simp)
    exact (ds.continuousAt.comp (f := γ)
      (flow q hq s (sub hs)).2.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cA
  have lip : ∀ s ∈ Ioo (-r) r, LipschitzOnWith C.toNNReal (fun y => A s y) univ := by
    intro s hs
    apply ((A s).lipschitzWith.weaken _).lipschitzOnWith
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact (hC s (Ioo_subset_Icc_self hs)).trans (Real.le_coe_toNNReal C)
  have eq := ODE_solution_unique_of_mem_Ioo lip (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,r0⟩)
    (fun s hs => ⟨dQ s (sub (Ioo_subset_Icc_self hs)),mem_univ _⟩)
    (fun s hs => ⟨dR s (sub (Ioo_subset_Icc_self hs)),mem_univ _⟩) e0 (abs_lt.mp hr)
  exact congrArg Prod.fst eq

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


end SteklovLean.Realization.Finite.FreeBoundary
