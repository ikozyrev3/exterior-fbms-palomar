module

public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BoundaryCubicJointHessian
public import SteklovLean.Realization.Finite.BoundaryDampedLogScaledJets
public import SteklovLean.Realization.Finite.BridgeScaledLogSpatialJets
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The bounded directional part of the actual square-series gradient. -/
def dampedScaledGradient (r : ℝ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (Complex.log (dampedScaledPhase r x)).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Complex.log (dampedScaledPhase r x)).im • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- One constant bounds every spatial derivative through order n of the
normalized gradient, uniformly over the entire closed half-annulus. -/
theorem dampedScaledGradient_uniform_spatial_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 ≤ x.1 →
      ContDiffAt ℝ ∞ (fun y => dampedScaledGradient r y) x ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => dampedScaledGradient r y) x‖ ≤ B := by
  obtain ⟨δ,hδ,hslit⟩ := dampedScaledPhase_uniform_slitPlane
  let E := ℝ × ℝ
  let Z := E × ℝ
  let F : Z → (E →L[ℝ] ℝ) := fun p => dampedScaledGradient p.2 p.1
  let X : Set E := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∧ 0 ≤ x.1}
  let K : Set Z := X ×ˢ Icc (-δ) δ
  have hX : IsCompact X := by
    have he : X = ({x | (1/2:ℝ) ≤ ‖x‖} ∩ {x | 0 ≤ x.1}) ∩ closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right,and_assoc,and_left_comm,and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const continuous_fst))
  have hK : IsCompact K := hX.prod isCompact_Icc
  have hF (p : Z) (hp : p ∈ K) : ContDiffAt ℝ ∞ F p := by
    have hs := hslit p.2 (abs_le.mpr hp.2) p.1 hp.1.1 hp.1.2.1 hp.1.2.2
    have hh : ContDiffAt ℝ ∞ (fun z : ℝ × E => Complex.log (dampedScaledPhase z.1 z.2)) (p.2,p.1) := by
      have hc := ContDiffAt.comp (f := fun z : ℝ × E => dampedScaledPhase z.1 z.2)
        (p.2,p.1) ((Complex.contDiffAt_log hs : ContDiffAt ℂ ∞ Complex.log _).restrict_scalars ℝ)
        dampedScaledPhase_contDiff.contDiffAt
      simpa only [Function.comp_def] using hc
    have hmap : ContDiffAt ℝ ∞ (fun z : Z => (z.2,z.1)) p := by fun_prop
    have hlog : ContDiffAt ℝ ∞ (fun z : Z => Complex.log (dampedScaledPhase z.2 z.1)) p := by
      simpa only [Function.comp_def] using ContDiffAt.comp (f := fun z : Z => (z.2,z.1)) p hh hmap
    have hre : ContDiffAt ℝ ∞ (fun z : Z => (Complex.log (dampedScaledPhase z.2 z.1)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p hlog
    have him : ContDiffAt ℝ ∞ (fun z : Z => (Complex.log (dampedScaledPhase z.2 z.1)).im) p :=
      Complex.imCLM.contDiff.contDiffAt.comp p hlog
    change ContDiffAt ℝ ∞ (fun z : Z =>
      (Complex.log (dampedScaledPhase z.2 z.1)).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Complex.log (dampedScaledPhase z.2 z.1)).im • ContinuousLinearMap.snd ℝ ℝ ℝ) p
    exact (hre.smul contDiffAt_const).add (him.smul contDiffAt_const)
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hF n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro r hr x hxl hxu hside
  have hp : (x,r) ∈ K := ⟨⟨hxl,hxu,hside⟩,abs_le.mp hr⟩
  have hslice : ContDiffAt ℝ ∞ (fun y => dampedScaledGradient r y) x := by
    have hm : ContDiffAt ℝ ∞ (fun y : E => (y,r)) x := by fun_prop
    exact (hF _ hp).comp x hm
  refine ⟨hslice,?_⟩
  intro j hj
  have he := BridgeScale.scaledLog_spatialSlice_iteratedFDeriv F x r j (hF _ hp)
  have hprod : (∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ E ℝ‖) ≤ (1:ℝ) := by
    apply Finset.prod_le_one₀
    · intro i hi; exact norm_nonneg _
    · intro i hi; exact ContinuousLinearMap.norm_inl_le_one ℝ E ℝ
  rw [he]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j F (x,r)‖*∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ E ℝ‖ :=
      (iteratedFDeriv ℝ j F (x,r)).norm_compContinuousLinearMap_le _
    _ ≤ ‖iteratedFDeriv ℝ j F (x,r)‖ := mul_le_of_le_one_right (norm_nonneg _) hprod
    _ ≤ B := hbound _ hp j hj


/-- Every positive spatial derivative of the genuinely scaled square-series
gradient is uniformly bounded on the open side up to the boundary. -/
theorem boundaryDampedSquareSeries_scaled_gradient_higher_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j
        (fun y : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2) (r • y)) x‖ ≤ B := by
  obtain ⟨δ₁,B,hδ₁,hB,hjets⟩ := dampedScaledGradient_uniform_spatial_jets n
  obtain ⟨δ₂,hδ₂,hslit⟩ := dampedScaledPhase_uniform_slitPlane
  refine ⟨min δ₁ δ₂,B,lt_min hδ₁ hδ₂,hB,?_⟩
  intro r hr hrδ x hxl hxu hx j hj0 hj
  have hr₁ : |r| ≤ δ₁ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_left δ₁ δ₂)
  have hr₂ : |r| ≤ δ₂ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_right δ₁ δ₂)
  have hS := hjets r hr₁ x hxl hxu hx.le
  have hp := hslit r hr₂ x hxl hxu hx.le
  have hphase : ContinuousAt (fun y : ℝ × ℝ => dampedScaledPhase r y) x := by
    have hf : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => dampedScaledPhase p.1 p.2) (r,x) :=
      dampedScaledPhase_contDiff.continuous.continuousAt
    have hm : ContinuousAt (fun y : ℝ × ℝ => (r,y)) x := continuousAt_const.prodMk continuousAt_id
    exact hf.comp hm
  have hslitn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, dampedScaledPhase r y ∈ Complex.slitPlane :=
    hphase.eventually (Complex.isOpen_slitPlane.mem_nhds hp)
  let S : ℝ × ℝ → ℝ := fun q => boundaryDampedSquareSeries q.1 q.2
  let A : (ℝ × ℝ) →L[ℝ] ℝ := Real.log r • ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : (fun y : ℝ × ℝ => fderiv ℝ S (r • y)) =ᶠ[𝓝 x]
      (fun y => A+dampedScaledGradient r y) := by
    filter_upwards [hslitn,(isOpen_lt continuous_const continuous_fst).mem_nhds hx] with y hy hs
    have hlog : Complex.log (dampedComplexPhase (r • y)) =
        (Real.log r : ℂ)+Complex.log (dampedScaledPhase r y) := by
      rw [dampedScaledPhase_exact,Complex.log_ofReal_mul hr (Complex.slitPlane_ne_zero hy)]
    have hreal := congrArg Complex.re hlog
    have himag := congrArg Complex.im hlog
    have hrad : dampedLogKernel (r*y.1) (r*y.2) =
        Real.log r+(Complex.log (dampedScaledPhase r y)).re := by
      simpa [dampedLogKernel,dampedComplexPhase,Complex.log_re] using hreal
    have hang : Complex.arg (1-(Real.exp (-(r*y.1)):ℂ)*Complex.exp (((r*y.2:ℝ):ℂ)*Complex.I)) =
        (Complex.log (dampedScaledPhase r y)).im := by
      simpa [dampedComplexPhase,Complex.log_im] using himag
    have hh := (boundaryDampedSquareSeries_joint_hasFDerivAt (h := r*y.1) (φ := r*y.2) (mul_pos hr hs)).fderiv
    rw [hrad,hang] at hh
    have hpoint : (r • y : ℝ × ℝ) = (r*y.1,r*y.2) := by ext <;> rfl
    rw [hpoint]
    change fderiv ℝ S (r*y.1,r*y.2) = _
    rw [hh]
    simp only [A,dampedScaledGradient,add_smul,add_assoc]
  have heq := (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hadd := iteratedFDeriv_add_apply (i := j)
    (f := fun _ : ℝ × ℝ => A) (g := fun y => dampedScaledGradient r y)
    contDiffAt_const (hS.1.of_le (by simp))
  have hconst := congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ × ℝ) (n := j) (by omega) A) x
  change iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => A) x = 0 at hconst
  have hrewrite : iteratedFDeriv ℝ j (fun y : ℝ × ℝ => A+dampedScaledGradient r y) x =
      iteratedFDeriv ℝ j (fun y => dampedScaledGradient r y) x := by
    change iteratedFDeriv ℝ j ((fun _ : ℝ × ℝ => A)+(fun y => dampedScaledGradient r y)) x = _
    rw [hadd,hconst,zero_add]
  rw [heq,hrewrite]
  exact hS.2 j hj


/-- Weighted bounds for the genuine higher derivatives of the original
inverse-square series: the derivative of order j+1 has the expected
r^(-j) growth, uniformly to the boundary of the half-annulus. -/
theorem boundaryDampedSquareSeries_weighted_higher_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      r^j*‖iteratedFDeriv ℝ (j+1)
        (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2) (r • x)‖ ≤ B := by
  obtain ⟨δ,B,hδ,hB,hbound⟩ := boundaryDampedSquareSeries_scaled_gradient_higher_jets n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro r hr hrδ x hxl hxu hx j hj0 hj
  have hh := hbound r hr hrδ x hxl hxu hx j hj0 hj
  have hdil := ScaledHolder.norm_iteratedFDerivWithin_dilation (Set.univ : Set (ℝ × ℝ))
    uniqueDiffOn_univ (fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)) hr j
      (x := x) (Set.mem_univ _)
  simp only [preimage_univ,iteratedFDerivWithin_univ,norm_iteratedFDeriv_fderiv] at hdil
  rw [← hdil]
  exact hh


/-- Intrinsic inverse-distance bounds for all higher jets of the actual
boundary square series on the open side, uniformly up to the edge. -/
theorem boundaryDampedSquareSeries_native_higher_jets_bound (n : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 1 ≤ B ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ ε →
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        ‖q‖^j*‖iteratedFDeriv ℝ (j+1)
          (fun z : ℝ × ℝ => boundaryDampedSquareSeries z.1 z.2) q‖ ≤ B := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedSquareSeries_weighted_higher_jets n
  refine ⟨ε,B,hε,hB,?_⟩
  intro q hq hqε j hj0 hj
  have hqne : q ≠ 0 := by intro he; have hh := congrArg Prod.fst he; simp at hh; linarith
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  let x : ℝ × ℝ := ‖q‖⁻¹ • q
  have hxnorm : ‖x‖ = 1 := by
    simp [x,norm_smul,Real.norm_eq_abs,abs_of_pos hqnorm,hqnorm.ne']
  have hxpos : 0 < x.1 := by
    change 0 < ‖q‖⁻¹*q.1
    positivity
  have hscale : ‖q‖ • x = q := by
    simp [x,smul_smul,hqnorm.ne']
  have hh := hbound ‖q‖ hqnorm hqε x (by rw [hxnorm]; norm_num) (by rw [hxnorm]; norm_num) hxpos j hj0 hj
  rw [hscale] at hh
  exact hh


/-- The original gradient has only logarithmic growth, with a bound that is
uniform in the direction all the way to the boundary. -/
theorem boundaryDampedSquareSeries_scaled_gradient_log_bound :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 →
      ‖fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2) (r • x)‖ ≤
        B*(1+|Real.log r|) := by
  obtain ⟨δ₁,B,hδ₁,hB,hjets⟩ := dampedScaledGradient_uniform_spatial_jets 0
  obtain ⟨δ₂,hδ₂,hexact⟩ := boundaryDampedSquareSeries_scaled_gradient_exact
  refine ⟨min δ₁ δ₂,B,lt_min hδ₁ hδ₂,hB,?_⟩
  intro r hr hrδ x hxl hxu hx
  have hr₁ : |r| ≤ δ₁ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_left δ₁ δ₂)
  have hr₂ : r ≤ δ₂ := hrδ.trans (min_le_right δ₁ δ₂)
  have hh := (hjets r hr₁ x hxl hxu hx.le).2 0 le_rfl
  have hgrad : ‖dampedScaledGradient r x‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using hh
  have he := (hexact r hr hr₂ x hxl hxu hx).fderiv
  rw [he]
  have heq : (Real.log r+(Complex.log (dampedScaledPhase r x)).re) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Complex.log (dampedScaledPhase r x)).im • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (Real.log r) • ContinuousLinearMap.fst ℝ ℝ ℝ + dampedScaledGradient r x := by
    simp [dampedScaledGradient,add_smul,add_assoc]
  rw [heq]
  have hA : ‖(Real.log r) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ |Real.log r| := by
    calc
      _ ≤ ‖Real.log r‖*‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ |Real.log r| := by
        rw [Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..)
  have h := norm_add_le ((Real.log r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (dampedScaledGradient r x)
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) (abs_nonneg (Real.log r))]


/-- The genuine inverse-square series is smooth at every positive normal
coordinate, with no angular restriction. -/
theorem boundaryDampedSquareSeries_joint_contDiffAt_allOrders {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) q := by
  apply contDiffAt_infty.mpr
  intro n
  cases n with
  | zero => exact (boundaryDampedSquareSeries_joint_contDiffAt_two hq).of_le (by norm_num)
  | succ n =>
    let P : ℝ × ℝ → ℂ := fun x => Complex.log (dampedComplexPhase x)
    let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
      (P x).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (P x).im • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hp : ContDiffAt ℝ (n : ℕ∞ω) P q := by
      exact ((Complex.contDiffAt_log (dampedComplexPhase_mem_slitPlane hq)).restrict_scalars ℝ).comp q
        (dampedComplexPhase_contDiff.contDiffAt.of_le (by simp))
    have hG : ContDiffAt ℝ (n : ℕ∞ω) G q := by
      have hr := Complex.reCLM.contDiff.contDiffAt.comp q hp
      have hi := Complex.imCLM.contDiff.contDiffAt.comp q hp
      exact (hr.smul contDiffAt_const).add (hi.smul contDiffAt_const)
    apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).2
    refine ⟨G, ⟨{x : ℝ × ℝ | 0 < x.1},(isOpen_lt continuous_const continuous_fst).mem_nhds hq,?_⟩,hG⟩
    intro x hx
    have hh := boundaryDampedSquareSeries_joint_hasFDerivAt hx (φ := x.2)
    change HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) _ x at hh
    convert hh using 1
    simp [G,P,dampedComplexPhase,dampedLogKernel,Complex.log_re,Complex.log_im]


end SteklovLean.Realization.Finite
