module

public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BoundaryCosineCubicJoint
public import SteklovLean.Realization.Finite.BoundaryDampedLogScaledJets
public import SteklovLean.Realization.Finite.BridgeScaledLogSpatialJets
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

/-- The symmetric Hessian matrix dictated by the two components of the
 logarithmic phase, represented as genuine continuous bilinear maps. -/
def cubicLogHessian (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (-a) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  (-b) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) +
  (-b) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  a • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Exact full Hessian, not only its scalar coordinate entries. -/
theorem boundaryDampedCosinePowerSeries_three_hessian_exact {q : ℝ × ℝ} (hq : 0 < q.1) :
    fderiv ℝ (fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2)) q =
      cubicLogHessian (dampedLogKernel q.1 q.2)
        (Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I))) := by
  let F : ℝ × ℝ → ℝ := fun x => boundaryDampedCosinePowerSeries 3 x.1 x.2
  let H := fderiv ℝ (fderiv ℝ F) q
  let L := dampedLogKernel q.1 q.2
  let A := Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I))
  have he := boundaryDampedCosinePowerSeries_three_hessian_entries (h := q.1) (φ := q.2) hq
  change H (1,0) (1,0) = -L ∧ H (0,1) (0,1) = L ∧
    H (0,1) (1,0) = -A ∧ H (1,0) (0,1) = -A at he
  change H = cubicLogHessian L A
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  have hw : w = w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [hv,hw]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    he.1,he.2.1,he.2.2.1,he.2.2.2]
  simp [cubicLogHessian]

local instance cubicScaledHessianNorm : NormedAddCommGroup ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance cubicScaledHessianSpace : NormedSpace ℝ ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace

/-- Smooth directional part of the scaled cubic Hessian. -/
def dampedScaledCubicHessian (r : ℝ) (x : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  cubicLogHessian (Complex.log (dampedScaledPhase r x)).re
    (Complex.log (dampedScaledPhase r x)).im

/-- All finite spatial jets of the normalized Hessian have a single
 uniform bound on the entire closed native half-annulus. -/
theorem dampedScaledCubicHessian_uniform_spatial_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 ≤ x.1 →
      ContDiffAt ℝ ∞ (fun y => dampedScaledCubicHessian r y) x ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => dampedScaledCubicHessian r y) x‖ ≤ B := by
  obtain ⟨δ,hδ,hslit⟩ := dampedScaledPhase_uniform_slitPlane
  let E := ℝ × ℝ
  let Z := E × ℝ
  let F : Z → (E →L[ℝ] (E →L[ℝ] ℝ)) := fun p => dampedScaledCubicHessian p.2 p.1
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
    dsimp [F,dampedScaledCubicHessian,cubicLogHessian]
    exact (((hre.neg.smul contDiffAt_const).add (him.neg.smul contDiffAt_const)).add
      (him.neg.smul contDiffAt_const)).add (hre.smul contDiffAt_const)
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hF n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro r hr x hxl hxu hside
  have hp : (x,r) ∈ K := ⟨⟨hxl,hxu,hside⟩,abs_le.mp hr⟩
  have hslice : ContDiffAt ℝ ∞ (fun y => dampedScaledCubicHessian r y) x := by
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

/-- Addition of a real logarithmic scale affects only the two diagonal
 entries of the cubic Hessian. -/
theorem cubicLogHessian_add_real (a b t : ℝ) :
    cubicLogHessian (t+a) b = t • cubicLogHessian 1 0 + cubicLogHessian a b := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp [cubicLogHessian]
  ring

/-- Exact scaled Hessian decomposition whenever the normalized complex
 phase stays in the slit plane. -/
theorem boundaryDampedCosinePowerSeries_three_scaled_hessian_exact {r : ℝ} (hr : 0 < r)
    {x : ℝ × ℝ} (hx : 0 < x.1) (hphase : dampedScaledPhase r x ∈ Complex.slitPlane) :
    fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2)) (r • x) =
      Real.log r • cubicLogHessian 1 0 + dampedScaledCubicHessian r x := by
  have hlog : Complex.log (dampedComplexPhase (r • x)) =
      (Real.log r : ℂ)+Complex.log (dampedScaledPhase r x) := by
    rw [dampedScaledPhase_exact,Complex.log_ofReal_mul hr (Complex.slitPlane_ne_zero hphase)]
  have hreal := congrArg Complex.re hlog
  have himag := congrArg Complex.im hlog
  have hrad : dampedLogKernel (r*x.1) (r*x.2) =
      Real.log r+(Complex.log (dampedScaledPhase r x)).re := by
    simpa [dampedLogKernel,dampedComplexPhase,Complex.log_re] using hreal
  have hang : Complex.arg (1-(Real.exp (-(r*x.1)):ℂ)*Complex.exp (((r*x.2:ℝ):ℂ)*Complex.I)) =
      (Complex.log (dampedScaledPhase r x)).im := by
    simpa [dampedComplexPhase,Complex.log_im] using himag
  have hpoint : (r • x : ℝ × ℝ) = (r*x.1,r*x.2) := by ext <;> rfl
  rw [hpoint, boundaryDampedCosinePowerSeries_three_hessian_exact (mul_pos hr hx),hrad,hang]
  exact cubicLogHessian_add_real _ _ _

/-- All positive direction derivatives of the scaled true Hessian are
 uniformly bounded, up to the open side of the whole half-annulus. -/
theorem boundaryDampedCosinePowerSeries_three_scaled_hessian_higher_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j
        (fun y : ℝ × ℝ => fderiv ℝ (fderiv ℝ
          (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2)) (r • y)) x‖ ≤ B := by
  obtain ⟨δ₁,B,hδ₁,hB,hjets⟩ := dampedScaledCubicHessian_uniform_spatial_jets n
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
    exact hf.comp (continuousAt_const.prodMk continuousAt_id)
  have hslitn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, dampedScaledPhase r y ∈ Complex.slitPlane :=
    hphase.eventually (Complex.isOpen_slitPlane.mem_nhds hp)
  let A := Real.log r • cubicLogHessian 1 0
  have he : (fun y : ℝ × ℝ => fderiv ℝ (fderiv ℝ
      (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2)) (r • y)) =ᶠ[𝓝 x]
      (fun y => A+dampedScaledCubicHessian r y) := by
    filter_upwards [hslitn,(isOpen_lt continuous_const continuous_fst).mem_nhds hx] with y hy hs
    exact boundaryDampedCosinePowerSeries_three_scaled_hessian_exact hr hs hy
  have heq := (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hadd := iteratedFDeriv_add_apply (i := j)
    (f := fun _ : ℝ × ℝ => A) (g := fun y => dampedScaledCubicHessian r y)
    contDiffAt_const (hS.1.of_le (by simp))
  have hconst := congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ × ℝ) (n := j) (by omega) A) x
  change iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => A) x = 0 at hconst
  have hrewrite : iteratedFDeriv ℝ j (fun y : ℝ × ℝ => A+dampedScaledCubicHessian r y) x =
      iteratedFDeriv ℝ j (fun y => dampedScaledCubicHessian r y) x := by
    change iteratedFDeriv ℝ j ((fun _ : ℝ × ℝ => A)+(fun y => dampedScaledCubicHessian r y)) x = _
    rw [hadd,hconst,zero_add]
  rw [heq,hrewrite]
  exact hS.2 j hj

/-- The true cubic Hessian has its sharp explicit logarithmic growth
 uniformly in all directions of every small open native half-annulus. -/
theorem boundaryDampedCosinePowerSeries_three_scaled_hessian_log_bound :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 →
      ‖fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2)) (r • x)‖ ≤
        |Real.log r| *‖cubicLogHessian 1 0‖+B := by
  obtain ⟨δ₁,B,hδ₁,hB,hjets⟩ := dampedScaledCubicHessian_uniform_spatial_jets 0
  obtain ⟨δ₂,hδ₂,hslit⟩ := dampedScaledPhase_uniform_slitPlane
  refine ⟨min δ₁ δ₂,B,lt_min hδ₁ hδ₂,hB,?_⟩
  intro r hr hrδ x hxl hxu hx
  have hr₁ : |r| ≤ δ₁ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_left δ₁ δ₂)
  have hr₂ : |r| ≤ δ₂ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_right δ₁ δ₂)
  have hS := hjets r hr₁ x hxl hxu hx.le
  have hp := hslit r hr₂ x hxl hxu hx.le
  rw [boundaryDampedCosinePowerSeries_three_scaled_hessian_exact hr hx hp]
  have hb := hS.2 0 (by omega)
  simp only [iteratedFDeriv_zero_apply, norm_iteratedFDeriv_zero] at hb
  calc
    _ ≤ ‖Real.log r • cubicLogHessian 1 0‖ + ‖dampedScaledCubicHessian r x‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs]; linarith


/-- Every genuine derivative of the original cubic principal series from
 order three onward has its sharp inverse-radius scaling on open native
 half-annuli, uniformly as the edge is approached. -/
theorem boundaryDampedCosinePowerSeries_three_weighted_higher_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      r^j*‖iteratedFDeriv ℝ (j+2)
        (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2) (r • x)‖ ≤ B := by
  obtain ⟨δ,B,hδ,hB,hbound⟩ := boundaryDampedCosinePowerSeries_three_scaled_hessian_higher_jets n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro r hr hrδ x hxl hxu hx j hj0 hj
  have hh := hbound r hr hrδ x hxl hxu hx j hj0 hj
  have hdil := ScaledHolder.norm_iteratedFDerivWithin_dilation (Set.univ : Set (ℝ × ℝ))
    uniqueDiffOn_univ (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ =>
      boundaryDampedCosinePowerSeries 3 q.1 q.2))) hr j (x := x) (Set.mem_univ _)
  simp only [preimage_univ,iteratedFDerivWithin_univ,norm_iteratedFDeriv_fderiv] at hdil
  rw [← hdil]
  exact hh


end SteklovLean.Realization.Finite
