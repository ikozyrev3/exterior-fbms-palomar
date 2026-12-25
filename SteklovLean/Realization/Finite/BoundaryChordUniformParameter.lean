module

public import SteklovLean.Realization.Finite.BoundaryChordScaledMixedJets
public import SteklovLean.Realization.Finite.VariableShiftBounds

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

/-- Compactified-height expression for the exact scaled chord factor. -/
def scaledChordFactorParameter (u r : ℝ) (x : ℝ × ℝ) : ℝ :=
  (Real.cosh (r*x.1)+u*Real.sinh (r*x.1)) *
    ‖poleSinch ((r : ℂ)*poleComplexCoordinates x/2)‖^2 +
  (1-u^2)*r^2*x.1^4*chordRealSinchSecondQuotient (r*x.1) / (x.1^2+x.2^2)

/-- The compactification is an exact identity for all actual heights. -/
theorem scaledChordFactorParameter_exact (t r : ℝ) (x : ℝ × ℝ) :
    scaledChordFactorParameter (Real.tanh t) r x = scaledChordNativeSquaredFactor t r x := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hi : 1 - Real.tanh t^2 = 1 / Real.cosh t^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hh := Real.cosh_sq_sub_sinh_sq t
    field_simp
    nlinarith
  have ha : Real.cosh (t+r*x.1)/Real.cosh t =
      Real.cosh (r*x.1)+Real.tanh t*Real.sinh (r*x.1) := by
    rw [Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp
  simp only [scaledChordFactorParameter,scaledChordNativeSquaredFactor,← ha,hi]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Smooth joint dependence on compactified height, scale and nonzero direction. -/
theorem scaledChordFactorParameter_contDiffAt (u r : ℝ) (x : ℝ × ℝ)
    (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ) =>
      scaledChordFactorParameter p.1 p.2.1 p.2.2) (u,r,x) := by
  let Z := ℝ × ℝ × (ℝ × ℝ)
  have hs : x.1^2+x.2^2 ≠ 0 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact pow_ne_zero 2 (physicalRadiusFlatDisplacement_pos hx).ne'
  have hZ : ContDiff ℝ ∞ (fun p : Z => (p.2.1 : ℂ)*poleComplexCoordinates p.2.2/2) := by
    have hR : ContDiff ℝ ∞ (fun p : Z => (p.2.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hX : ContDiff ℝ ∞ (fun p : Z => (p.2.2.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hY : ContDiff ℝ ∞ (fun p : Z => (p.2.2.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    change ContDiff ℝ ∞ (fun p : Z =>
      (p.2.1 : ℂ)*((p.2.2.1 : ℂ)+(p.2.2.2 : ℂ)*Complex.I)/2)
    fun_prop
  have hS : ContDiff ℝ ∞ (fun p : Z =>
      poleSinch ((p.2.1 : ℂ)*poleComplexCoordinates p.2.2/2)) := poleSinch_contDiff_real.comp hZ
  have hN : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hNorm : ContDiff ℝ ∞ (fun p : Z =>
      ‖poleSinch ((p.2.1 : ℂ)*poleComplexCoordinates p.2.2/2)‖^2) := by
    simpa only [Function.comp_def,Complex.sq_norm] using hN.comp hS
  have hH : ContDiff ℝ ∞ (fun p : Z => chordRealSinchSecondQuotient (p.2.1*p.2.2.1)) :=
    chordRealSinchSecondQuotient_contDiff.comp (by fun_prop)
  unfold scaledChordFactorParameter
  fun_prop

theorem scaledChordFactorParameter_zero (u : ℝ) (x : ℝ × ℝ) :
    scaledChordFactorParameter u 0 x = 1 := by
  simp [scaledChordFactorParameter,poleSinch_zero]

/-- One positive scale works for all compactified heights and directions. -/
theorem scaledChordFactorParameter_uniform_positive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (-1:ℝ) 1, ∀ r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → (1/2:ℝ) < scaledChordFactorParameter u r x := by
  let X : Set (ℝ × ℝ) := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let K : Set (ℝ × ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ X
  let G : ℝ × ℝ × (ℝ × ℝ) → ℝ := fun p => scaledChordFactorParameter p.1 p.2.1 p.2.2
  have hX : IsCompact X := by
    have he : X = {x | (1/2:ℝ) ≤ ‖x‖} ∩ closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hX)
  have hG : ContinuousOn G K := by
    intro p hp
    have hx : p.2.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.2.2.1)
    exact (scaledChordFactorParameter_contDiffAt p.1 p.2.1 p.2.2 hx).continuousAt.continuousWithinAt
  obtain ⟨η,hη,huniform⟩ := (Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG)) (1/2) (by norm_num)
  let δ := min (η/2) (1/2)
  refine ⟨δ,lt_min (half_pos hη) (by norm_num),?_⟩
  intro u hu r hr x hxlo hxhi
  have hrη : |r| < η := by have hh := hr.trans (min_le_left (η/2) (1/2)); linarith
  have hr1 : |r| ≤ 1 := by have hh := hr.trans (min_le_right (η/2) (1/2)); linarith
  have hrK : (u,r,x) ∈ K := ⟨hu,abs_le.mp hr1,⟨hxlo,hxhi⟩⟩
  have h0K : (u,(0:ℝ),x) ∈ K := ⟨hu,by norm_num,⟨hxlo,hxhi⟩⟩
  have hdist : dist ((u,r,x) : ℝ × ℝ × (ℝ × ℝ)) (u,0,x) < η := by
    simpa [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs] using hrη
  have hh := huniform (u,r,x) hrK (u,0,x) h0K hdist
  have hh' : |scaledChordFactorParameter u r x-1| < 1/2 := by
    simpa [G,Real.dist_eq,Real.norm_eq_abs,scaledChordFactorParameter_zero] using hh
  linarith [(abs_lt.mp hh').1]


/-- Centered logarithm on the compactified height parameter. -/
def scaledChordLogParameter (u r : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.log (scaledChordFactorParameter u r x)/2-u/2*r*x.1

theorem scaledChordLogParameter_exact (t r : ℝ) (x : ℝ × ℝ) :
    scaledChordLogParameter (Real.tanh t) r x = scaledChordNativeLogCorrection t r x := by
  simp [scaledChordLogParameter,scaledChordNativeLogCorrection,scaledChordFactorParameter_exact]

theorem scaledChordLogParameter_contDiffAt (u r : ℝ) (x : ℝ × ℝ)
    (hx : x ≠ 0) (hp : 0 < scaledChordFactorParameter u r x) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ) => scaledChordLogParameter p.1 p.2.1 p.2.2) (u,r,x) := by
  have hF := scaledChordFactorParameter_contDiffAt u r x hx
  have hl := hF.log hp.ne'
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ) => p.1/2*p.2.1*p.2.2.1) (u,r,x) := by fun_prop
  exact (hl.div_const 2).sub hc

/-- Simultaneous bounds on finitely many genuine joint jets, uniformly for
all compactified heights and on the closed direction annulus. -/
theorem scaledChordLogParameter_uniform_joint_jets (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ u ∈ Icc (-1:ℝ) 1, ∀ r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × (ℝ × ℝ) => scaledChordLogParameter p.1 p.2.1 p.2.2) (u,r,x) ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j
        (fun p : ℝ × ℝ × (ℝ × ℝ) => scaledChordLogParameter p.1 p.2.1 p.2.2) (u,r,x)‖ ≤ B := by
  obtain ⟨δ,hδ,hpos⟩ := scaledChordFactorParameter_uniform_positive
  let X : Set (ℝ × ℝ) := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let K : Set (ℝ × ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ Icc (-δ) δ ×ˢ X
  let F : ℝ × ℝ × (ℝ × ℝ) → ℝ := fun p => scaledChordLogParameter p.1 p.2.1 p.2.2
  have hX : IsCompact X := by
    have he : X = {x | (1/2:ℝ) ≤ ‖x‖} ∩ closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hX)
  have hF (p : ℝ × ℝ × (ℝ × ℝ)) (hp : p ∈ K) : ContDiffAt ℝ ∞ F p := by
    have hx : p.2.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.2.2.1)
    have hh := hpos p.1 hp.1 p.2.1 (abs_le.mpr hp.2.1) p.2.2 hp.2.2.1 hp.2.2.2
    exact scaledChordLogParameter_contDiffAt p.1 p.2.1 p.2.2 hx (by linarith)
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hF n
  refine ⟨δ,B,hδ,hB,?_⟩
  intro u hu r hr x hxl hxu
  have hp : (u,r,x) ∈ K := ⟨hu,abs_le.mp hr,⟨hxl,hxu⟩⟩
  exact ⟨hF _ hp,hbound _ hp⟩

/-- The true joint jets of the normalized correction, restricted to the
spatial-and-scale variables, have a uniform quadratic Taylor remainder. -/
theorem scaledChordLogParameter_joint_slice_jet_scale_taylor (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
      let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledChordNativeLogCorrection t z.2 z.1
      let J := iteratedFDeriv ℝ n β
      ‖J (x,r)-J (x,0)-(fderiv ℝ J (x,0)) (0,r)‖ ≤ B*|r|^2 := by
  obtain ⟨δ,C,hδ,hC,hjets⟩ := scaledChordLogParameter_uniform_joint_jets 0
  let E := ℝ × ℝ
  let Y := E × ℝ
  let Z := Y × ℝ
  letI : NormedAddCommGroup (Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Z →L[ℝ] Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Z →L[ℝ] Y [×n]→L[ℝ] ℝ) := inferInstance
  let A : Z → ℝ := fun z => scaledChordLogParameter z.2 z.1.2 z.1.1
  let P : (Z [×n]→L[ℝ] ℝ) →L[ℝ] (Y [×n]→L[ℝ] ℝ) := ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.inl ℝ Y ℝ)
  let J : Z → Y [×n]→L[ℝ] ℝ := fun z => P (iteratedFDeriv ℝ n A z)
  let X : Set E := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let K : Set Z := (X ×ˢ Icc (-δ) δ) ×ˢ Icc (-1) 1
  have hX : IsCompact X := by
    have he : X = {x | (1/2:ℝ) ≤ ‖x‖} ∩ closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := (hX.prod isCompact_Icc).prod isCompact_Icc
  have hA (z : Z) (hz : z ∈ K) : ContDiffAt ℝ ∞ A z := by
    have hr : |z.1.2| ≤ δ := abs_le.mpr hz.1.2
    have hh := (hjets z.2 hz.2 z.1.2 hr z.1.1 hz.1.1.1 hz.1.1.2).1
    have hp : ContDiffAt ℝ ∞ (fun w : ((ℝ × ℝ) × ℝ) × ℝ => (w.2,w.1.2,w.1.1)) z := by fun_prop
    exact hh.comp z hp
  have hJ (z : Z) (hz : z ∈ K) : ContDiffAt ℝ ∞ J z := by
    have hh := (hA z hz).iteratedFDeriv_right (i := n) (m := ∞) (by simp)
    exact P.contDiff.contDiffAt.comp z hh
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hJ 2
  refine ⟨δ,B,hδ,hB,?_⟩
  intro t r hr x hxl hxu β Jβ
  let u := Real.tanh t
  let S : Set ℝ := closedBall 0 δ
  let L : ℝ →L[ℝ] Z := ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)).prod
    (0 : ℝ →L[ℝ] ℝ)
  have hu : u ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound L (by norm_num)
    intro s
    change ‖(((0:E),s),(0:ℝ))‖ ≤ 1*‖s‖
    simp [Prod.norm_def]
  have hs (s : ℝ) (hs : s ∈ S) : |s| ≤ δ := by
    simpa [S,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hs
  have hk (s : ℝ) (hs' : s ∈ S) : ((x,s),u) ∈ K := ⟨⟨⟨hxl,hxu⟩,abs_le.mp (hs s hs')⟩,hu⟩
  have hDJ (s : ℝ) (hs' : s ∈ S) : ContDiffAt ℝ ∞ (fderiv ℝ J) ((x,s),u) :=
    (hJ _ (hk s hs')).fderiv_right (by simp)
  have hb (s : ℝ) (hs' : s ∈ S) : ‖fderiv ℝ (fderiv ℝ J) ((x,s),u)‖ ≤ B := by
    have he : ‖fderiv ℝ (fderiv ℝ J) ((x,s),u)‖ = ‖iteratedFDeriv ℝ 2 J ((x,s),u)‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [he]
    exact hbound _ (hk s hs') 2 le_rfl
  have hp (s : ℝ) : HasFDerivAt (fun v : ℝ => ((x,v),u)) L s := by
    dsimp [L]
    exact ((hasFDerivAt_const (𝕜 := ℝ) x s).prodMk (hasFDerivAt_id s)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) u s)
  have hdiff (s : ℝ) (hs' : s ∈ S) : DifferentiableAt ℝ (fun v : ℝ => J ((x,v),u)) s := by
    change DifferentiableAt ℝ (J ∘ fun v : ℝ => ((x,v),u)) s
    exact ((hJ _ (hk s hs')).differentiableAt (by simp)).comp s (hp s).differentiableAt
  have hd (s : ℝ) (hs' : s ∈ S) : fderiv ℝ (fun v : ℝ => J ((x,v),u)) s =
      (fderiv ℝ J ((x,s),u)).comp L := by
    change fderiv ℝ (J ∘ fun v : ℝ => ((x,v),u)) s = _
    exact (((hJ _ (hk s hs')).differentiableAt (by simp)).hasFDerivAt.comp s (hp s)).fderiv
  have hdiffD (s : ℝ) (hs' : s ∈ S) : DifferentiableAt ℝ
      (fun v : ℝ => fderiv ℝ J ((x,v),u)) s :=
    ((hDJ s hs').differentiableAt (by simp)).comp s (hp s).differentiableAt
  have hbD (s : ℝ) (hs' : s ∈ S) : ‖fderiv ℝ (fun v : ℝ => fderiv ℝ J ((x,v),u)) s‖ ≤ B := by
    have he : fderiv ℝ (fun v : ℝ => fderiv ℝ J ((x,v),u)) s =
        (fderiv ℝ (fderiv ℝ J) ((x,s),u)).comp L :=
      (((hDJ s hs').differentiableAt (by simp)).hasFDerivAt.comp s (hp s)).fderiv
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hb s hs'))
  have hl (s : ℝ) (hs' : s ∈ S) (v : ℝ) (hv : v ∈ S) :
      ‖fderiv ℝ (fun w : ℝ => J ((x,w),u)) s - fderiv ℝ (fun w : ℝ => J ((x,w),u)) v‖ ≤ B*‖s-v‖ := by
    have hh := (convex_closedBall (0:ℝ) δ).norm_image_sub_le_of_norm_fderiv_le hdiffD hbD hv hs'
    rw [hd s hs',hd v hv,← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans hh)
  have h0 : (0:ℝ) ∈ S := by simp [S,hδ.le]
  have hrs : r ∈ S := by simpa [S,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hr
  have hslice (s : ℝ) (hs' : s ∈ S) : J ((x,s),u) = Jβ (x,s) := by
    have hh := BridgeScale.scaledLog_spatialSlice_iteratedFDeriv A (x,s) u n (hA _ (hk s hs'))
    change (iteratedFDeriv ℝ n A ((x,s),u)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ Y ℝ) = Jβ (x,s)
    simpa only [Jβ,A,β,u,scaledChordLogParameter_exact] using hh.symm
  have hevent : (fun s : ℝ => J ((x,s),u)) =ᶠ[𝓝 0] (fun s => Jβ (x,s)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hδ] with s hs'
    exact hslice s hs'
  have hederiv : fderiv ℝ (fun s : ℝ => J ((x,s),u)) 0 =
      (fderiv ℝ Jβ (x,0)).comp (ContinuousLinearMap.inr ℝ E ℝ) := by
    rw [hevent.fderiv_eq]
    have hβsmooth : ContDiffAt ℝ ∞ β (x,0) := by
      have hp' : ContDiffAt ℝ ∞ (fun y : Y => (y,u)) (x,0) := by fun_prop
      simpa only [Function.comp_def,A,β,u,scaledChordLogParameter_exact] using (hA _ (hk 0 h0)).comp (x,0) hp'
    have hh := ((hβsmooth.iteratedFDeriv_right (i := n) (m := 1) (by simp)).differentiableAt (by simp))
    have hp' : HasFDerivAt (fun s : ℝ => (x,s)) (ContinuousLinearMap.inr ℝ E ℝ) 0 := by
      have he : (ContinuousLinearMap.inr ℝ E ℝ) = (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ) := by ext <;> rfl
      rw [he]
      exact (hasFDerivAt_const (𝕜 := ℝ) x 0).prodMk (hasFDerivAt_id 0)
    exact (hh.hasFDerivAt.comp 0 hp').fderiv
  have hh := convex_taylor_remainder_bound (convex_closedBall (0:ℝ) δ)
    (fun v : ℝ => J ((x,v),u)) hdiff (by linarith : 0 ≤ B) hl h0 hrs
  rw [hslice r hrs,hslice 0 h0,hederiv] at hh
  have hrinr : (ContinuousLinearMap.inr ℝ E ℝ) r = (0,r) := by rfl
  simp only [sub_zero] at hh
  rw [ContinuousLinearMap.comp_apply,hrinr] at hh
  simpa [Real.norm_eq_abs] using hh

/-- Every actual spatial jet of the physical logarithmic correction is
uniformly quadratic in the scale on the fixed annulus. -/
theorem scaledChordNativeLogCorrection_uniform_spatial_jet_quadratic (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
      ‖iteratedFDeriv ℝ n (fun y => scaledChordNativeLogCorrection t r y) x‖ ≤ B*|r|^2 := by
  obtain ⟨δ₀,B,hδ₀,hB,htaylor⟩ := scaledChordLogParameter_joint_slice_jet_scale_taylor n
  obtain ⟨δ₁,C,hδ₁,hC,hjets⟩ := scaledChordLogParameter_uniform_joint_jets 0
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,B,hδ,hB,?_⟩
  intro t r hr x hxl hxu
  let E := ℝ × ℝ
  let Y := E × ℝ
  let β : Y → ℝ := fun z => scaledChordNativeLogCorrection t z.2 z.1
  let J := iteratedFDeriv ℝ n β
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let Q := J (x,r)-J (x,0)-(fderiv ℝ J (x,0)) (0,r)
  let P : (Y [×n]→L[ℝ] ℝ) →L[ℝ] (E [×n]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have hr₀ : |r| ≤ δ₀ := hr.trans (min_le_left _ _)
  have hr₁ : |r| ≤ δ₁ := hr.trans (min_le_right _ _)
  have hu : Real.tanh t ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  have hβ (s : ℝ) (hs : |s| ≤ δ₁) : ContDiffAt ℝ ∞ β (x,s) := by
    have hh := (hjets (Real.tanh t) hu s hs x hxl hxu).1
    have hp : ContDiffAt ℝ ∞ (fun z : Y => (Real.tanh t,z.2,z.1)) (x,s) := by fun_prop
    simpa only [β,Function.comp_def,scaledChordLogParameter_exact] using hh.comp (x,s) hp
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hxl)
  have hzero : (fun y : E => β (y,0)) =ᶠ[𝓝 x] (0 : E → ℝ) := by
    filter_upwards [] with y
    exact scaledChordNativeLogCorrection_zero t y
  have hz : iteratedFDeriv ℝ n (fun y : E => β (y,0)) x = 0 := by
    rw [(hzero.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => ext v; rfl
    | succ n =>
      change iteratedFDeriv ℝ (n+1) (fun _ : E => (0 : ℝ)) x = 0
      have hh := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (n := n+1) (by omega) (0 : ℝ)
      simpa using congrFun hh x
  have hsliceR := BridgeScale.scaledLog_spatialSlice_iteratedFDeriv β x r n (hβ r hr₁)
  have hslice0 := BridgeScale.scaledLog_spatialSlice_iteratedFDeriv β x 0 n (hβ 0 (by simpa using hδ₁.le))
  have hP0 : P (J (x,0)) = 0 := by
    change (J (x,0)).compContinuousLinearMap (fun _ => L) = 0
    rw [← hslice0,hz]
  have hmix := scaledChordNativeLogCorrection_spatial_jet_scale_partial_zero t x hx0 n
  change P ((fderiv ℝ J (x,0)) (0,1)) = 0 at hmix
  have hlin : P ((fderiv ℝ J (x,0)) (0,r)) = 0 := by
    have he : ((0:E),r) = r • ((0:E),1) := by simp
    rw [he,map_smul,map_smul,hmix,smul_zero]
  have he : P Q = iteratedFDeriv ℝ n (fun y : E => β (y,r)) x := by
    dsimp [Q]
    rw [map_sub,map_sub,hP0,hlin,sub_zero,sub_zero]
    exact hsliceR.symm
  have hprod : (∏ _i : Fin n, ‖L‖) ≤ (1:ℝ) := by
    apply Finset.prod_le_one₀
    · intro i hi; exact norm_nonneg _
    · intro i hi; exact ContinuousLinearMap.norm_inl_le_one ℝ E ℝ
  have hQ : ‖Q‖ ≤ B*|r|^2 := htaylor t r hr₀ x hxl hxu
  change ‖iteratedFDeriv ℝ n (fun y : E => β (y,r)) x‖ ≤ _
  rw [← he]
  change ‖Q.compContinuousLinearMap (fun _ => L)‖ ≤ _
  calc
    _ ≤ ‖Q‖*∏ _i : Fin n, ‖L‖ := Q.norm_compContinuousLinearMap_le _
    _ ≤ ‖Q‖ := mul_le_of_le_one_right (norm_nonneg _) hprod
    _ ≤ B*|r|^2 := hQ

/-- A single radius and constant control all spatial jets through any
prescribed finite order by the square of the scale. -/
theorem scaledChordNativeLogCorrection_uniform_spatial_jets_quadratic (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun y => scaledChordNativeLogCorrection t r y) x‖ ≤ B*|r|^2 := by
  induction n with
  | zero =>
    obtain ⟨δ,B,hδ,hB,h⟩ := scaledChordNativeLogCorrection_uniform_spatial_jet_quadratic 0
    refine ⟨δ,B,hδ,hB,?_⟩
    intro t r hr x hxl hxu j hj
    have : j = 0 := by omega
    subst j
    exact h t r hr x hxl hxu
  | succ n ih =>
    obtain ⟨δ₁,B₁,hδ₁,hB₁,h₁⟩ := ih
    obtain ⟨δ₂,B₂,hδ₂,hB₂,h₂⟩ := scaledChordNativeLogCorrection_uniform_spatial_jet_quadratic (n+1)
    refine ⟨min δ₁ δ₂,max B₁ B₂,lt_min hδ₁ hδ₂,hB₁.trans (le_max_left _ _),?_⟩
    intro t r hr x hxl hxu j hj
    have h₁r : |r| ≤ δ₁ := hr.trans (min_le_left _ _)
    have h₂r : |r| ≤ δ₂ := hr.trans (min_le_right _ _)
    by_cases hjn : j ≤ n
    · exact (h₁ t r h₁r x hxl hxu j hjn).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hj' : j = n+1 := by omega
      subst j
      exact (h₂ t r h₂r x hxl hxu).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))


/-- The same bounds hold for the genuine iterated spatial derivatives of
    the literal chord expression, including at the boundary of the annulus. -/
theorem chordNativeLogCorrection_uniform_spatial_jets_quadratic (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t c θ r : ℝ, 0 < c → c < 1 → 0 < r → r ≤ δ →
      ∀ x : ℝ × ℝ, (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ =>
        Real.log ‖annulusPosition c (t+(r • y).1) (θ+(r • y).2) - annulusPosition c t θ‖ -
          Real.log (physicalRadiusFlatDisplacement (r • y)) - Real.log (annulusRadius c t) -
          Real.tanh t/2*r*y.1) x‖ ≤ B*r^2 := by
  obtain ⟨δ₁,B,hδ₁,hB,hjets⟩ := scaledChordNativeLogCorrection_uniform_spatial_jets_quadratic n
  obtain ⟨δ₂,hδ₂,hpos⟩ := scaledChordFactorParameter_uniform_positive
  refine ⟨min δ₁ δ₂,B,lt_min hδ₁ hδ₂,hB,?_⟩
  intro t c θ r hc hc1 hr hrδ x hxl hxu j hj
  have hr₁ : |r| ≤ δ₁ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_left δ₁ δ₂)
  have hr₂ : |r| ≤ δ₂ := by simpa [abs_of_pos hr] using hrδ.trans (min_le_right δ₁ δ₂)
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hxl)
  have hp : 0 < scaledChordNativeSquaredFactor t r x := by
    have hu : Real.tanh t ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
    have hh := hpos (Real.tanh t) hu r hr₂ x hxl hxu
    rw [scaledChordFactorParameter_exact] at hh
    linarith
  have hF := (scaledChordNativeSquaredFactor_contDiffAt t r x hx).continuousAt
  have hepos : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 < scaledChordNativeSquaredFactor t r y := by
    have hh := hF.comp (continuousAt_const.prodMk continuousAt_id)
    exact hh.eventually (isOpen_Ioi.mem_nhds hp)
  have heq : (fun y : ℝ × ℝ =>
        Real.log ‖annulusPosition c (t+(r • y).1) (θ+(r • y).2) - annulusPosition c t θ‖ -
          Real.log (physicalRadiusFlatDisplacement (r • y)) - Real.log (annulusRadius c t) -
          Real.tanh t/2*r*y.1) =ᶠ[𝓝 x] (fun y => scaledChordNativeLogCorrection t r y) := by
    filter_upwards [eventually_ne_nhds hx,hepos] with y hy hp'
    exact scaledChordNativeLogCorrection_exact hc hc1 t θ r y hr hy hp'
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  simpa [abs_of_pos hr] using hjets t r hr₁ x hxl hxu j hj


end SteklovLean.Realization.Finite
