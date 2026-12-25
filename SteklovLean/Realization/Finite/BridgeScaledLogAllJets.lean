module

public import SteklovLean.Realization.Finite.BridgeAnnulusHolderFromJets
public import SteklovLean.Realization.Finite.BridgeScaledLogMixedJets
public import SteklovLean.Realization.Finite.QuadraticLogPoleJets
public import SteklovLean.Realization.Finite.ScaledHolderAlgebra

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- The true joint jets of the normalized correction, restricted to the
spatial-and-scale variables, have a uniform quadratic Taylor remainder. -/
theorem scaledPhysicalLogParameter_joint_slice_jet_scale_taylor (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
      let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledPhysicalLogParameter (Real.tanh t) z.2 z.1
      let J := iteratedFDeriv ℝ n β
      ‖J (x,r)-J (x,0)-(fderiv ℝ J (x,0)) (0,r)‖ ≤ B*|r|^2 := by
  obtain ⟨δ,C,hδ,hC,hjets⟩ := scaledPhysicalLogParameter_uniform_joint_jets 0
  let E := ℝ × ℝ
  let Y := E × ℝ
  let Z := Y × ℝ
  letI : NormedAddCommGroup (Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (Z →L[ℝ] Y [×n]→L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Z →L[ℝ] Y [×n]→L[ℝ] ℝ) := inferInstance
  let A : Z → ℝ := fun z => scaledPhysicalLogParameter z.2 z.1.2 z.1.1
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
    have hh := scaledLog_spatialSlice_iteratedFDeriv A (x,s) u n (hA _ (hk s hs'))
    exact hh.symm
  have hevent : (fun s : ℝ => J ((x,s),u)) =ᶠ[𝓝 0] (fun s => Jβ (x,s)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hδ] with s hs'
    exact hslice s hs'
  have hederiv : fderiv ℝ (fun s : ℝ => J ((x,s),u)) 0 =
      (fderiv ℝ Jβ (x,0)).comp (ContinuousLinearMap.inr ℝ E ℝ) := by
    rw [hevent.fderiv_eq]
    have hβsmooth : ContDiffAt ℝ ∞ β (x,0) := by
      have hp' : ContDiffAt ℝ ∞ (fun y : Y => (y,u)) (x,0) := by fun_prop
      exact (hA _ (hk 0 h0)).comp (x,0) hp'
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
theorem scaledPhysicalLogParameter_spatial_jet_quadratic (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 →
      ‖iteratedFDeriv ℝ n (fun y => scaledPhysicalLogParameter (Real.tanh t) r y) x‖ ≤ B*|r|^2 := by
  obtain ⟨δ₀,B,hδ₀,hB,htaylor⟩ := scaledPhysicalLogParameter_joint_slice_jet_scale_taylor n
  obtain ⟨δ₁,C,hδ₁,hC,hjets⟩ := scaledPhysicalLogParameter_uniform_joint_jets 0
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,B,hδ,hB,?_⟩
  intro t r hr x hxl hxu
  let E := ℝ × ℝ
  let Y := E × ℝ
  let u := Real.tanh t
  let β : Y → ℝ := fun z => scaledPhysicalLogParameter u z.2 z.1
  let J := iteratedFDeriv ℝ n β
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let Q := J (x,r)-J (x,0)-(fderiv ℝ J (x,0)) (0,r)
  let P : (Y [×n]→L[ℝ] ℝ) →L[ℝ] (E [×n]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have hr₀ : |r| ≤ δ₀ := hr.trans (min_le_left _ _)
  have hr₁ : |r| ≤ δ₁ := hr.trans (min_le_right _ _)
  have hu : u ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  have hβ (s : ℝ) (hs : |s| ≤ δ₁) : ContDiffAt ℝ ∞ β (x,s) := by
    have hh := (hjets u hu s hs x hxl hxu).1
    have hp : ContDiffAt ℝ ∞ (fun z : Y => (u,z.2,z.1)) (x,s) := by fun_prop
    exact hh.comp (x,s) hp
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hxl)
  have hzero : (fun y : E => β (y,0)) =ᶠ[𝓝 x] (0 : E → ℝ) := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact scaledPhysicalLogParameter_zero u y hy
  have hz : iteratedFDeriv ℝ n (fun y : E => β (y,0)) x = 0 := by
    rw [(hzero.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => ext v; rfl
    | succ n =>
      change iteratedFDeriv ℝ (n+1) (fun _ : E => (0 : ℝ)) x = 0
      have hh := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (n := n+1) (by omega) (0 : ℝ)
      simpa using congrFun hh x
  have hsliceR := scaledLog_spatialSlice_iteratedFDeriv β x r n (hβ r hr₁)
  have hslice0 := scaledLog_spatialSlice_iteratedFDeriv β x 0 n (hβ 0 (by simpa using hδ₁.le))
  have hP0 : P (J (x,0)) = 0 := by
    change (J (x,0)).compContinuousLinearMap (fun _ => L) = 0
    rw [← hslice0,hz]
  have hmix := scaledPhysicalLogParameter_spatial_jet_scale_partial_zero t x hx0 n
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
theorem scaledPhysicalLogParameter_spatial_jets_quadratic (n : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧ ∀ t r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun y => scaledPhysicalLogParameter (Real.tanh t) r y) x‖ ≤ B*|r|^2 := by
  induction n with
  | zero =>
    obtain ⟨δ,B,hδ,hB,h⟩ := scaledPhysicalLogParameter_spatial_jet_quadratic 0
    refine ⟨δ,B,hδ,hB,?_⟩
    intro t r hr x hxl hxu j hj
    have : j = 0 := by omega
    subst j
    exact h t r hr x hxl hxu
  | succ n ih =>
    obtain ⟨δ₁,B₁,hδ₁,hB₁,h₁⟩ := ih
    obtain ⟨δ₂,B₂,hδ₂,hB₂,h₂⟩ := scaledPhysicalLogParameter_spatial_jet_quadratic (n+1)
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

/-- The true normalized physical logarithm has uniform quadratic
C^{k,α} size for every finite order k. -/
theorem scaled_physical_log_annulus_holder_quadratic (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r : ℝ, |r| ≤ δ →
      let S : Set (EuclideanSpace ℝ (Fin 2)) := closedAnnulus 1 2
      let u := fun x : EuclideanSpace ℝ (Fin 2) =>
        scaledPhysicalLogParameter (Real.tanh t) r (polePlaneCoordinates x)
      ScaledHolder.MemScaledHolder S k α 1 u ∧
        ScaledHolder.scaledHolderNorm S k α 1 u ≤ C*|r|^2 := by
  obtain ⟨δ₀,B,hδ₀,hB,hbound⟩ := scaledPhysicalLogParameter_spatial_jets_quadratic (k+1)
  obtain ⟨δ₁,B₁,hδ₁,hB₁,hsmooth⟩ := scaledPhysicalLogParameter_uniform_joint_jets (k+1)
  let δ := min δ₀ δ₁
  let L := polePlaneCoordinatesCLM
  let D := (1+‖L‖)^(k+1)
  let K := (k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α)
  let C := K*B*D
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro t r hr S u
  have hr₀ : |r| ≤ δ₀ := hr.trans (min_le_left _ _)
  have hr₁ : |r| ≤ δ₁ := hr.trans (min_le_right _ _)
  have hu : Real.tanh t ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
  let g := fun y : ℝ × ℝ => scaledPhysicalLogParameter (Real.tanh t) r y
  have hlocal (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ S) :
      ContDiffAt ℝ ∞ g (L x) ∧ ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j g (L x)‖ ≤ B*|r|^2 := by
    have hxR : (1:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := hx
    have hnorm := physicalRadiusFlatDisplacement_norm_bounds (L x)
    have he : physicalRadiusFlatDisplacement (L x) = ‖x‖ := polePlaneCoordinates_norm x
    rw [he] at hnorm
    have hlo : (1/2:ℝ) ≤ ‖L x‖ := by linarith [hnorm.2]
    have hhi : ‖L x‖ ≤ 2 := hnorm.1.trans hxR.2
    have hh := (hsmooth (Real.tanh t) hu r hr₁ (L x) hlo hhi).1
    have hmap : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (Real.tanh t,r,y)) (L x) := by fun_prop
    refine ⟨?_,hbound t r hr₀ (L x) hlo hhi⟩
    simpa [g,Function.comp_def] using hh.comp (L x) hmap
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
  have huat (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ S) : ContDiffAt ℝ (k+1) u x := by
    change ContDiffAt ℝ (k+1) (fun y => g (L y)) x
    exact ((hlocal x hx).1.of_le (by simp)).comp x L.contDiff.contDiffAt
  have huon : ContDiffOn ℝ (k+1) u S := fun x hx => (huat x hx).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ S) :
      (1:ℝ)^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ (B*|r|^2)*D := by
    have hj' : (j : ℕ∞ω) ≤ k+1 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((huat x hx).of_le hj') hx]
    have hpull := finite_linear_pullback_jet_bound L j x ((hlocal x hx).1.of_le (by simp))
    have hLpow : ‖L‖^j ≤ D := by
      dsimp [D]
      exact (pow_le_pow_left₀ (norm_nonneg L) (by linarith : ‖L‖ ≤ 1+‖L‖) j).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg L] : 1 ≤ 1+‖L‖) hj)
    have hb := (hlocal x hx).2 j hj
    change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun y => g (L y)) x‖ ≤ (B*|r|^2)*D
    calc
      _ ≤ ‖iteratedFDeriv ℝ j g (L x)‖*‖L‖^j := by simpa using hpull
      _ ≤ (B*|r|^2)*D := by gcongr
  have hresult := dyadic_annulus_scaled_holder_from_jets (u := u) (k := k) hα hα1
    (by norm_num : (0:ℝ)<1) (by positivity : 0 ≤ (B*|r|^2)*D)
    (by simpa only [mul_one] using huon) (by simpa only [mul_one] using hj)
  refine ⟨by simpa only [mul_one] using hresult.1,?_⟩
  have hn := hresult.2
  simp only [mul_one] at hn
  convert hn using 1 <;> simp [C,K] <;> ring

/-- The exact physical logarithmic correction, evaluated at radius-r times
the unit annulus, has a uniform full Hölder norm of order r². -/
theorem physical_radius_log_rescaled_annulus_holder_quadratic (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      let S : Set (EuclideanSpace ℝ (Fin 2)) := closedAnnulus 1 2
      let u := fun x : EuclideanSpace ℝ (Fin 2) =>
        Real.log (1+physicalRadiusLogIncrement t (r • polePlaneCoordinates x))/2-
          Real.tanh t/2*(r • polePlaneCoordinates x).1
      MemScaledHolder S k α 1 u ∧ scaledHolderNorm S k α 1 u ≤ C*r^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := scaled_physical_log_annulus_holder_quadratic k hα hα1
  refine ⟨δ,C,hδ,hC,?_⟩
  intro t r hr hrδ S u
  let v := fun x : EuclideanSpace ℝ (Fin 2) =>
    scaledPhysicalLogParameter (Real.tanh t) r (polePlaneCoordinates x)
  have h := hbound t r (by simpa [abs_of_pos hr] using hrδ)
  have he : EqOn v u S := by
    intro x hx
    have hxR : (1:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := hx
    have hn : 0 < physicalRadiusFlatDisplacement (polePlaneCoordinates x) := by
      change 0 < Real.sqrt ((polePlaneCoordinates x).1^2+(polePlaneCoordinates x).2^2)
      rw [polePlaneCoordinates_norm]; linarith [hxR.1]
    have hxne : polePlaneCoordinates x ≠ 0 := by
      intro hx0
      rw [hx0] at hn
      simp [physicalRadiusFlatDisplacement] at hn
    exact scaledPhysicalLogParameter_exact t r hr.ne' (polePlaneCoordinates x) hxne
  refine ⟨h.1.congr he,?_⟩
  have hn : scaledHolderNorm S k α 1 v = scaledHolderNorm S k α 1 u := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr S k α 1 he]
  rw [← hn]
  simpa [abs_of_pos hr] using h.2

/-- The exact physical logarithmic correction has uniform quadratic
scaled C^{k,α} size on each actual dyadic annulus. -/
theorem physical_radius_log_annulus_holder_quadratic (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      let S : Set (EuclideanSpace ℝ (Fin 2)) := closedAnnulus r (2*r)
      let u := fun x : EuclideanSpace ℝ (Fin 2) =>
        Real.log (1+physicalRadiusLogIncrement t (polePlaneCoordinates x))/2-
          Real.tanh t/2*(polePlaneCoordinates x).1
      MemScaledHolder S k α r u ∧ scaledHolderNorm S k α r u ≤ C*r^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := physical_radius_log_rescaled_annulus_holder_quadratic k hα hα1
  refine ⟨δ,C,hδ,hC,?_⟩
  intro t r hr hrδ S u
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hr (by linarith)
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) => r • x) ⁻¹' S = closedAnnulus 1 2 := by
    ext x
    change (r ≤ ‖r • x‖ ∧ ‖r • x‖ ≤ 2*r) ↔ (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    constructor <;> intro h <;> constructor <;> nlinarith
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) => u (r • x)) =
      (fun x => Real.log (1+physicalRadiusLogIncrement t (r • polePlaneCoordinates x))/2-
        Real.tanh t/2*(r • polePlaneCoordinates x).1) := by
    funext x
    have he : polePlaneCoordinates (r • x) = r • polePlaneCoordinates x :=
      polePlaneCoordinatesCLM.map_smul r x
    simp only [u,he]
  have h := hbound t r hr hrδ
  have hm0 : MemScaledHolder ((fun x : EuclideanSpace ℝ (Fin 2) => r • x) ⁻¹' S)
      k α 1 (fun x => u (r • x)) := by rw [hpre,hfun]; exact h.1
  have hm := (memScaledHolder_dilation_iff S huniq u hr k α).1 hm0
  refine ⟨hm,?_⟩
  have hn := scaledHolderNorm_dilation S huniq u hr k α hm
  rw [hpre,hfun] at hn
  rw [← hn]
  exact h.2

end SteklovLean.Realization.Finite.BridgeScale


