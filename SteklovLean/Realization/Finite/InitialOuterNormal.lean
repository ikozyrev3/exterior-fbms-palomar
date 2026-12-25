module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.AuxGraphPatch
public import SteklovLean.Realization.Finite.InitialMiddleGraph
public import SteklovLean.Realization.Finite.SphereChartNormalRepresentation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The unit normal of the annulus in the chart of a mark

Near a mark the critical annulus is the graph of a function `B` in the spherical chart. The unit normal
used in the definition of the outer sheets is the upward unit normal of this graph.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- At the mark the unit normal of the annulus is the vertical direction of the chart. -/
theorem frame_normal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    articleAnnulusInverseFrameLinear c θ 0 (annulusNormal (Real.artanh c) θ) =
      sphereChartVertical := by
  have e : articleAnnulusInverseFrameLinear c θ 0 (annulusNormal (Real.artanh c) θ) =
      (articleAnnulusHalfCenterFrame c θ 0).symm (annulusNormal (Real.artanh c) θ) := rfl
  rw [e,articleAnnulusHalfCenterFrame_inverse_apply]
  have q : 0 < 1-c^2 := by nlinarith
  have hs := Real.sq_sqrt q.le
  have hplus : 1+c ≠ 0 := by positivity
  let m := articleAnnulusBoundaryChartDisplacement c
  have hm : m^2/4 = (1-c)/(1+c) := by
    dsimp [m,articleAnnulusBoundaryChartDisplacement]
    field_simp
    rw [hs]; ring
  have hd : 1+m^2/4 = 2/(1+c) := by rw [hm]; field_simp; ring
  have h₁ : articleHalfRecenteringCandidateFirst m = c := by
    unfold articleHalfRecenteringCandidateFirst
    rw [hd,hm]; field_simp; ring
  have h₂ : articleHalfRecenteringCandidateSine m = Real.sqrt (1-c^2) := by
    unfold articleHalfRecenteringCandidateSine
    rw [hd]; simp only [m,articleAnnulusBoundaryChartDisplacement]; field_simp
  have mem : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hc1⟩
  have t : Real.tanh (Real.artanh c) = c := Real.tanh_artanh mem
  have ch : (Real.cosh (Real.artanh c))⁻¹ = Real.sqrt (1-c^2) := by
    rw [Real.cosh_artanh mem]; simp
  have sc := Real.sin_sq_add_cos_sq θ
  have rot : articleAnnulusAzimuthRotation ((-θ : ℝ) : Real.Angle) (annulusNormal (Real.artanh c) θ) =
      WithLp.toLp 2 ![-Real.sqrt (1-c^2),0,c] := by
    ext i
    fin_cases i
    · simp [articleAnnulusAzimuthRotation,annulusNormal,ch]
      linear_combination -Real.sqrt (1-c^2)*sc
    · simp [articleAnnulusAzimuthRotation,annulusNormal,ch]; ring
    · simp [articleAnnulusAzimuthRotation,annulusNormal,t]
  rw [rot]
  change articleHalfRecenteringQTranspose m 0 _ = _
  ext i
  fin_cases i <;>
    simp [articleHalfRecenteringQTranspose,articleHalfRecenteringQColumn0,
      articleHalfRecenteringQColumn1,articleHalfRecenteringQColumn2,articleHalfRecenteringQMeridian,
      h₁,h₂,sphereChartXAxis,sphereChartVertical,PiLp.inner_apply,Fin.sum_univ_three] <;> nlinarith

/-- The unit normal is Lipschitz in the native coordinates. -/
theorem normal_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (0:ℝ) 4, ∀ θ : ℝ, ∀ w : Plane, ‖w‖ ≤ 1 →
    ‖annulusNormal (T+w.1) (θ+w.2)-annulusNormal T θ‖ ≤ C*‖w‖ := by
  let N : Plane → ExteriorAmbient := fun q => annulusNormal q.1 q.2
  have sN : ContDiff ℝ ∞ N := by
    have := contDiff_iff_contDiffAt.mpr fun p => (AnnulusGraph.global_phase_smooth (4/5) p).snd
    exact this
  -- rotation invariance reduces the angle to a compact interval
  let S := Icc (-1:ℝ) 5 ×ˢ Icc (-1:ℝ) (2*Real.pi+1)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have cS : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (sN.continuous_fderiv (by simp)).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro T hT θ w hw
  obtain ⟨n,φ,hφ,rfl⟩ : ∃ (n : ℤ) (φ : ℝ), φ ∈ Icc (0:ℝ) (2*Real.pi) ∧ θ = φ+n*(2*Real.pi) := by
    have p : (0:ℝ) < 2*Real.pi := by positivity
    refine ⟨toIcoDiv p 0 θ,toIcoMod p 0 θ,?_,?_⟩
    · have := toIcoMod_mem_Ico p 0 θ
      rw [zero_add] at this; exact ⟨this.1,this.2.le⟩
    · have := toIcoMod_add_toIcoDiv_zsmul p 0 θ
      rw [zsmul_eq_mul] at this; exact this.symm
  have per (t x : ℝ) : annulusNormal t (x+n*(2*Real.pi)) = annulusNormal t x := by
    unfold annulusNormal
    rw [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  rw [per,show φ+n*(2*Real.pi)+w.2 = (φ+w.2)+n*(2*Real.pi) by ring,per]
  have h₁ := (norm_fst_le w).trans hw
  have h₂ := (norm_snd_le w).trans hw
  rw [Real.norm_eq_abs,abs_le] at h₁ h₂
  have a : ((T,φ) : Plane) ∈ S := ⟨⟨by linarith [hT.1],by linarith [hT.2]⟩,⟨by linarith [hφ.1],by linarith [hφ.2]⟩⟩
  have b : ((T+w.1,φ+w.2) : Plane) ∈ S :=
    ⟨⟨by linarith [hT.1],by linarith [hT.2]⟩,⟨by linarith [hφ.1],by linarith [hφ.2]⟩⟩
  have := cS.norm_image_sub_le_of_norm_fderiv_le (f := N)
    (fun x _ => sN.differentiable (by simp) x) (fun x hx => (hC x hx).trans (le_abs_self C)) a b
  refine this.trans ?_
  have e : ((T+w.1,φ+w.2) : Plane)-(T,φ) = w := by ext <;> simp
  rw [e]
  nlinarith [norm_nonneg w]

/-- The time of the mark stays in a fixed window along the critical branch. -/
theorem mark_time {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/2) :
    Real.artanh (realizationCriticalParameter d) ∈ Icc (0:ℝ) 4 := by
  have hc : 1/2 ≤ realizationCriticalParameter d := realizationCriticalParameter_ge_half hd1
  have hc1 : realizationCriticalParameter d ≤ 3/4 := by
    have h : realizationCriticalParameter d^2 = (1-d)/2 := by
      unfold realizationCriticalParameter
      rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
    nlinarith
  set c := realizationCriticalParameter d
  have mem : c ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [Real.artanh_eq_half_log mem]
  have q : 1 ≤ (1+c)/(1-c) := by rw [le_div_iff₀ (by linarith)]; linarith
  have q' : (1+c)/(1-c) ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h₁ := Real.log_nonneg q
  have h₂ := Real.log_le_sub_one_of_pos (by linarith : 0 < (1+c)/(1-c))
  exact ⟨by linarith,by linarith⟩

/-- **The annulus normal is the upward graph normal** in the chart of the mark. The size of the
neighbourhood depends only on the linear bound `K` of the middle graph. -/
theorem marked_normal {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let L := articleAnnulusInverseFrameLinear c φ.toReal 0
      ∀ B : Plane → ℝ, ContDiffOn ℝ ∞ B (ball 0 r) → (∀ x ∈ ball (0:Plane) r, |B x| ≤ K*‖x‖) →
        (∀ x ∈ ball (0:Plane) r, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
          nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x) →
        ∀ x : EPlane, ‖x‖ < δ → ∀ w : Plane, ‖w‖ ≤ 4*‖((x 0,x 1) : Plane)‖ →
          nativeBoundaryHorizontal c φ.toReal w = (x 0,x 1) →
          let Bt := fun x : EPlane => B (x 0,x 1)
          let Y := AuxGraph.emb x (Bt x)
          0 < sphereChartDenom Y ∧
          L (annulusPosition c (Real.artanh c+w.1) (φ.toReal+w.2)) = sphereChart Y ∧
          L (annulusNormal (Real.artanh c+w.1) (φ.toReal+w.2)) =
            sphereChartGraphNormal Y sphereChartHorizontalInclusion sphereChartVertical
              (AuxGraph.grad Bt x) := by
  obtain ⟨C,hC,lip⟩ := normal_lipschitz
  obtain ⟨δ₁,h₁,inv⟩ := inverse_smooth
  obtain ⟨ε,hε,inj⟩ := criticalBranch_native_horizontal_uniform_injective
  have cd : ContinuousAt (fderiv ℝ sphereChart) (0:ExteriorAmbient) :=
    ((sphereChart_contDiffAt_of_denom_ne (0:ExteriorAmbient) (by simp [sphereChartDenom])).fderiv_right
      (m := 0) (by simp)).continuousAt
  obtain ⟨η,hη,near⟩ := Metric.continuousAt_iff.mp cd (1/4) (by norm_num)
  rw [sphereChart_fderiv_zero] at near
  let δ := min (min r δ₁) (min (ε/4) (min (min η 1/(2*(1+K))) (min (1/4) (1/(16*C)))))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro d hd hd1 φ c L B sB bB hB x hx w hw hwx Bt Y
  simp only [δ,lt_min_iff] at hx
  obtain ⟨⟨x₁,x₂⟩,x₃,x₄,x₅,x₆⟩ := hx
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  let p : EPlane →L[ℝ] Plane := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have np (x : EPlane) : ‖p x‖ ≤ ‖x‖ := max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)
  have hp (y : EPlane) (hy : ‖y‖ < r) : p y ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff]; exact (np y).trans_lt hy
  choose! W hW using hB
  have ew : w = W (p x) := by
    refine inj d hd hd1 φ ?_ ?_ (hwx.trans (hW _ (hp x x₁)).2.1.symm) <;> rw [mem_ball_zero_iff]
    · have h : ‖((x 0,x 1) : Plane)‖ ≤ ‖x‖ := np x
      exact hw.trans_lt (by linarith)
    · exact (hW _ (hp x x₁)).1.trans_lt (by linarith [np x])
  have nx : ∀ᶠ y in 𝓝 (p x), y ∈ ball (0:Plane) r := isOpen_ball.mem_nhds (hp x x₁)
  have sW : ContDiffAt ℝ ∞ W (p x) := inv d hd hd1 φ W (p x) ((np x).trans_lt x₂)
    (nx.mono fun y hy => ⟨(hW y hy).1,(hW y hy).2.1⟩)
  -- the size of the chart point
  have nY : ‖Y‖ < min η 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(1+K))).mp x₄
    have b := bB (p x) (hp x x₁)
    have : ‖Y‖ ≤ ‖x‖+|Bt x| := by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    have b' : |Bt x| ≤ K*‖x‖ := b.trans (mul_le_mul_of_nonneg_left (np x) hK)
    have : 0 ≤ (1+K)*‖x‖ := by positivity
    nlinarith
  have dY : 0 < sphereChartDenom Y :=
    sphereChartDenom_pos_of_norm_lt_one _ (nY.trans_le (min_le_right _ _))
  let P := place L 0 c
  have eP (q : Plane) : P q = L (annulusPosition c q.1 q.2) := add_zero _
  let q0 : Plane := (Real.artanh c,φ.toReal)
  have pos (y : EPlane) (hy : ‖y‖ < r) : P (q0+W (p y)) = sphereChart (AuxGraph.emb y (Bt y)) := by
    obtain ⟨w₁,w₂,w₃⟩ := hW _ (hp y hy)
    obtain ⟨g₁,g₂⟩ := graph_point hc.1 hc.2 w₁ w₂ w₃
    have ey : AuxGraph.emb y (Bt y) = WithLp.toLp 2 ![(p y).1,(p y).2,B (p y)] := by
      ext i
      fin_cases i <;>
        simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical,p,Bt]
    rw [ey,← g₂,sphereChart_rightInverse _ g₁]
    unfold P framed place
    rfl
  have iso (u v : ExteriorAmbient) : inner ℝ (L u) (L v) = inner ℝ u v := by
    let L' := ((articleHalfRecenteringQTransposeLinearIsometryEquiv
      (articleAnnulusBoundaryChartDisplacement c) 0).toLinearIsometry.comp
        (articleAnnulusAzimuthRotationLinearIsometryEquiv (φ.toReal : Real.Angle)).symm.toLinearIsometry)
    exact L'.inner_map_map u v
  have ortho (q v : Plane) : inner ℝ (L (annulusNormal q.1 q.2)) (fderiv ℝ P q v) = 0 := by
    have sp : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
    have t : fderiv ℝ P q (1,0) = L (annulusTimeVector c q.1 q.2) := place_time L 0 c q
    have a : fderiv ℝ P q (0,1) = L (annulusAngleVector c q.1 q.2) := place_angle L 0 c q
    rw [sp,map_add,map_smul,map_smul,t,a,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      iso,iso,annulusNormal_inner_time hc.1 hc.2,annulusNormal_inner_angle hc.1 hc.2]
    ring
  rw [ew]
  refine ⟨dY,(eP (q0+W (p x))).symm.trans (pos x x₁),?_⟩
  refine sphereChartGraphNormal_unique Y (AuxGraph.grad Bt x) _ dY ?_ ?_ ?_
  · have h : inner ℝ (L (annulusNormal (Real.artanh c+(W (p x)).1) (φ.toReal+(W (p x)).2)))
        (L (annulusNormal (Real.artanh c+(W (p x)).1) (φ.toReal+(W (p x)).2))) = 1 := by
      rw [iso]; exact annulusNormal_unit _ _
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  · -- the orientation
    have nL (u : ExteriorAmbient) : ‖L u‖ = ‖u‖ := by
      have h := iso u u
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    have w1 : ‖W (p x)‖ ≤ 4*‖x‖ := (hW _ (hp x x₁)).1.trans (by linarith [np x])
    have l := lip _ (mark_time hd hd1) φ.toReal (W (p x)) (by linarith)
    let a := L (annulusNormal (Real.artanh c+(W (p x)).1) (φ.toReal+(W (p x)).2))
    let e := sphereChartVertical
    let b := fderiv ℝ sphereChart Y e
    have ha : ‖a-e‖ ≤ 1/4 := by
      have h : a-e = L (annulusNormal (Real.artanh c+(W (p x)).1) (φ.toReal+(W (p x)).2)-
          annulusNormal (Real.artanh c) φ.toReal) := by
        rw [map_sub,frame_normal hc.1 hc.2]
      rw [h,nL]
      have h₆ := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp x₆
      refine l.trans ((mul_le_mul_of_nonneg_left w1 hC.le).trans (by linarith))
    have ne : ‖e‖ = 1 := sphereChartVertical_norm
    have hb : ‖b-e‖ ≤ 1/4 := by
      have h := near (x := Y) (by rw [dist_zero_right]; exact nY.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at h
      have := (fderiv ℝ sphereChart Y-ContinuousLinearMap.id ℝ ExteriorAmbient).le_opNorm e
      rw [ne,mul_one] at this
      exact this.trans h.le
    have sp : inner ℝ a b = 1+inner ℝ e (b-e)+inner ℝ (a-e) e+inner ℝ (a-e) (b-e) := by
      have : inner ℝ e e = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,ne]; norm_num
      simp only [inner_sub_left,inner_sub_right,this]; ring
    have i₁ := (abs_le.mp (abs_real_inner_le_norm e (b-e))).1
    have i₂ := (abs_le.mp (abs_real_inner_le_norm (a-e) e)).1
    have i₃ := (abs_le.mp (abs_real_inner_le_norm (a-e) (b-e))).1
    rw [ne] at i₁ i₂
    change 0 ≤ inner ℝ a b
    have i₄ : ‖a-e‖*‖b-e‖ ≤ 1/4*(1/4) := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
    rw [sp]; linarith
  · intro v
    have sBt : ContDiffAt ℝ ∞ Bt x := ContDiffAt.comp (g := B) (f := p) x
      (sB.contDiffAt (isOpen_ball.mem_nhds (hp x x₁))) p.contDiff.contDiffAt
    have dB := (sBt.differentiableAt (by simp)).hasFDerivAt
    have d₁ : HasFDerivAt (fun y => AuxGraph.emb y (Bt y))
        (sphereChartHorizontalInclusion.toContinuousLinearMap+
          (fderiv ℝ Bt x).smulRight sphereChartVertical) x :=
      (sphereChartHorizontalInclusion.toContinuousLinearMap.hasFDerivAt).add (dB.smul_const _)
    have d₂ := ((sphereChart_contDiffAt_of_denom_ne Y dY.ne').differentiableAt (by simp)).hasFDerivAt.comp x d₁
    have dW : HasFDerivAt (fun y : EPlane => q0+W (p y)) ((fderiv ℝ W (p x)).comp p) x :=
      (HasFDerivAt.comp (g := W) (f := p) x (sW.differentiableAt (by simp)).hasFDerivAt
        p.hasFDerivAt).const_add q0
    have d₃ := HasFDerivAt.comp (g := P) (f := fun y : EPlane => q0+W (p y)) x
      ((place_smooth L 0 c).differentiable (by simp) (q0+W (p x))).hasFDerivAt dW
    have ev : (sphereChart ∘ fun y => AuxGraph.emb y (Bt y)) =ᶠ[𝓝 x] P ∘ fun y : EPlane => q0+W (p y) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr x₁)] with y hy
      exact (pos y (mem_ball_zero_iff.mp hy)).symm
    have dd := d₂.unique (d₃.congr_of_eventuallyEq ev)
    have h := congrArg (fun T : EPlane →L[ℝ] ExteriorAmbient => T v) dd
    have g : inner ℝ (AuxGraph.grad Bt x) v = fderiv ℝ Bt x v := by
      rw [AuxGraph.grad_spec]; rfl
    rw [g]
    exact (congrArg (inner ℝ _) h).trans (ortho (q0+W (p x)) _)

end SteklovLean.Realization.Finite.InitialError
