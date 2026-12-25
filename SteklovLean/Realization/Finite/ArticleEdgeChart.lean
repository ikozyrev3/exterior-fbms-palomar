module

public import SteklovLean.Realization.Finite.ArticleRimEndpoints
public import SteklovLean.Realization.Finite.BoundaryCriticalUniformChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Linearization of the angular coordinate of the auxiliary exponential
in the actual boundary frame, jointly in angle and scalar height. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph (normalPhase endpoint endpoint_germ)

private abbrev Mark := (ℝ × ℝ) × (ℝ × ℝ)
private abbrev Plane := ℝ × ℝ

def edgePhase (z : Mark × Plane) :=
  normalPhase z.1.1.1 (z.1.2.1,z.1.2.2+z.2.1)

def edgeChart (z : Mark × Plane) : Plane :=
  let c := z.1.1.1
  let X := endpoint (edgePhase z,z.2.2)
  ((sphereChartInverse (articleAnnulusInverseFrameLinear c z.1.1.2 0 X)).ofLp 1,c*z.2.2)

def edgeMark (c θ : ℝ) : Mark := ((c,θ),(Real.artanh c,θ))

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)

include hc hc1 in
theorem boundary_endpoint (θ : ℝ) :
    let p := normalPhase c (Real.artanh c,θ)
    ContDiffAt ℝ ∞ endpoint (p,0) ∧ endpoint (p,0) = p.1 ∧
      HasDerivAt (fun t => endpoint (p,t)) p.2 0 := by
  have h := annulus_boundary_norm_sq hc hc1 θ
  have hn := annulusNormal_unit (Real.artanh c) θ
  rw [real_inner_self_eq_norm_sq] at h hn
  exact endpoint_germ (by dsimp [normalPhase]; nlinarith [norm_nonneg (annulusPosition c (Real.artanh c) θ)])
    (by dsimp [normalPhase]; nlinarith)
    (by dsimp [normalPhase]; nlinarith)

include hc hc1 in
theorem edgePhase_smooth (θ : ℝ) :
    ContDiffAt ℝ ∞ edgePhase (edgeMark c θ,0) := by
  let x := (edgeMark c θ,(0 : Plane))
  have hs : 1-c^2 ≠ 0 := by nlinarith
  have hp : 0 < (1+c)/(1-c) := div_pos (by linarith) (by linarith)
  have hart : ContDiffAt ℝ ∞ (fun z : Mark × Plane => Real.artanh z.1.1.1) x := by
    unfold Real.artanh
    apply ContDiffAt.log
    · apply ContDiffAt.sqrt
      · apply ContDiffAt.div
        · fun_prop
        · fun_prop
        · change 1-c ≠ 0; linarith
      · exact hp.ne'
    · exact (Real.sqrt_pos.mpr hp).ne'
  have hsq : ContDiffAt ℝ ∞ (fun z : Mark × Plane => Real.sqrt (1-z.1.1.1^2)) x :=
    (show ContDiffAt ℝ ∞ (fun z : Mark × Plane => 1-z.1.1.1^2) x by fun_prop).sqrt hs
  change ContDiffAt ℝ ∞ _ x
  unfold edgePhase normalPhase
  apply ContDiffAt.prodMk
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,neckScale] <;>
      fun_prop (disch := assumption)
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusNormal,Real.tanh_eq_sinh_div_cosh] <;>
      fun_prop (disch := exact (Real.cosh_pos _).ne')

private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

include hc hc1 in
theorem edgeChart_smooth (θ : ℝ) :
    ContDiffAt ℝ ∞ edgeChart (edgeMark c θ,0) := by
  let x := (edgeMark c θ,(0 : Plane))
  let A := fun z : Mark × Plane => endpoint (edgePhase z,z.2.2)
  have hx : edgePhase x = normalPhase c (Real.artanh c,θ) := by simp [edgePhase,x,edgeMark]
  have hA : ContDiffAt ℝ ∞ A x := by
    have he : ContDiffAt ℝ ∞ endpoint (edgePhase x,x.2.2) := by
      rw [hx]; exact (boundary_endpoint hc hc1 θ).1
    exact he.comp x ((edgePhase_smooth hc hc1 θ).prodMk (by fun_prop :
      ContDiffAt ℝ ∞ (fun z : Mark × Plane => z.2.2) x))
  have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hc hc1).comp x
    (show ContDiffAt ℝ ∞ (fun z : Mark × Plane => z.1.1.1) x by fun_prop)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun z : Mark × Plane => -z.1.1.2) x by fun_prop).prodMk hA)
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp x
    ((hm.prodMk (show ContDiffAt ℝ ∞ (fun _ : Mark × Plane => (0:ℝ)) x by fun_prop)).prodMk hR)
  let W := fun z : Mark × Plane => articleAnnulusInverseFrameLinear z.1.1.1 z.1.1.2 0 (A z)
  have hW : ContDiffAt ℝ ∞ W x := by
    simp only [W,articleAnnulusInverseFrameLinear_apply,articleAnnulusHalfCenterFrame_inverse_apply]
    exact hQ
  have he : W x = sphereChartXAxis := by
    unfold W A
    rw [hx]
    change articleAnnulusInverseFrameLinear c θ 0 (endpoint (_,0)) = _
    rw [(boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
    exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (W x) := by
    rw [he]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).of_le (by simp)
  have hh := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp x
    (hi.comp x hW)
  exact hh.prodMk (show ContDiffAt ℝ ∞ (fun z : Mark × Plane => z.1.1.1*z.2.2) x by fun_prop)

include hc hc1 in
theorem edgeChart_linear (θ : ℝ) :
    horizontalPartialDerivative edgeChart (edgeMark c θ,0) =
      c • ContinuousLinearMap.id ℝ Plane := by
  let F := fun w : Plane => edgeChart (edgeMark c θ,w)
  have hf : ContDiffAt ℝ ∞ F 0 := (edgeChart_smooth hc hc1 θ).comp (0 : Plane)
    (show ContDiffAt ℝ ∞ (fun w : Plane => (edgeMark c θ,w)) 0 by fun_prop)
  have hder := (hf.differentiableAt (by simp)).hasFDerivAt
  let T := Real.artanh c
  let L := articleAnnulusInverseFrameLinear c θ 0
  let P := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  have h₁ : fderiv ℝ F 0 (1,0) = (c,0) := by
    have hpath : HasDerivAt (fun s : ℝ => ((s,0) : Plane)) (1,0) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    apply (hder.comp_hasDerivAt (f := fun s : ℝ => ((s,0):Plane)) 0 hpath).unique
    have he : (F ∘ fun s : ℝ => ((s,0):Plane)) =
        fun s => (P (articleActualAnnulusChart c θ 0 T (θ+s)), (0:ℝ)) := by
      funext s
      change ((sphereChartInverse (L (endpoint (normalPhase c (T,θ+s),0)))).ofLp 1,c*0) = _
      rw [(boundary_endpoint hc hc1 (θ+s)).2.1,mul_zero]
      rfl
    rw [he]
    have hb := articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ
    have hshift := (show HasDerivAt (fun φ => articleActualAnnulusChart c θ 0 T φ)
      (c • EuclideanSpace.single 1 1) (θ+0) by simpa using hb).comp_const_add θ 0
    have hu := P.hasFDerivAt.comp_hasDerivAt 0 hshift
    have he' : P (c • EuclideanSpace.single 1 1) = c := by simp [P]
    rw [he'] at hu
    exact hu.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have h₂ : fderiv ℝ F 0 (0,1) = (0,c) := by
    have hpath : HasDerivAt (fun s : ℝ => ((0,s) : Plane)) (0,1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
    apply (hder.comp_hasDerivAt (f := fun s : ℝ => ((0,s):Plane)) 0 hpath).unique
    let Z := fun s : ℝ => endpoint (normalPhase c (T,θ),s)
    have he : (F ∘ fun s : ℝ => ((0,s):Plane)) =
        fun s => (P (sphereChartInverse (L (Z s))),c*s) := by
      funext s
      change ((sphereChartInverse (L (endpoint (normalPhase c (T,θ+0),s)))).ofLp 1,c*s) = _
      rw [add_zero]
      rfl
    rw [he]
    have hz : L (Z 0) = sphereChartXAxis := by
      unfold Z L
      rw [(boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
      exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
    have hi : HasFDerivAt sphereChartInverse (ContinuousLinearMap.id ℝ ExteriorAmbient)
        ((L ∘ Z) 0) := by
      rw [Function.comp_apply,hz,← sphereChartInverse_fderiv_XAxis]
      exact ((sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).differentiableAt
        (by simp)).hasFDerivAt
    have hn : P (L (annulusNormal T θ)) = 0 := by
      let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm.trans
        (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
      have h : inner ℝ (L (annulusNormal T θ)) (L (annulusAngleVector c T θ)) = 0 :=
        (R.inner_map_map _ _).trans (annulusNormal_inner_angle hc hc1 T θ)
      have ha := (articleActualAnnulusChart_angle_hasDerivAt hc hc1 θ 0).unique
        (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 θ)
      change L (annulusAngleVector c T θ) = _ at ha
      rw [ha,inner_smul_right,EuclideanSpace.inner_single_right] at h
      simpa [P,hc.ne'] using h
    have hu := P.hasFDerivAt.comp_hasDerivAt 0 (hi.comp_hasDerivAt 0
      (L.hasFDerivAt.comp_hasDerivAt 0 (boundary_endpoint hc hc1 θ).2.2))
    change HasDerivAt _ (P (L (annulusNormal T θ))) _ at hu
    rw [hn] at hu
    exact hu.prodMk (by simpa using (hasDerivAt_id (0:ℝ)).const_mul c)
  change fderiv ℝ F 0 = _
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • ((1,0):Plane)+w.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,map_smul,h₁,h₂]
  ext <;> simp [mul_comm]

def edgeCoord (c : ℝ) (θ : Real.Angle) (Z : ExteriorAmbient) :=
  (sphereChartInverse (rimFrame c θ Z)).ofLp 1

open FraserSargentProperEmbedding (HalfCylinder)

theorem edgeChart_graph (c : ℝ) (θ : Real.Angle) (s : ℝ)
    (f : HalfCylinder (Real.artanh c) → ℝ) :
    let q := angularRay (boundaryCylinderPoint c θ) s
    (edgeChart (edgeMark c θ.toReal,(s,f q))).1 = edgeCoord c θ (outerSheet c f q) := by
  intro q
  have eq : q = (q.1,((θ.toReal+s : ℝ) : AddCircle (2*Real.pi))) := by
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _]
    rfl
  have h : (annulusCylinderPosition c q,articleAnnulusCylinderNormal c q) =
      normalPhase c (Real.artanh c,θ.toReal+s) := by
    rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = edgeCoord c θ (endpoint ((annulusCylinderPosition c q,
    articleAnnulusCylinderNormal c q),f q))
  rw [h]
  rfl

theorem uniform_edgeChart :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1/2 →
      let c := realizationCriticalParameter d
      ∀ (θ : Real.Angle) (x y : ℝ × ℝ), ‖x‖ < ε → ‖y‖ < ε →
      |y.2-x.2| ≤ |y.1-x.1| →
      |y.1-x.1| / 4 ≤ |(edgeChart (edgeMark c θ.toReal,y)).1 -
        (edgeChart (edgeMark c θ.toReal,x)).1| := by
  let K := (fun z : Mark => (z,(0:Plane))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,H⟩ := uniform_horizontal_linearization edgeChart
    (fun z => z.1.1) continuous_fst.fst K hK (m := 1/2) (by norm_num)
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      exact edgeChart_smooth hc hc1 a)
    (by
      rintro _ ⟨⟨⟨c,a⟩,q⟩,hz,rfl⟩
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      dsimp at hq
      subst q
      exact edgeChart_linear hc hc1 a)
    (by rintro _ ⟨z,hz,rfl⟩; exact (criticalBoundaryMarks_valid hz).2.2.2)
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 c θ x y hx hy hxy
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hcsq : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  let z := edgeMark c θ.toReal
  have hz : z ∈ criticalBoundaryMarks :=
    ⟨(c,θ.toReal),⟨⟨hc,hchi⟩,abs_le.mp (Real.Angle.abs_toReal_le_pi θ)⟩,rfl⟩
  have h := H (z,0) ⟨z,hz,rfl⟩ x (by simpa [mem_ball] using hx)
    y (by simpa [mem_ball] using hy)
  have hh := (norm_fst_le _).trans h
  change ‖(edgeChart (z,y)).1 - (edgeChart (z,x)).1 - c*(y.1-x.1)‖ ≤ 1/2/2*‖y-x‖ at hh
  have hn : ‖y-x‖ = |y.1-x.1| := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_eq_left hxy]
  rw [hn,Real.norm_eq_abs] at hh
  have hu := abs_sub_abs_le_abs_sub (c*(y.1-x.1)) ((edgeChart (z,y)).1-(edgeChart (z,x)).1)
  rw [abs_sub_comm (c*(y.1-x.1)),abs_mul,abs_of_nonneg (by linarith : 0 ≤ c)] at hu
  change _ ≤ |(edgeChart (z,y)).1 - (edgeChart (z,x)).1|
  linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (y.1-x.1))]

end SteklovLean.Realization.Finite.BridgeScale
