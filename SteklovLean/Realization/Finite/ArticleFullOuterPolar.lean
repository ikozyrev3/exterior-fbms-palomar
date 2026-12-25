module

public import SteklovLean.Realization.Finite.ArticleFullOuterBand
public import SteklovLean.Realization.Finite.ArticleSeamDescent

@[expose] public section

noncomputable section
open Set Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {ρ : ℝ}

theorem fullRay_radius {s : ℝ} (hs : 0 < s) (φ : Real.Angle) :
    physicalRadiusFlatDisplacement (fullRay s φ) = s := by
  change Real.sqrt (articlePregluingRadiusSq (fullRay s φ)) = s
  rw [fullRay_square,Real.sqrt_sq hs.le]

def fullBandPolar (hp : 0 < ρ) (p : seamHalf × Real.Angle) : fullOuterBand ρ :=
  ⟨fullRay (4*ρ+p.1.val*(ρ/8)) p.2,by
    have ht := mul_nonneg p.1.property.1 (show 0 ≤ ρ/8 by positivity)
    change physicalRadiusFlatDisplacement _ ∈ Ico _ _
    rw [fullRay_radius (by linarith)]
    exact ⟨by linarith,by linarith [mul_lt_mul_of_pos_right p.1.property.2 hp]⟩⟩

theorem fullBandPolar_open (hp : 0 < ρ) : IsOpenEmbedding (fullBandPolar hp) := by
  let R (y : fullOuterBand ρ) := physicalRadiusFlatDisplacement y.val
  have pos (y) : 0 < R y := (by linarith : 0 < 4*ρ).trans_le y.property.1
  let z (y : fullOuterBand ρ) : ℂ := ⟨y.val.1,y.val.2⟩
  have cz : Continuous z := by
    have eq : z = fun y => (y.val.1 : ℂ) + y.val.2 * Complex.I := by
      funext y
      apply Complex.ext <;> simp [z]
    rw [eq]
    fun_prop
  have ca : Continuous (fun y : fullOuterBand ρ => fullAngle y.val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ne : z y ≠ 0 := by
      intro e
      have h := pos y
      have e₁ : y.val.1 = 0 := congrArg Complex.re e
      have e₂ : y.val.2 = 0 := congrArg Complex.im e
      simp [R,physicalRadiusFlatDisplacement,e₁,e₂] at h
    exact (Complex.continuousAt_arg_coe_angle ne).comp cz.continuousAt
  let g (y : fullOuterBand ρ) := ((R y - 4*ρ)/(ρ/8),fullAngle y.val)
  have cr : Continuous R := physicalRadiusFlatDisplacement_continuous.comp continuous_subtype_val
  have cg : Continuous g := ((cr.sub continuous_const).div_const _).prodMk ca
  have eq : g ∘ fullBandPolar hp = Prod.map Subtype.val id := by
    funext p
    have ht := mul_nonneg p.1.property.1 (show 0 ≤ ρ/8 by positivity)
    have hs : 0 < 4*ρ+p.1.val*(ρ/8) := by linarith
    simp only [Function.comp_apply,g,R,fullBandPolar,fullRay_radius hs,fullAngle_ray hs,
      add_sub_cancel_left,mul_div_cancel_right₀ _ (by positivity : ρ/8 ≠ 0),Prod.map,id]
  have he : IsEmbedding (fullBandPolar hp) := by
    apply IsEmbedding.of_comp _ cg
    · rw [eq]
      exact IsEmbedding.subtypeVal.prodMap IsEmbedding.id
    unfold fullBandPolar fullRay
    have co := Real.Angle.continuous_cos
    have si := Real.Angle.continuous_sin
    fun_prop
  apply he.isOpenEmbedding_of_surjective
  intro y
  let t := (R y - 4*ρ)/(ρ/8)
  have ht : t ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr y.property.1) (by positivity),?_⟩
    apply (div_lt_iff₀ (by positivity : 0 < ρ/8)).mpr
    unfold R
    linarith [y.property.2]
  refine ⟨(⟨t,ht⟩,fullAngle y.val),Subtype.ext ?_⟩
  change fullRay (4*ρ + t*(ρ/8)) (fullAngle y.val) = y.val
  rw [show 4*ρ+t*(ρ/8) = R y by unfold t; rw [div_mul_cancel₀ _ (by positivity),add_sub_cancel]]
  exact fullRay_angle y.val

end SteklovLean.Realization.Finite.BridgeScale
