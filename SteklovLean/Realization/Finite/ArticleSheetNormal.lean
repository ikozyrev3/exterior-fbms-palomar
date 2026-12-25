module

public import SteklovLean.Realization.Finite.ArticleNormalPieces
public import SteklovLean.Realization.Finite.ArticleSheetGraphRegular

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A continuous unit normal of a whole sheet over the annulus. -/
noncomputable section
open Set Filter Topology Metric Asymptotics
open scoped ContDiff InnerProductSpace Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ
open FraserSargentProperEmbedding (HalfCylinder)
variable {c : ℝ}

/-- `Φ` is a regular extension of the sheet of `f` near the lifted point `y₀`. -/
structure sheetExt (f : HalfCylinder (Real.artanh c) → ℝ) (y₀ : ℝ × ℝ) (Φ : ℝ × ℝ → ExteriorAmbient) : Prop where
  smooth_top : ContDiffAt ℝ ∞ Φ y₀
  extends_ : ∀ᶠ y : ℝ × ℝ in 𝓝 y₀, ∀ h : Real.artanh c ≤ y.1,
    outerSheet c f (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = Φ y

theorem sheetExt.smooth {f : HalfCylinder (Real.artanh c) → ℝ} {y₀ : ℝ × ℝ}
    {Φ : ℝ × ℝ → ExteriorAmbient} (h : sheetExt f y₀ Φ) : ContDiffAt ℝ 6 Φ y₀ :=
  h.smooth_top.of_le (by simp)

/-- The sheet in lifted coordinates, continued constantly below the rim. -/
def sheetLift (f : HalfCylinder (Real.artanh c) → ℝ) (y : ℝ × ℝ) : ExteriorAmbient :=
  outerSheet c f (⟨max y.1 (Real.artanh c),mem_Ici.mpr (le_max_right _ _)⟩,(y.2 : AddCircle (2*Real.pi)))

/-- The half plane of lifted parameters. -/
def liftPlane (c : ℝ) : Set (ℝ × ℝ) := {y | Real.artanh c ≤ y.1}

theorem liftPlane_uniqueDiff (c : ℝ) : UniqueDiffOn ℝ (liftPlane c) := by
  have : liftPlane c = Ici (Real.artanh c) ×ˢ (univ : Set ℝ) := by
    ext y; simp [liftPlane]
  rw [this]
  exact (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ

def sheetDeriv (f : HalfCylinder (Real.artanh c) → ℝ) (y : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ExteriorAmbient :=
  fderivWithin ℝ (sheetLift f) (liftPlane c) y

theorem sheetExt.deriv {f : HalfCylinder (Real.artanh c) → ℝ} {y₀ : ℝ × ℝ} {Φ : ℝ × ℝ → ExteriorAmbient}
    (h : sheetExt f y₀ Φ) : ∀ᶠ y in 𝓝[liftPlane c] y₀, sheetDeriv f y = fderiv ℝ Φ y := by
  have h1 : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ 6 Φ y := h.smooth.eventually (by simp)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
    h.extends_.eventually_nhds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y e1 e2 hy
  have e : sheetLift f =ᶠ[𝓝[liftPlane c] y] Φ := by
    filter_upwards [e2.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz1
    rw [← hz hz1]
    unfold sheetLift
    congr 1
    exact Prod.ext (Subtype.ext (max_eq_left hz1)) rfl
  unfold sheetDeriv
  rw [e.fderivWithin_eq (e.self_of_nhdsWithin hy)]
  exact (e1.differentiableAt (by simp)).fderivWithin (liftPlane_uniqueDiff c y hy)

/-- The derivative does not depend on the lift of the angle. -/
theorem sheetDeriv_shift (f : HalfCylinder (Real.artanh c) → ℝ) {y z : ℝ × ℝ} (h1 : y.1 = z.1)
    (h2 : (y.2 : AddCircle (2*Real.pi)) = z.2) : sheetDeriv f y = sheetDeriv f z := by
  let a : Plane := y-z
  have ha : a.1 = 0 := sub_eq_zero.mpr h1
  have ha2 : (a.2 : AddCircle (2*Real.pi)) = 0 := by
    change ((y.2-z.2 : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [AddCircle.coe_sub,h2,sub_self]
  have per : (fun x => sheetLift f (x+a)) = sheetLift f := by
    funext x
    unfold sheetLift
    have e1 : (x+a).1 = x.1 := by rw [Prod.fst_add,ha,add_zero]
    have e2 : (((x+a).2 : ℝ) : AddCircle (2*Real.pi)) = x.2 := by
      rw [Prod.snd_add,AddCircle.coe_add,ha2,add_zero]
    simp only [e1,e2]
  have hs : a +ᵥ (liftPlane c) = (liftPlane c) := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change Real.artanh c ≤ (-a+x).1 ↔ _
    rw [Prod.fst_add,Prod.fst_neg,ha,neg_zero,zero_add]
    rfl
  have h := fderivWithin_comp_add_right (𝕜 := ℝ) (f := sheetLift f) (s := (liftPlane c)) (x := z) a
  rw [per,hs] at h
  unfold sheetDeriv
  rw [h]
  congr 1
  simp [a]

/-- Along a map converging to a point, the increments of an immersion are orthogonal
to the normal of its derivative up to higher order. -/
theorem immersion_normal {X : Type} {l : Filter X} {Φ : ℝ × ℝ → ExteriorAmbient}
    {y₀ : ℝ × ℝ} (hΦ : DifferentiableAt ℝ Φ y₀) (inj : Function.Injective (fderiv ℝ Φ y₀))
    {g : X → ℝ × ℝ} (hg : Tendsto g l (𝓝 y₀)) :
    (fun x => ⟪Φ (g x) - Φ y₀,unitCross (fderiv ℝ Φ y₀)⟫_ℝ) =o[l] fun x => Φ (g x) - Φ y₀ := by
  let D := fderiv ℝ Φ y₀
  obtain ⟨C,_,anti⟩ := D.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have small : (fun q => Φ q - Φ y₀ - D (q-y₀)) =o[𝓝 y₀] fun q => q-y₀ := hΦ.hasFDerivAt.isLittleO
  have lin : (fun q => q-y₀) =O[𝓝 y₀] fun q => D (q-y₀) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun q => ?_)
    have h := anti.le_mul_dist q y₀
    rw [dist_eq_norm,dist_eq_norm] at h
    rw [map_sub]
    exact h
  have big : (fun q => q-y₀) =O[𝓝 y₀] fun q => Φ q - Φ y₀ := by
    refine lin.trans ((small.trans_isBigO lin).right_isBigO_add.congr_right fun q => ?_)
    exact sub_add_cancel _ _
  have h : (fun q => ⟪Φ q - Φ y₀,unitCross D⟫_ℝ) =O[𝓝 y₀] fun q => Φ q - Φ y₀ - D (q-y₀) := by
    refine IsBigO.of_bound ‖unitCross D‖ (Eventually.of_forall fun q => ?_)
    have : ⟪Φ q - Φ y₀,unitCross D⟫_ℝ = ⟪Φ q - Φ y₀ - D (q-y₀),unitCross D⟫_ℝ := by
      rw [inner_sub_left _ (D (q-y₀)),unitCross_orthogonal,sub_zero]
    rw [this,mul_comm]
    exact norm_inner_le_norm _ _
  exact ((h.trans_isLittleO small).trans_isBigO big).comp_tendsto hg

theorem unitCross_continuousAt {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} (inj : Function.Injective D) :
    ContinuousAt unitCross D := by
  have h := crossOf_continuous.continuousAt (x := D)
  exact (h.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul h

/-- An embedded part of a sheet with regular injective extensions has a continuous
unit normal, given by the normalized cross product in any lifted coordinates. -/
theorem sheet_unitNormal {f : HalfCylinder (Real.artanh c) → ℝ} {K : Set (HalfCylinder (Real.artanh c))}
    (emb : IsEmbedding (K.domRestrict (outerSheet c f)))
    (reg : ∀ q ∈ K, ∃ Φ, sheetExt f (cylinderLift q q) Φ ∧
      Function.Injective (fderiv ℝ Φ (cylinderLift q q))) :
    ∃ ν, unitNormalOn (outerSheet c f '' K) ν ∧ ∀ q ∈ K, ∀ (y : ℝ × ℝ) (Φ : ℝ × ℝ → ExteriorAmbient),
      y.1 = q.1 → (y.2 : AddCircle (2*Real.pi)) = q.2 → sheetExt f y Φ →
      ν (outerSheet c f q) = unitCross (fderiv ℝ Φ y) := by
  let E := outerSheet c f
  let n : HalfCylinder (Real.artanh c) → ExteriorAmbient := fun q => unitCross (sheetDeriv f (cylinderLift q q))
  let ν := Function.extend (K.domRestrict E) (K.domRestrict n) (fun _ => 0)
  have val (q) (hq : q ∈ K) : ν (E q) = n q := emb.injective.extend_apply _ _ (⟨q,hq⟩ : K)
  have nhd {q : HalfCylinder (Real.artanh c)} (hq : q ∈ K) : 𝓝[E '' K] (E q) = map E (𝓝[K] q) := by
    have h := emb.map_nhds_eq ⟨q,hq⟩
    rw [range_domRestrict] at h
    change _ = 𝓝[E '' K] (E q) at h
    rw [← h,nhdsWithin_eq_map_subtype_coe hq,map_map]
    rfl
  have coe (q₀ q : HalfCylinder (Real.artanh c)) : ((cylinderLift q₀ q).2 : AddCircle (2*Real.pi)) = q.2 :=
    congrArg Prod.snd (cylinderLift_coe q₀ q)
  have mem (q₀ q : HalfCylinder (Real.artanh c)) : cylinderLift q₀ q ∈ (liftPlane c) := q.1.property
  have indep (q₀ q : HalfCylinder (Real.artanh c)) : n q = unitCross (sheetDeriv f (cylinderLift q₀ q)) := by
    unfold n
    rw [sheetDeriv_shift f (y := cylinderLift q q) (z := cylinderLift q₀ q) rfl ((coe q q).trans (coe q₀ q).symm)]
  have lim (q₀ : HalfCylinder (Real.artanh c)) : Tendsto (cylinderLift q₀) (𝓝 q₀) (𝓝 (cylinderLift q₀ q₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [cylinderLift_dist]
    exact tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have at_ {q₀ : HalfCylinder (Real.artanh c)} {Φ : Plane → ExteriorAmbient}
      (h : sheetExt f (cylinderLift q₀ q₀) Φ) :
      n q₀ = unitCross (fderiv ℝ Φ (cylinderLift q₀ q₀)) := by
    unfold n
    rw [h.deriv.self_of_nhdsWithin (mem q₀ q₀)]
  refine ⟨ν,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨q₀,hq,rfl⟩
    obtain ⟨Φ,h,inj⟩ := reg q₀ hq
    unfold ContinuousWithinAt
    rw [nhd hq,tendsto_map'_iff,val q₀ hq,at_ h]
    have hD : Tendsto (fderiv ℝ Φ) (𝓝 (cylinderLift q₀ q₀)) (𝓝 (fderiv ℝ Φ (cylinderLift q₀ q₀))) :=
      (h.smooth.fderiv_right (m := 5) (by norm_num)).continuousAt
    have h1 := ((unitCross_continuousAt inj).tendsto.comp hD).comp (lim q₀)
    refine (h1.mono_left (nhdsWithin_le_nhds (s := K))).congr' ?_
    have h2 : Tendsto (cylinderLift q₀) (𝓝[K] q₀) (𝓝[liftPlane c] (cylinderLift q₀ q₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(lim q₀).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall (mem q₀)⟩
    filter_upwards [h2.eventually h.deriv,eventually_mem_nhdsWithin] with q e hqK
    change unitCross (fderiv ℝ Φ (cylinderLift q₀ q)) = ν (E q)
    rw [val q hqK,indep q₀ q,e]
  · rintro _ ⟨q₀,hq,rfl⟩
    obtain ⟨Φ,h,inj⟩ := reg q₀ hq
    change ‖ν (E q₀)‖ = 1 ∧ normalAt (E '' K) (E q₀) (ν (E q₀))
    rw [val q₀ hq,at_ h]
    refine ⟨unitCross_norm inj,?_⟩
    unfold normalAt
    rw [nhd hq,isLittleO_map]
    have h1 := immersion_normal (h.smooth.differentiableAt (by simp)) inj
      ((lim q₀).mono_left (nhdsWithin_le_nhds (s := K)))
    have e : ∀ᶠ q in 𝓝 q₀, E q = Φ (cylinderLift q₀ q) := by
      filter_upwards [(lim q₀).eventually h.extends_] with q hq'
      rw [← hq' q.1.property,cylinderLift_coe]
    have e0 := e.self_of_nhds
    refine h1.congr' ?_ ?_
    · filter_upwards [e.filter_mono nhdsWithin_le_nhds] with q hq'
      simp only [Function.comp_apply,hq',e0]
    · filter_upwards [e.filter_mono nhdsWithin_le_nhds] with q hq'
      simp only [Function.comp_apply,hq',e0]
  · intro q hq y Φ h1 h2 h
    have hy : y ∈ (liftPlane c) := by
      change _ ≤ y.1
      rw [h1]
      exact q.1.property
    change ν (E q) = _
    rw [val q hq,← h.deriv.self_of_nhdsWithin hy]
    unfold n
    rw [sheetDeriv_shift f (y := cylinderLift q q) (z := y) h1.symm ((coe q q).trans h2.symm)]

/-- A linear isometry of space carries the unit normals of all parametrized planes to
the unit normals, up to one common sign. -/
theorem unitCross_isometry (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    ∃ d : ℝ, |d| = 1 ∧ ∀ D : ℝ × ℝ →L[ℝ] ExteriorAmbient,
      unitCross ((L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp D) =
        d • L (unitCross D) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let s := LinearMap.det (L.toLinearEquiv : ExteriorAmbient →ₗ[ℝ] ExteriorAmbient)
  have hs : s ≠ 0 := (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have triple (w u v : ExteriorAmbient) : ⟪w,articleAmbientCross u v⟫_ℝ = b.det ![w,u,v] := by
    rw [Module.Basis.det_apply,Matrix.det_fin_three]
    simp [b,articleAmbientCross,Module.Basis.toMatrix_apply,cross_apply,PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  have key (D : Plane →L[ℝ] ExteriorAmbient) :
      crossOf ((L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp D) =
        s • L (crossOf D) := by
    refine ext_inner_left ℝ fun x => ?_
    obtain ⟨w,rfl⟩ := L.surjective x
    rw [inner_smul_right,L.inner_map_map]
    unfold crossOf
    rw [triple w]
    change ⟪L w,articleAmbientCross (L (D (1,0))) (L (D (0,1)))⟫_ℝ = _
    rw [triple]
    have := Module.Basis.det_comp b (L.toLinearEquiv : ExteriorAmbient →ₗ[ℝ] ExteriorAmbient)
      ![w,D (1,0),D (0,1)]
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨|s|⁻¹ * s,by rw [abs_mul,abs_inv,abs_abs,inv_mul_cancel₀ (abs_ne_zero.mpr hs)],
    fun D => ?_⟩
  unfold unitCross
  rw [key,norm_smul,L.norm_map,Real.norm_eq_abs,map_smul,smul_smul,smul_smul,mul_inv]
  congr 1
  ring

end SteklovLean.Realization.Finite.BridgeScale
