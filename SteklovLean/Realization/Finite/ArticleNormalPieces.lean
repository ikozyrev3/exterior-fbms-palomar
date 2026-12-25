module

public import SteklovLean.Realization.Finite.ArticleContinuousNormal
public import SteklovLean.Realization.Finite.OrientedTangentNormal

@[expose] public section

/-! Continuous unit normals of embedded pieces: the normalized cross product of a
parametrization, and transport by conformal maps. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Descend a map along an embedded piece. -/
theorem exists_descend {V W : Type} [NormedAddCommGroup V] [TopologicalSpace W] [Inhabited W]
    {K : Set V} {f : V → ExteriorAmbient} (hf : IsEmbedding (K.domRestrict f)) {n : V → W}
    (hn : ContinuousOn n K) :
    ∃ ν : ExteriorAmbient → W, ContinuousOn ν (f '' K) ∧ ∀ p ∈ K, ν (f p) = n p := by
  let ν := Function.extend (K.domRestrict f) (K.domRestrict n) (fun _ => default)
  have val (p) (hp : p ∈ K) : ν (f p) = n p := hf.injective.extend_apply _ _ (⟨p,hp⟩ : K)
  refine ⟨ν,?_,val⟩
  rintro _ ⟨p,hp,rfl⟩
  unfold ContinuousWithinAt
  rw [embedding_nhds hf hp,tendsto_map'_iff,val p hp]
  exact (hn p hp).congr' (eventually_mem_nhdsWithin.mono fun q hq => (val q hq).symm)

theorem cross_continuous :
    Continuous fun p : ExteriorAmbient × ExteriorAmbient => articleAmbientCross p.1 p.2 := by
  unfold articleAmbientCross
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cross_apply] <;> fun_prop

/-- The normal vector of a linear parametrization of a plane. -/
def crossOf (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) : ExteriorAmbient :=
  articleAmbientCross (D (1,0)) (D (0,1))

theorem crossOf_ne_zero {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} (inj : Function.Injective D) :
    crossOf D ≠ 0 := by
  apply articleAmbientCross_ne_zero
  rw [LinearIndependent.pair_iff]
  intro s t h
  have : D (s,t) = D 0 := by
    rw [map_zero,← h,← map_smul,← map_smul,← map_add]
    simp
  have := inj this
  exact ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩

theorem crossOf_orthogonal (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) (w : ℝ × ℝ) :
    ⟪D w,crossOf D⟫_ℝ = 0 := by
  have : D w = w.1 • D (1,0) + w.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [this,inner_add_left,inner_smul_left,inner_smul_left]
  unfold crossOf
  rw [articleAmbientCross_inner_left,articleAmbientCross_inner_right]
  simp

/-- The unit normal of a linear parametrization of a plane. -/
def unitCross (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) : ExteriorAmbient := ‖crossOf D‖⁻¹ • crossOf D

theorem unitCross_norm {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} (inj : Function.Injective D) :
    ‖unitCross D‖ = 1 := by
  have := norm_ne_zero_iff.mpr (crossOf_ne_zero inj)
  simp [unitCross,norm_smul,this]

theorem unitCross_orthogonal (D : ℝ × ℝ →L[ℝ] ExteriorAmbient) (w : ℝ × ℝ) :
    ⟪D w,unitCross D⟫_ℝ = 0 := by
  rw [unitCross,inner_smul_right,crossOf_orthogonal,mul_zero]

theorem crossOf_continuous : Continuous crossOf :=
  cross_continuous.comp ((ContinuousLinearMap.apply ℝ ExteriorAmbient (1,0)).continuous.prodMk
    (ContinuousLinearMap.apply ℝ ExteriorAmbient (0,1)).continuous)

/-- The normalized cross product is a continuous unit normal of an embedded piece
with continuous injective derivative. -/
theorem unitNormalOn_image {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ExteriorAmbient}
    (hf : IsEmbedding (K.domRestrict f)) {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ExteriorAmbient}
    (hD : ∀ p ∈ K, HasFDerivWithinAt f (D p) K p) (inj : ∀ p ∈ K, Function.Injective (D p))
    (cont : ContinuousOn D K) :
    ∃ ν, unitNormalOn (f '' K) ν ∧ ∀ p ∈ K, ν (f p) = unitCross (D p) := by
  have hn : ContinuousOn (fun p => unitCross (D p)) K := by
    have h := crossOf_continuous.comp_continuousOn cont
    exact (h.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr (crossOf_ne_zero (inj p hp))).smul h
  obtain ⟨ν,hc,val⟩ := exists_descend hf hn
  refine ⟨ν,⟨hc,?_⟩,val⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [val p hp]
  exact ⟨unitCross_norm (inj p hp),normalAt_image hf hp (hD p hp) (inj p hp)
    (unitCross_orthogonal (D p))⟩

/-- A conformal linear map carries normals to normals. -/
theorem normalAt.conformal {M : Set ExteriorAmbient} {Φ : ExteriorAmbient → ExteriorAmbient}
    (hΦ : IsEmbedding (M.domRestrict Φ)) {x v : ExteriorAmbient} (hx : x ∈ M)
    {D : ExteriorAmbient →L[ℝ] ExteriorAmbient} (hD : HasFDerivWithinAt Φ D M x) {c : ℝ}
    (hc : 0 < c) (conf : ∀ u w, ⟪D u,D w⟫_ℝ = c * ⟪u,w⟫_ℝ) (h : normalAt M x v) :
    normalAt (Φ '' M) (Φ x) (D v) := by
  unfold normalAt at h ⊢
  rw [embedding_nhds hΦ hx,isLittleO_map]
  have small : (fun y => Φ y - Φ x - D (y-x)) =o[𝓝[M] x] fun y => y-x := hD.isLittleO
  have nrm (u) : ‖D u‖ = √c * ‖u‖ := by
    have h1 := conf u u
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h1
    rw [← Real.sqrt_sq (norm_nonneg (D u)),h1,Real.sqrt_mul hc.le,Real.sqrt_sq (norm_nonneg _)]
  have hs : 0 < √c := Real.sqrt_pos.mpr hc
  have lin : (fun y => y-x) =O[𝓝[M] x] fun y => D (y-x) := by
    refine IsBigO.of_bound (√c)⁻¹ (Eventually.of_forall fun y => ?_)
    rw [nrm,inv_mul_cancel_left₀ hs.ne']
  have big : (fun y => y-x) =O[𝓝[M] x] fun y => Φ y - Φ x := by
    refine lin.trans ((small.trans_isBigO lin).right_isBigO_add.congr_right fun y => ?_)
    exact sub_add_cancel _ _
  have h1 : (fun y => ⟪Φ y - Φ x - D (y-x),D v⟫_ℝ) =o[𝓝[M] x] fun y => y-x := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound ‖D v‖ (Eventually.of_forall fun q => ?_)) small
    rw [mul_comm]
    exact norm_inner_le_norm _ _
  have h2 : (fun y => ⟪D (y-x),D v⟫_ℝ) =o[𝓝[M] x] fun y => y-x := by
    simp_rw [conf]
    exact h.const_mul_left c
  refine ((h1.add h2).congr_left fun y => ?_).trans_isBigO big
  change _ = ⟪Φ y - Φ x,D v⟫_ℝ
  rw [← inner_add_left,sub_add_cancel]

/-- Transport of a continuous unit normal by a conformal map. -/
theorem unitNormalOn.conformal {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    (h : unitNormalOn M ν) {Φ : ExteriorAmbient → ExteriorAmbient}
    (hΦ : IsEmbedding (M.domRestrict Φ))
    {D : ExteriorAmbient → ExteriorAmbient →L[ℝ] ExteriorAmbient}
    (hD : ∀ x ∈ M, HasFDerivWithinAt Φ (D x) M x) (cont : ContinuousOn D M)
    {c : ExteriorAmbient → ℝ} (hc : ∀ x ∈ M, 0 < c x)
    (conf : ∀ x ∈ M, ∀ u w, ⟪D x u,D x w⟫_ℝ = c x * ⟪u,w⟫_ℝ) :
    ∃ μ, unitNormalOn (Φ '' M) μ ∧ ∀ x ∈ M, μ (Φ x) = ‖D x (ν x)‖⁻¹ • D x (ν x) := by
  have ne (x) (hx : x ∈ M) : ‖D x (ν x)‖ ≠ 0 := by
    intro h0
    have h1 := conf x hx (ν x) (ν x)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h0,(h.2 x hx).1] at h1
    have := hc x hx
    norm_num at h1
    linarith
  have hn : ContinuousOn (fun x => ‖D x (ν x)‖⁻¹ • D x (ν x)) M := by
    have h1 : ContinuousOn (fun x => D x (ν x)) M := cont.clm_apply h.1
    exact (h1.norm.inv₀ ne).smul h1
  obtain ⟨μ,hμ,val⟩ := exists_descend hΦ hn
  refine ⟨μ,⟨hμ,?_⟩,val⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [val x hx]
  refine ⟨by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (ne x hx)],?_⟩
  have h1 := normalAt.conformal hΦ hx (hD x hx) (hc x hx) (conf x hx) (h.2 x hx).2
  unfold normalAt at h1 ⊢
  simp_rw [inner_smul_right]
  exact h1.const_mul_left _

end SteklovLean.Realization.Finite.BridgeScale
