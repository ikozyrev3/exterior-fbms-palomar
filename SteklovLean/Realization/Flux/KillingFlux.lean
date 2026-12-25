module

public import SteklovLean.Realization.Flux.MiddleFlux

@[expose] public section

/-!
# The flux of a Killing field through the boundary of a piece of a surface

Equation (eq:killing) of the article on a parametrized rectangle. For a Killing field `K X = v + ax × X` and an immersion `Φ`
with unit normal `N` the 1-form `⟨K, dΦ × N⟩` has exterior derivative `H ⟨K,N⟩ dA`:

* `killing_divergence`: the pointwise identity;
* `killing_rectangle`: the flux through the boundary of a rectangle is the integral of `H ⟨K,N⟩ dA`. The immersion is `C²` in
  the open rectangle only, and the flux densities are continuous up to the boundary.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- Killing fields of space. -/
def killing (K : E3 → E3) : Prop := ∃ v ax : E3, ∀ X, K X = v+cross ax X

/-- The cross product as a bounded bilinear map. -/
def crossL : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v : E3 => cross u v)
    (fun u u' v => by rw [cross_eq,cross_eq,cross_eq]; ext i; fin_cases i <;> simp [vec3] <;> ring)
    (fun r u v => cross_smul_left r u v)
    (fun u v v' => by rw [cross_eq,cross_eq,cross_eq]; ext i; fin_cases i <;> simp [vec3] <;> ring)
    (fun r u v => cross_smul_right r u v)) 1 (fun u v => by
      rw [one_mul]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      change ‖cross u v‖^2 ≤ _
      rw [cross_norm_sq,mul_pow]
      linarith [sq_nonneg ⟪u,v⟫])

theorem crossL_apply (u v : E3) : crossL u v = cross u v := rfl

theorem cross_deriv {u v : ℝ → E3} {u' v' : E3} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => cross (u s) (v s)) (cross u' (v t)+cross (u t) v') t :=
  (crossL.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

theorem inner_cross_cross (a b c d : E3) : ⟪cross a b,cross c d⟫ = ⟪a,c⟫*⟪b,d⟫-⟪a,d⟫*⟪b,c⟫ := by
  simp only [cross_eq,inner_eq,vec3_0,vec3_1,vec3_2]
  ring

/-- A cross product of two vectors orthogonal to the unit vector `N` is a multiple of `N`. -/
theorem cross_along {N b n : E3} (hN : ⟪N,N⟫ = 1) (hb : ⟪N,b⟫ = 0) (hn : ⟪N,n⟫ = 0) (k : E3) :
    ⟪k,cross b n⟫ = ⟪N,cross b n⟫*⟪k,N⟫ := by
  have h₁ : ⟪cross N k,cross N (cross b n)⟫ = ⟪N,N⟫*⟪k,cross b n⟫-⟪N,cross b n⟫*⟪k,N⟫ := inner_cross_cross _ _ _ _
  have h₂ : ⟪cross N k,cross N (cross b n)⟫ = ⟪cross N k,b⟫*⟪N,n⟫-⟪cross N k,n⟫*⟪N,b⟫ := cross_triple _ _ _ _
  rw [hN,h₂,hb,hn] at h₁
  linarith

/-- The algebra of the identity: `a,b` are the tangent vectors, `m` the mixed second derivative, `n₁,n₂` the derivatives of
the unit normal `N`. -/
theorem killing_algebra {a b m N n₁ n₂ k ax : E3} {J h₁₁ h₁₂ h₂₂ : ℝ} (hJ : 0 < J) (hc : cross a b = J • N) (hN : ⟪N,N⟫ = 1)
    (h₁ : ⟪N,n₁⟫ = 0) (h₂ : ⟪N,n₂⟫ = 0) (a₁ : ⟪a,n₁⟫ = -h₁₁) (b₁ : ⟪b,n₁⟫ = -h₁₂) (a₂ : ⟪a,n₂⟫ = -h₁₂) (b₂ : ⟪b,n₂⟫ = -h₂₂)
    (Na : ⟪N,a⟫ = 0) (Nb : ⟪N,b⟫ = 0) :
    ⟪cross ax a,cross b N⟫+⟪k,cross m N+cross b n₁⟫-(⟪cross ax b,cross a N⟫+⟪k,cross m N+cross a n₂⟫) =
      traceForm ⟪a,a⟫ ⟪a,b⟫ ⟪b,b⟫ h₁₁ h₂₂ h₁₂*⟪k,N⟫*J := by
  have JJ : ⟪a,a⟫*⟪b,b⟫-⟪a,b⟫*⟪a,b⟫ = J^2 := by
    have := inner_cross_cross a b a b
    rw [hc,inner_smul_left,inner_smul_right,hN,real_inner_comm a b] at this
    simp only [conj_trivial] at this
    linarith
  have e₁ : J*⟪N,cross b n₁⟫ = ⟪b,b⟫*h₁₁-⟪a,b⟫*h₁₂ := by
    have := inner_cross_cross a b b n₁
    rw [hc,inner_smul_left,a₁,b₁] at this
    simp only [conj_trivial] at this
    linarith
  have e₂ : J*⟪N,cross a n₂⟫ = ⟪a,b⟫*h₁₂-⟪a,a⟫*h₂₂ := by
    have := inner_cross_cross a b a n₂
    rw [hc,inner_smul_left,a₂,b₂,real_inner_comm a b] at this
    simp only [conj_trivial] at this
    linarith
  rw [inner_add_right,inner_add_right,cross_along hN Nb h₁ k,cross_along hN Na h₂ k,inner_cross_cross,inner_cross_cross,
    real_inner_comm N a,real_inner_comm N b,Na,Nb,real_inner_comm a b]
  have T : traceForm ⟪a,a⟫ ⟪a,b⟫ ⟪b,b⟫ h₁₁ h₂₂ h₁₂*J^2 = ⟪b,b⟫*h₁₁-2*⟪a,b⟫*h₁₂+⟪a,a⟫*h₂₂ := by
    have : ⟪a,a⟫*⟪b,b⟫-⟪a,b⟫^2 ≠ 0 := by rw [sq,JJ]; positivity
    unfold traceForm
    rw [← JJ,← sq,div_mul_cancel₀ _ this]
    ring
  apply mul_left_cancel₀ hJ.ne'
  linear_combination ⟪k,N⟫*(e₁-e₂-T)

/-- The two components of the flux form `⟨K,dΦ × N⟩`. -/
def fluxForm (K : E3 → E3) (Φ : Plane → E3) (e y : Plane) : ℝ :=
  ⟪K (Φ y),cross (fderiv ℝ Φ y e) (unitCross (fderiv ℝ Φ y))⟫

/-- The density `H ⟨K,N⟩ dA`. -/
def killingDensity (K : E3 → E3) (Φ : Plane → E3) (y : Plane) : ℝ :=
  secondTrace (unitCross (fderiv ℝ Φ y)) Φ y*⟪K (Φ y),unitCross (fderiv ℝ Φ y)⟫*‖crossOf (fderiv ℝ Φ y)‖

/-- **The pointwise identity** `d⟨K,dΦ × N⟩ = H ⟨K,N⟩ dA`. -/
theorem killing_divergence {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {y : Plane} (h : ContDiffAt ℝ 2 Φ y)
    (inj : Function.Injective (fderiv ℝ Φ y)) :
    DifferentiableAt ℝ (fluxForm K Φ (0,1)) y ∧ DifferentiableAt ℝ (fluxForm K Φ (1,0)) y ∧
      fderiv ℝ (fluxForm K Φ (0,1)) y (1,0)-fderiv ℝ (fluxForm K Φ (1,0)) y (0,1) = killingDensity K Φ y := by
  obtain ⟨v,ax,hK⟩ := hK
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ y) y := (h.differentiableAt (by norm_num)).hasFDerivAt
  have hD : ContDiffAt ℝ 1 (fderiv ℝ Φ) y := h.fderiv_right (by norm_num)
  have dD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y := (hD.differentiableAt (by norm_num)).hasFDerivAt
  have c0 := crossOf_ne_zero inj
  have hc : ContDiffAt ℝ 1 (fun z => crossOf (fderiv ℝ Φ z)) y :=
    (cross_contDiff.of_le (by simp)).contDiffAt.comp y
      ((hD.clm_apply contDiffAt_const).prodMk (hD.clm_apply contDiffAt_const))
  let U := fun z => unitCross (fderiv ℝ Φ z)
  have hU : ContDiffAt ℝ 1 U y := ((hc.norm ℝ c0).inv (norm_ne_zero_iff.mpr c0)).smul hc
  have dU : HasFDerivAt U (fderiv ℝ U y) y := (hU.differentiableAt (by norm_num)).hasFDerivAt
  have ort (z e : Plane) : ⟪U z,fderiv ℝ Φ z e⟫ = 0 := by
    change ⟪_ • _,_⟫ = 0
    rw [inner_smul_left,real_inner_comm,crossOf_orthogonal,mul_zero]
  have one : ∀ᶠ z in 𝓝 y, ⟪U z,U z⟫ = 1 := by
    filter_upwards [hc.continuousAt.eventually_ne c0] with z hz
    have : ‖U z‖ = 1 := by
      change ‖_ • _‖ = 1
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    rw [real_inner_self_eq_norm_sq,this,one_pow]
  have line (e : Plane) : HasDerivAt (fun t : ℝ => y+t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
  have l0 (e : Plane) : y+(0:ℝ) • e = y := by simp
  have along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F} {g' : Plane →L[ℝ] F} (hg : HasFDerivAt g g' y)
      (e : Plane) : HasDerivAt (fun t : ℝ => g (y+t • e)) (g' e) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rw [l0]; exact hg) (line e)
  have nN (e : Plane) : ⟪U y,fderiv ℝ U y e⟫ = 0 := by
    have h₁ := (along dU e).inner ℝ (along dU e)
    have h₂ : HasDerivAt (fun t : ℝ => ⟪U (y+t • e),U (y+t • e)⟫) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq ?_
      have one' : ∀ᶠ z in 𝓝 (y+(0:ℝ) • e), ⟪U z,U z⟫ = 1 := by rw [l0]; exact one
      exact (line e).continuousAt.eventually one'
    have := h₁.unique h₂
    simp only [l0] at this
    rw [real_inner_comm (U y)] at this
    linarith [real_inner_comm (U y) (fderiv ℝ U y e)]
  have nT (e f : Plane) : ⟪fderiv ℝ Φ y f,fderiv ℝ U y e⟫ = -⟪U y,fderiv ℝ (fderiv ℝ Φ) y e f⟫ := by
    have h₁ := (along dU e).inner ℝ ((along dD e).clm_apply (hasDerivAt_const (0:ℝ) f))
    have h₂ : HasDerivAt (fun t : ℝ => ⟪U (y+t • e),fderiv ℝ Φ (y+t • e) f⟫) 0 0 := by
      simp only [ort]
      exact hasDerivAt_const _ _
    have := h₁.unique h₂
    simp only [l0,map_zero,add_zero] at this
    rw [real_inner_comm]
    linarith
  have sym : fderiv ℝ (fderiv ℝ Φ) y (0,1) (1,0) = fderiv ℝ (fderiv ℝ Φ) y (1,0) (0,1) :=
    (h.isSymmSndFDerivAt (by simp)) _ _
  have diff (e : Plane) : DifferentiableAt ℝ (fluxForm K Φ e) y := by
    have h₁ : DifferentiableAt ℝ (fun z => K (Φ z)) y := by
      simp only [hK]
      exact (((crossL ax).hasFDerivAt.comp y dΦ).const_add v).differentiableAt
    have h₂ : DifferentiableAt ℝ (fun z => cross (fderiv ℝ Φ z e) (U z)) y :=
      ((cross_contDiff.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp y
        ((hD.clm_apply contDiffAt_const).prodMk hU)).differentiableAt (by norm_num)
    exact h₁.inner ℝ h₂
  have val (e f : Plane) : fderiv ℝ (fluxForm K Φ e) y f = ⟪cross ax (fderiv ℝ Φ y f),cross (fderiv ℝ Φ y e) (U y)⟫+
      ⟪K (Φ y),cross (fderiv ℝ (fderiv ℝ Φ) y f e) (U y)+cross (fderiv ℝ Φ y e) (fderiv ℝ U y f)⟫ := by
    have h₀ : HasDerivAt (fun t : ℝ => K (Φ (y+t • f))) (cross ax (fderiv ℝ Φ y f)) 0 := by
      simp only [hK]
      exact ((crossL ax).hasFDerivAt.comp_hasDerivAt (0:ℝ) (along dΦ f)).const_add v
    have h₁ := h₀.inner ℝ (cross_deriv ((along dD f).clm_apply (hasDerivAt_const (0:ℝ) e)) (along dU f))
    have := (along (diff e).hasFDerivAt f).unique h₁
    simp only [l0,map_zero,add_zero] at this
    rw [this]
    ring
  refine ⟨diff _,diff _,?_⟩
  rw [val,val,sym]
  have J0 : 0 < ‖crossOf (fderiv ℝ Φ y)‖ := norm_pos_iff.mpr c0
  exact killing_algebra J0 (by
      change crossOf (fderiv ℝ Φ y) = _ • (_ • _)
      rw [smul_smul,mul_inv_cancel₀ J0.ne',one_smul]) one.self_of_nhds (nN _) (nN _) (nT _ _) (nT _ _)
    (by rw [nT,sym]) (nT _ _) (ort _ _) (ort _ _)

/-- **Equation (eq:killing) on a rectangle.** The functions `P` and `Q` are the continuous extensions of the two components of
the flux form to the closed rectangle. -/
theorem killing_rectangle {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (h : ∀ y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y)) {P Q : Plane → ℝ}
    (hP : ContinuousOn P (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hQ : ContinuousOn Q (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (eP : EqOn P (fluxForm K Φ (0,1)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) (eQ : EqOn Q (fluxForm K Φ (1,0)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (int : IntegrableOn (killingDensity K Φ) (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, killingDensity K Φ (x,y)) =
      (∫ y in a₂..b₂, P (b₁,y))-(∫ y in a₂..b₂, P (a₁,y))-((∫ x in a₁..b₁, Q (x,b₂))-∫ x in a₁..b₁, Q (x,a₂)) := by
  classical
  let O := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  let P' : Plane → Plane →L[ℝ] ℝ := fun y => if y ∈ O then fderiv ℝ (fluxForm K Φ (0,1)) y else 0
  let Q' : Plane → Plane →L[ℝ] ℝ := fun y => if y ∈ O then -fderiv ℝ (fluxForm K Φ (1,0)) y
    else killingDensity K Φ y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have e (y : Plane) : P' y (1,0)+Q' y (0,1) = killingDensity K Φ y := by
    by_cases hy : y ∈ O
    · simp only [P',Q',ite_eq_left hy]
      rw [← (killing_divergence hK (h y hy).1 (h y hy).2).2.2]
      simp [sub_eq_add_neg]
    · simp [P',Q',ite_eq_right hy]
  have res := integral2_divergence_prod_of_hasFDerivAt P (fun y => -Q y) P' Q' a₁ a₂ b₁ b₂
    (by rwa [uIcc_of_le h₁,uIcc_of_le h₂]) (by rw [uIcc_of_le h₁,uIcc_of_le h₂]; exact hQ.neg)
    (by
      rw [min_eq_left h₁,max_eq_right h₁,min_eq_left h₂,max_eq_right h₂]
      intro y hy
      simp only [P',ite_eq_left (show y ∈ O from hy)]
      exact (killing_divergence hK (h y hy).1 (h y hy).2).1.hasFDerivAt.congr_of_eventuallyEq
        (eP.eventuallyEq_of_mem (hO.mem_nhds hy)))
    (by
      rw [min_eq_left h₁,max_eq_right h₁,min_eq_left h₂,max_eq_right h₂]
      intro y hy
      simp only [Q',ite_eq_left (show y ∈ O from hy)]
      exact ((killing_divergence hK (h y hy).1 (h y hy).2).2.1.hasFDerivAt.congr_of_eventuallyEq
        (eQ.eventuallyEq_of_mem (hO.mem_nhds hy))).neg)
    (by
      rw [uIcc_of_le h₁,uIcc_of_le h₂]
      exact int.congr_fun (fun y _ => (e y).symm) (measurableSet_Icc.prod measurableSet_Icc))
  simp only [e,intervalIntegral.integral_neg] at res
  rw [res]
  ring

end SteklovLean.Realization.Flux
