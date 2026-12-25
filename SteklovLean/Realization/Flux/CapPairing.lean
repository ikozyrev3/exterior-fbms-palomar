module

public import SteklovLean.Realization.Flux.CapFlux
public import SteklovLean.Realization.Flux.KillingFlux

@[expose] public section

/-!
# The flux out of a cap with a prescribed source

* `rim_flux_zero`: at a point of the unit sphere where the surface meets the sphere orthogonally, the flux density of a field
  tangent to the sphere vanishes along the edge;
* `killing_rectangle_set`: equation (eq:killing) with the integral over the closed rectangle;
* `cap_pairing`: if the mean curvature in the rectangle is `∑ z_j g_j / w`, then the flux of `K_i` is `∑ M_ij z_j`, and `M_ij`
  differs from `∫ g_j m_i` by at most `ε G |rectangle|` as soon as `⟨K_i,N⟩ dA/w` is `ε`-close to `m_i`. The matrix does not
  involve `z`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

theorem rim_flux_zero {X b n k : E3} (hX : ‖X‖ = 1) (hb : ⟪X,b⟫ = 0) (hn : ⟪X,n⟫ = 0) (hk : ⟪k,X⟫ = 0) :
    ⟪k,cross b n⟫ = 0 := by
  rw [cross_along (by rw [real_inner_self_eq_norm_sq,hX,one_pow]) hb hn k,hk,mul_zero]

/-- The rotation field is tangent to the spheres. -/
theorem rotationField_tangent (c : ℝ) (X : E3) : ⟪rotationField c X,X⟫ = 0 := by
  unfold rotationField
  rw [inner_smul_left,cross_eq,inner_eq]
  simp only [vec3_0,vec3_1,vec3_2]
  simp
  ring_nf
  simp

theorem rotationField_killing (c : ℝ) : killing (rotationField c) :=
  ⟨0,c⁻¹ • vec3 0 0 1,fun X => by rw [zero_add,cross_smul_left]; rfl⟩

theorem tangentTranslation_killing (L : E3 ≃ₗᵢ[ℝ] E3) (k : EuclideanSpace ℝ (Fin 2)) : killing (tangentTranslation L k) :=
  ⟨L (vec3 (k.ofLp 0) (k.ofLp 1) 0),0,fun X => by
    have : cross (0:E3) X = 0 := by simpa using cross_smul_left 0 0 X
    rw [this,add_zero]
    rfl⟩

theorem rect_ae {a₁ a₂ b₁ b₂ : ℝ} : (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ : Set Plane) =ᵐ[volume] Icc a₁ b₁ ×ˢ Icc a₂ b₂ :=
  Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

/-- The flux out of a rectangle through the four sides. -/
def rectFlux (P Q : Plane → ℝ) (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  (∫ y in a₂..b₂, P (b₁,y))-(∫ y in a₂..b₂, P (a₁,y))-((∫ x in a₁..b₁, Q (x,b₂))-∫ x in a₁..b₁, Q (x,a₂))

/-- `P` and `Q` are the flux densities of `K` on the closed rectangle, on which `Φ` is an immersion of class `C²` inside. -/
structure fluxOn (K : E3 → E3) (Φ : Plane → E3) (P Q : Plane → ℝ) (a₁ a₂ b₁ b₂ : ℝ) : Prop where
  left : a₁ ≤ b₁
  right : a₂ ≤ b₂
  chart : ∀ y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y)
  contP : ContinuousOn P (Icc a₁ b₁ ×ˢ Icc a₂ b₂)
  contQ : ContinuousOn Q (Icc a₁ b₁ ×ˢ Icc a₂ b₂)
  eqP : EqOn P (fluxForm K Φ (0,1)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
  eqQ : EqOn Q (fluxForm K Φ (1,0)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)

theorem killing_rectangle_set {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {P Q : Plane → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (h : fluxOn K Φ P Q a₁ a₂ b₁ b₂) {D : Plane → ℝ} (hD : ContinuousOn D (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (e : EqOn (killingDensity K Φ) D (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) :
    rectFlux P Q a₁ a₂ b₁ b₂ = ∫ y in Icc a₁ b₁ ×ˢ Icc a₂ b₂, D y := by
  have i₀ : IntegrableOn D (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := hD.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have mO : MeasurableSet (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ : Set Plane) := measurableSet_Ioo.prod measurableSet_Ioo
  have i₁ : IntegrableOn (killingDensity K Φ) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    (((i₀.congr_set_ae rect_ae).congr_fun e.symm mO)).congr_set_ae rect_ae.symm
  have res := killing_rectangle hK h.left h.right h.chart h.contP h.contQ h.eqP h.eqQ i₁
  unfold rectFlux
  rw [← res]
  have s₁ : ∫ y in Icc a₁ b₁ ×ˢ Icc a₂ b₂, killingDensity K Φ y = ∫ y in Icc a₁ b₁ ×ˢ Icc a₂ b₂, D y := by
    rw [← setIntegral_congr_set rect_ae,← setIntegral_congr_set rect_ae]
    exact setIntegral_congr_fun mO e
  rw [← s₁]
  have s₂ := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (killingDensity K Φ) i₁
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,s₂,integral_of_le h.left,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  change ∫ y in a₂..b₂, _ = _
  rw [integral_of_le h.right,← integral_Icc_eq_integral_Ioc]

/-- Where the surface is minimal the flux out of the rectangle vanishes. -/
theorem minimal_rectangle {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {P Q : Plane → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (h : fluxOn K Φ P Q a₁ a₂ b₁ b₂) (hH : ∀ y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, secondTrace (unitCross (fderiv ℝ Φ y)) Φ y = 0) :
    rectFlux P Q a₁ a₂ b₁ b₂ = 0 := by
  rw [killing_rectangle_set hK h (D := fun _ => 0) continuousOn_const fun y hy => by
    unfold killingDensity
    rw [hH y hy,zero_mul,zero_mul]]
  simp

/-- **The flux as a function of the source coefficients.** -/
theorem cap_pairing {ι : Type} [Fintype ι] {K : ι → E3 → E3} (hK : ∀ i, killing (K i)) {Φ : Plane → E3} {P Q : ι → Plane → ℝ}
    {a₁ a₂ b₁ b₂ : ℝ} (h : ∀ i, fluxOn (K i) Φ (P i) (Q i) a₁ a₂ b₁ b₂) {g m q : ι → Plane → ℝ} {w : Plane → ℝ} {G ε : ℝ}
    (hg : ∀ j, ContinuousOn (g j) (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hm : ∀ i, ContinuousOn (m i) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hq : ∀ i, ContinuousOn (q i) (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hG : ∀ j, ∀ y ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, |g j y| ≤ G)
    (eq : ∀ i, ∀ y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      ⟪K i (Φ y),unitCross (fderiv ℝ Φ y)⟫*‖crossOf (fderiv ℝ Φ y)‖ = w y*q i y)
    (near : ∀ i, ∀ y ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, |q i y-m i y| ≤ ε) :
    ∃ M : ι → ι → ℝ, (∀ i j, |M i j-∫ y in Icc a₁ b₁ ×ˢ Icc a₂ b₂, g j y*m i y| ≤ G*ε*((b₁-a₁)*(b₂-a₂))) ∧
      ∀ z : ι → ℝ, (∀ y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, secondTrace (unitCross (fderiv ℝ Φ y)) Φ y*w y = ∑ j, z j*g j y) →
        ∀ i, rectFlux (P i) (Q i) a₁ a₂ b₁ b₂ = ∑ j, M i j*z j := by
  let R : Set Plane := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have cR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have int {f : Plane → ℝ} (hf : ContinuousOn f R) : IntegrableOn f R := hf.integrableOn_compact cR
  have i₁ (i j : ι) : IntegrableOn (fun y => g j y*q i y) R := int ((hg j).mul (hq i))
  have i₂ (i j : ι) : IntegrableOn (fun y => g j y*m i y) R := int ((hg j).mul (hm i))
  refine ⟨fun i j => ∫ y in R, g j y*q i y,fun i j => ?_,fun z hz i => ?_⟩
  · change |(∫ y in R, g j y*q i y)-∫ y in R, g j y*m i y| ≤ _
    rw [← integral_sub (i₁ i j) (i₂ i j)]
    have vol : (volume : Measure Plane).real R = (b₁-a₁)*(b₂-a₂) := by
      change ((volume : Measure ℝ).prod volume).real (Icc a₁ b₁ ×ˢ Icc a₂ b₂) = _
      rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (h i).left,Real.volume_real_Icc_of_le (h i).right]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := R) (C := G*ε) (f := fun y => g j y*q i y-g j y*m i y)
      cR.measure_lt_top fun y hy => by
        rw [← mul_sub,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hG j y hy) (near i y hy) (abs_nonneg _) ((abs_nonneg _).trans (hG j y hy))
    rwa [vol] at this
  · rw [killing_rectangle_set (hK i) (h i) (D := fun y => ∑ j, z j*(g j y*q i y))
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((hg j).mul (hq i))) fun y hy => by
        unfold killingDensity
        rw [mul_assoc,eq i y hy,← mul_assoc,hz y hy,Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _]
    change ∫ y in R, ∑ j, z j*(g j y*q i y) = ∑ j, (∫ y in R, g j y*q i y)*z j
    rw [integral_finsetSum _ fun j _ => (i₁ i j).const_mul (z j)]
    exact Finset.sum_congr rfl fun j _ => by rw [MeasureTheory.integral_const_mul,mul_comm]

end SteklovLean.Realization.Flux
