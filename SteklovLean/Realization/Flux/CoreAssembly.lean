module

public import SteklovLean.Realization.Flux.CoreClose
public import SteklovLean.Realization.Flux.CorrectedCore

@[expose] public section

/-!
# The corrected core in the model frame

Let `Y` be the core of a constructed bridge and `Γ` the auxiliary normal graph of a `C²` height over the placed core
`p + L Y`. In the model frame, `Γ₀ = L⁻¹(Γ-p)` is a `nearCore` in the sense of `CoreFlux`.

* `graph_regular`: the auxiliary graph of a `C²` height is of class `C²`, also at the edges;
* `killing_pull`, `secondTrace_place`, `coreForm_place`: Killing fields, mean curvature and flux density in a frame;
* `corrected_core`: the corrected core is a `nearCore` with constant `δ + Cμ/a`, and stays `Cμ`-close to the bridge.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "cross" => articleAmbientCross

/-- The parameter domain of a core; for full bridges it is larger than a period. -/
def coreStrip (half : Bool) (S : ℝ) : Set Plane :=
  Icc (-S) S ×ˢ (if half then Icc (-(Real.pi/2)) (Real.pi/2) else Ioo (-4) 4)

/-- The largest angle: `π/2` at half centres and `π` at full centres. -/
def coreAngle (half : Bool) : ℝ := if half then Real.pi/2 else Real.pi

theorem coreStrip_unique (half : Bool) {S : ℝ} (hS : 0 < S) : UniqueDiffOn ℝ (coreStrip half S) := by
  refine (uniqueDiffOn_Icc (by linarith)).prod ?_
  cases half
  · exact isOpen_Ioo.uniqueDiffOn
  · exact uniqueDiffOn_Icc (by linarith [Real.pi_pos])

theorem coreStrip_sub (half : Bool) {S : ℝ} : Icc (-S) S ×ˢ Icc (-coreAngle half) (coreAngle half) ⊆ coreStrip half S := by
  refine Set.prod_mono le_rfl ?_
  cases half
  · intro x hx
    change x ∈ Ioo (-4:ℝ) 4
    change x ∈ Icc (-Real.pi) Real.pi at hx
    exact ⟨by linarith [hx.1,Real.pi_lt_four],by linarith [hx.2,Real.pi_lt_four]⟩
  · exact le_rfl

theorem coreStrip_bounds {half : Bool} {S : ℝ} {y : Plane} (h : y ∈ coreStrip half S) : |y.1| ≤ S ∧ |y.2| ≤ 4 := by
  refine ⟨abs_le.mpr h.1,abs_le.mpr ?_⟩
  have h₂ := h.2
  cases half
  · exact ⟨h₂.1.le,h₂.2.le⟩
  · change y.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) at h₂
    exact ⟨by linarith [h₂.1,Real.pi_lt_four],by linarith [h₂.2,Real.pi_lt_four]⟩

theorem coreStrip_nhds {half : Bool} {S : ℝ} {y : Plane} (h : y ∈ Ioo (-S) S ×ˢ Ioo (-coreAngle half) (coreAngle half)) :
    coreStrip half S ∈ 𝓝 y :=
  mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h)
    ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans (coreStrip_sub half))

/-- The auxiliary graph of a `C²` height over a `C³` immersion is of class `C²`. -/
theorem graph_regular {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β)
    (smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {Φ : Plane → E3} {W : Set Plane} {y : Plane} {s : ℝ} {u : Plane → ℝ}
    (h : ContDiffAt ℝ 3 Φ y) (inj : Injective (fderiv ℝ Φ y)) (hu : ContDiffWithinAt ℝ 2 u W y)
    (hp : (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V) (hη : |u y| < η) :
    ContDiffWithinAt ℝ 2 (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) W y := by
  have h2 : ContDiffAt ℝ 2 Φ y := h.of_le (by norm_num)
  have hD : ContDiffAt ℝ 2 (fderiv ℝ Φ) y := h.fderiv_right (by norm_num)
  have c0 := crossOf_ne_zero inj
  have hc : ContDiffAt ℝ 2 (fun z => crossOf (fderiv ℝ Φ z)) y :=
    (cross_contDiff.of_le (by simp)).contDiffAt.comp y
      ((hD.clm_apply contDiffAt_const).prodMk (hD.clm_apply contDiffAt_const))
  have hU : ContDiffAt ℝ 2 (fun z => unitCross (fderiv ℝ Φ z)) y := ((hc.norm ℝ c0).inv (norm_ne_zero_iff.mpr c0)).smul hc
  have hO : ContDiffAt ℝ 2 (fun z => (Ω (Φ z))⁻¹) y :=
    (inverse_multiplier_smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp y h2
  have hP : ContDiffAt ℝ 2 (fun z => ((Φ z,(Ω (Φ z))⁻¹ • s • unitCross (fderiv ℝ Φ z)) : Phase)) y :=
    h2.prodMk (hO.smul (hU.const_smul s))
  have tm : u y ∈ ball (0 : ℝ) η := by rwa [mem_ball,Real.dist_eq,sub_zero]
  have hβ : ContDiffAt ℝ 2 β ((Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)),u y) :=
    (smooth.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hp,tm⟩)).of_le (by simp)
  exact contDiff_fst.contDiffAt.comp_contDiffWithinAt y
    (ContDiffAt.comp_contDiffWithinAt y hβ (hP.contDiffWithinAt.prodMk hu))

/-- The displacement of the auxiliary graph is at most a multiple of the height. -/
theorem graph_displacement : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ∀ {Φ n : Plane → E3} {u : Plane → ℝ} {y : Plane}, 1 ≤ ‖Φ y‖ → ‖n y‖ = 1 →
      (Φ y,(Ω (Φ y))⁻¹ • n y) ∈ V → |u y| < η → |u y| ≤ c → ‖auxiliaryChartGraph β Φ n u y-Φ y‖ ≤ C*|u y| := by
  obtain ⟨c,C,hc,hC,main⟩ := uniform_flow
  refine ⟨c,C,hc,hC,fun fl Φ n u y r hn hp hη hle => ?_⟩
  have o0 : 0 ≤ (Ω (Φ y))⁻¹ := (inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _)).le
  have := (main fl _ hp r (by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_nonneg o0]
    exact inverse_multiplier_le r) _ hη hle).2
  exact (norm_fst_le _).trans this

/-! ### Frames -/

/-- A Killing field seen in the frame `X ↦ p + L X`. -/
def pull (K : E3 → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (X : E3) : E3 := L.symm (K (p+L X))

theorem killing_pull {K : E3 → E3} (h : killing K) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) : killing (pull K p L) := by
  obtain ⟨v,ax,h⟩ := h
  obtain ⟨s,-,hs⟩ := cross_isometry L
  refine ⟨L.symm (v+cross ax p),s • L.symm ax,fun X => ?_⟩
  have e : cross ax (L X) = s • L (cross (L.symm ax) X) := by
    rw [← hs,L.apply_symm_apply]
  have a : cross ax (p+L X) = cross ax p+cross ax (L X) := by
    simp only [← crossL_apply,map_add]
  unfold pull
  rw [h,a,e,cross_smul_left,← add_assoc,map_add,map_smul,L.symm_apply_apply]

theorem crossOf_place (L : E3 ≃ₗᵢ[ℝ] E3) : ∃ s : ℝ, s*s = 1 ∧ ∀ D D' : Plane →L[ℝ] E3, (∀ v, D' v = L (D v)) →
    crossOf D' = s • L (crossOf D) ∧ unitCross D' = s • L (unitCross D) := by
  obtain ⟨s,h₁,h₂⟩ := cross_isometry L
  refine ⟨s,h₁,fun D D' h => ?_⟩
  have e : crossOf D' = s • L (crossOf D) := by
    unfold crossOf
    rw [h,h,h₂]
  refine ⟨e,?_⟩
  have n : |s| = 1 := by
    have : |s| *|s| = 1 := by rw [abs_mul_abs_self,h₁]
    nlinarith [abs_nonneg s]
  unfold unitCross
  rw [e,norm_smul,L.norm_map,Real.norm_eq_abs,n,one_mul,map_smul,smul_comm]

/-- The flux density does not change under isometries. -/
theorem coreForm_place {K : E3 → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {Γ Γ₀ : Plane → E3} {D D₀ : Plane → Plane →L[ℝ] E3} {e y : Plane}
    (h : Γ y = p+L (Γ₀ y)) (hD : ∀ v, D y v = L (D₀ y v)) : coreForm K Γ D e y = coreForm (pull K p L) Γ₀ D₀ e y := by
  obtain ⟨s,h₁,h₂⟩ := crossOf_place L
  obtain ⟨s',h₁',h₂'⟩ := cross_isometry L
  obtain ⟨c₁,c₂⟩ := h₂ _ _ hD
  have q : s*s' = 1 ∨ crossOf (D₀ y) = 0 := by
    by_cases z : crossOf (D₀ y) = 0
    · exact .inr z
    · left
      have e : crossOf (D y) = s' • L (crossOf (D₀ y)) := by
        unfold crossOf
        rw [hD,hD,h₂']
      rw [c₁] at e
      have : s = s' := smul_left_injective ℝ (fun w => z (by simpa using w) : L (crossOf (D₀ y)) ≠ 0) e
      rw [← this,h₁]
  unfold coreForm pull
  rw [h,hD,c₂,cross_smul_right,h₂',smul_smul]
  rcases q with q | q
  · rw [q,one_smul,← L.inner_map_map (L.symm _),L.apply_symm_apply]
  · have : unitCross (D₀ y) = 0 := by unfold unitCross; rw [q,smul_zero]
    have z : cross (D₀ y e) (0:E3) = 0 := by simpa using cross_smul_right 0 (D₀ y e) 0
    rw [this,z]
    simp

/-- The trace of the second form in a frame. -/
theorem secondTrace_place {Ψ : Plane → E3} {y : Plane} (h : ContDiffAt ℝ 2 Ψ y) (N p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) :
    secondTrace (L N) (fun z => p+L (Ψ z)) y = secondTrace N Ψ y := by
  let T : E3 →L[ℝ] E3 := L.toContinuousLinearEquiv.toContinuousLinearMap
  have near : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Ψ z :=
    (h.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have e₁ : fderiv ℝ (fun z => p+L (Ψ z)) =ᶠ[𝓝 y] fun z => T.comp (fderiv ℝ Ψ z) := by
    filter_upwards [near] with z hz
    exact ((T.hasFDerivAt.comp z hz.hasFDerivAt).const_add p).fderiv
  have d2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) y) y :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e₂ : fderiv ℝ (fderiv ℝ (fun z => p+L (Ψ z))) y =
      (ContinuousLinearMap.compL ℝ Plane E3 E3 T).comp (fderiv ℝ (fderiv ℝ Ψ) y) := by
    rw [e₁.fderiv_eq]
    exact ((ContinuousLinearMap.compL ℝ Plane E3 E3 T).hasFDerivAt.comp y d2).fderiv
  have a₁ (v : Plane) : fderiv ℝ (fun z => p+L (Ψ z)) y v = L (fderiv ℝ Ψ y v) := by rw [e₁.self_of_nhds]; rfl
  have a₂ (v w : Plane) : fderiv ℝ (fderiv ℝ (fun z => p+L (Ψ z))) y v w = L (fderiv ℝ (fderiv ℝ Ψ) y v w) := by rw [e₂]; rfl
  unfold secondTrace
  simp only [a₁,a₂,L.inner_map_map]

/-! ### The corrected core -/

/-- The data of a corrected core: the placed bridge, a flow of the auxiliary metric and a height of size `μ`. -/
structure correctedData (half : Bool) (S a δ μ : ℝ) (Y : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (η : ℝ) (V : Set Phase)
    (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ) : Prop where
  flow : auxiliaryFlow η V β
  smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)
  sign : |s| = 1
  exterior : ∀ y ∈ coreStrip half S, 1 ≤ ‖p+L (Y y)‖
  phase : ∀ y ∈ coreStrip half S,
    (p+L (Y y),(Ω (p+L (Y y)))⁻¹ • s • unitCross (fderiv ℝ (fun z => p+L (Y z)) y)) ∈ V
  height : ContDiffOn ℝ 2 u (coreStrip half S)
  small : ∀ y ∈ coreStrip half S, |u y| ≤ μ ∧ |u y| < η ∧ ∀ v, |fderivWithin ℝ u (coreStrip half S) y v| ≤ μ*‖v‖
  weight : ∀ y ∈ coreStrip half S, |Ω (p+L (Y y))-1| ≤ δ

/-- The corrected core. -/
def correctedMap (Y : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ) : Plane → E3 :=
  auxiliaryChartGraph β (fun z => p+L (Y z)) (fun z => s • unitCross (fderiv ℝ (fun z => p+L (Y z)) z)) u

/-- The corrected core in the model frame, and its differential up to the edges. -/
def modelMap (Γ : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (y : Plane) : E3 := L.symm (Γ y-p)

def modelDiff (Γ : Plane → E3) (L : E3 ≃ₗᵢ[ℝ] E3) (W : Set Plane) (y : Plane) : Plane →L[ℝ] E3 :=
  (L.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp (fderivWithin ℝ Γ W y)

theorem corrected_core {S : ℝ} (hS : 0 < S) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {half : Bool} {χ : ℝ → ℝ} {a k b c' δ μ : ℝ} {B : Plane → ℝ} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {η : ℝ} {V : Set Phase}
      {β : Phase × ℝ → Phase} {s : ℝ} {u : Plane → ℝ},
      0 < a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 ≤ μ → μ ≤ c*a → coreNear half χ a k b c' S δ B →
      correctedData half S a δ μ (forcedBridge half χ a k b c' B) p L η V β s u →
      let Γ := correctedMap (forcedBridge half χ a k b c' B) p L β s u
      ContDiffOn ℝ 2 Γ (coreStrip half S) ∧
      nearCore (modelMap Γ p L) (modelDiff Γ L (coreStrip half S)) (fun y => Ω (p+L (forcedBridge half χ a k b c' B y))) a
        (δ+C*(μ/a)) S (coreAngle half) ∧
      ∀ y ∈ coreStrip half S, ‖modelMap Γ p L y-forcedBridge half χ a k b c' B y‖ ≤ C*μ := by
  obtain ⟨c₁,C₁,hc₁,hC₁,close⟩ := corrected_close
  obtain ⟨c₂,C₂,hc₂,hC₂,disp⟩ := graph_displacement
  let T := Real.cosh S
  have hT : 1 ≤ T := Real.one_le_cosh _
  refine ⟨min (min c₁ c₂) (1/(2*C₁)),(T+1)*C₁+C₂,by positivity,by positivity,?_⟩
  intro half χ a k b c' δ μ B p L η V β s u ha ha1 hδ hδ1 hμ0 hμ near h Γ
  let Y := forcedBridge half χ a k b c' B
  let Φ := fun z => p+L (Y z)
  let W := coreStrip half S
  have m₁ : μ ≤ c₁ := hμ.trans ((mul_le_of_le_one_right (by positivity) ha1).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have m₂ : μ ≤ c₂ := hμ.trans ((mul_le_of_le_one_right (by positivity) ha1).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have m₃ : C₁*(μ/a) ≤ 1/2 := by
    have : μ ≤ 1/(2*C₁)*a := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    have : μ/a ≤ 1/(2*C₁) := (div_le_iff₀ ha).mpr this
    calc C₁*(μ/a) ≤ C₁*(1/(2*C₁)) := mul_le_mul_of_nonneg_left this hC₁.le
      _ = 1/2 := by field_simp
  have κ0 : 0 ≤ C₁*(μ/a) := by positivity
  have uW := coreStrip_unique half hS
  have fact (y : Plane) (hy : y ∈ W) := near y (coreStrip_bounds hy).1 (coreStrip_bounds hy).2
  let T₀ : E3 →L[ℝ] E3 := L.toContinuousLinearEquiv.toContinuousLinearMap
  have smΦ (y : Plane) (hy : y ∈ W) : ContDiffAt ℝ 3 Φ y :=
    contDiffAt_const.add (T₀.contDiff.contDiffAt.comp y (fact y hy).1)
  have dΦ (y : Plane) (hy : y ∈ W) (v : Plane) : fderiv ℝ Φ y v = L (fderiv ℝ Y y v) := by
    have := ((T₀.hasFDerivAt.comp y ((fact y hy).1.differentiableAt (by norm_num)).hasFDerivAt).const_add p).fderiv
    change fderiv ℝ Φ y = _ at this
    rw [this]; rfl
  have sc (y : Plane) (hy : y ∈ W) : chartScale Φ y (a*Real.cosh y.1) 5 := (fact y hy).2.2.2.place p L
  have R0 (y : Plane) : 0 < a*Real.cosh y.1 := mul_pos ha (Real.cosh_pos _)
  have inj (y : Plane) (hy : y ∈ W) : Injective (fderiv ℝ Φ y) := (sc y hy).inj (R0 y) (by norm_num)
  have reg : ContDiffOn ℝ 2 Γ W := fun y hy =>
    graph_regular h.flow h.smooth (smΦ y hy) (inj y hy) (h.height y hy) (h.phase y hy) (h.small y hy).2.1
  have cl (y : Plane) (hy : y ∈ W) (v : Plane) :
      ‖fderivWithin ℝ Γ W y v-fderiv ℝ Φ y v‖ ≤ C₁*(μ/a)*‖fderiv ℝ Φ y v‖ := by
    obtain ⟨G',dG,q⟩ := close h.flow h.smooth ha ha1 (sc y hy) h.sign
      ((h.height y hy).differentiableWithinAt (by norm_num)).hasFDerivWithinAt (h.exterior y hy) (h.phase y hy)
      (h.small y hy).1 (h.small y hy).2.2 (h.small y hy).2.1 m₁
    have : fderivWithin ℝ Γ W y = G' := dG.fderivWithin (uW y hy)
    rw [this]
    exact q v
  have cl' (y : Plane) (hy : y ∈ W) (v : Plane) :
      ‖modelDiff Γ L W y v-fderiv ℝ Y y v‖ ≤ C₁*(μ/a)*‖fderiv ℝ Y y v‖ := by
    have := cl y hy v
    rw [dΦ y hy,L.norm_map] at this
    have e : modelDiff Γ L W y v-fderiv ℝ Y y v = L.symm (fderivWithin ℝ Γ W y v-L (fderiv ℝ Y y v)) := by
      rw [map_sub,L.symm_apply_apply]; rfl
    rwa [e,L.symm.norm_map]
  have sub := coreStrip_sub half (S := S)
  refine ⟨reg,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact L.symm.continuous.comp_continuousOn ((reg.continuousOn.mono sub).sub continuousOn_const)
  · exact continuousOn_const.clm_comp ((reg.continuousOn_fderivWithin uW (by norm_num)).mono sub)
  · intro y hy
    have nh := coreStrip_nhds hy
    have hy' : y ∈ W := mem_of_mem_nhds nh
    have c2 : ContDiffAt ℝ 2 Γ y := (reg y hy').contDiffAt nh
    let T₁ : E3 →L[ℝ] E3 := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨T₁.contDiff.contDiffAt.comp y (c2.sub contDiffAt_const),?_⟩
    have := (T₁.hasFDerivAt.comp y ((c2.differentiableAt (by norm_num)).hasFDerivAt.sub_const p)).fderiv
    change fderiv ℝ (modelMap Γ p L) y = _ at this
    rw [this]
    unfold modelDiff
    rw [fderivWithin_of_mem_nhds nh]
  · intro y hy
    have hy' := sub hy
    rw [injective_iff_map_eq_zero]
    intro v hv
    have q := cl' y hy' v
    rw [hv,zero_sub,norm_neg] at q
    have n : ‖fderiv ℝ Y y v‖ ≤ 0 := by nlinarith [norm_nonneg (fderiv ℝ Y y v)]
    have z : fderiv ℝ Φ y v = 0 := by rw [dΦ y hy',norm_le_zero_iff.mp n,map_zero]
    exact inj y hy' (z.trans (map_zero _).symm)
  · intro y hy
    have hy' := sub hy
    have t : Real.cosh y.1 ≤ T := by
      rw [Real.cosh_le_cosh,abs_of_pos hS]; exact (coreStrip_bounds hy').1
    have q := (fact y hy').2.1.perturb ha κ0 hδ1 t (cl' y hy')
    have l : a*(δ+(T+1)*(C₁*(μ/a))) ≤ a*(δ+((T+1)*C₁+C₂)*(μ/a)) := by
      have : 0 ≤ C₂*(μ/a) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      linarith
    exact ⟨q.1.trans l,q.2.trans l⟩
  · intro y hy
    have hy' := sub hy
    exact ((articleSectionTwoAuxiliaryAmbientOmega_contDiffAt _).continuousAt.comp
      (smΦ y hy').continuousAt).continuousWithinAt
  · intro y hy
    have : 0 ≤ ((T+1)*C₁+C₂)*(μ/a) := by positivity
    exact (h.weight y (sub hy)).trans (by linarith)
  · intro y hy
    obtain ⟨n₁,n₂,n₃⟩ := chart_normal (sc y hy).smooth (inj y hy)
    have d := disp h.flow (Φ := Φ) (n := fun z => s • unitCross (fderiv ℝ Φ z)) (u := u) (h.exterior y hy)
      (by rw [norm_smul,Real.norm_eq_abs,h.sign,n₂.self_of_nhds,one_mul]) (h.phase y hy) (h.small y hy).2.1
      ((h.small y hy).1.trans m₂)
    have e : modelMap Γ p L y-Y y = L.symm (Γ y-Φ y) := by
      have : Γ y-Φ y = (Γ y-p)-L (Y y) := by simp only [Φ]; abel
      rw [this,map_sub,L.symm_apply_apply]; rfl
    change ‖modelMap Γ p L y-Y y‖ ≤ _
    rw [e,L.symm.norm_map]
    refine d.trans ((mul_le_mul_of_nonneg_left (h.small y hy).1 hC₂.le).trans ?_)
    have : 0 ≤ (T+1)*C₁*μ := by positivity
    linarith

end SteklovLean.Realization.Flux
