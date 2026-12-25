module

public import SteklovLean.Realization.Flux.CoreAssembly

@[expose] public section

/-!
# The pairing on corrected cores

`endFlux K Γ D (-S) S p` is the flux of `K` out of the core `|σ| ≤ S` of the corrected bridge through its two ends.

* `corrected_full_pairing`: at a full centre, for the translations in the tangent plane and a `2π`-periodic height, it is `M z`
  with `|M+Id₂| ≤ C(δ+μ/a)`;
* `corrected_half_pairing`: at a half centre, for the rotation field, it is `M z` with `|M+1| ≤ C(δ+μ/a)`, if the corrected
  surface meets the sphere orthogonally along the two edges.

Here `z` are the coefficients of the source: `H Ω r² = Ψ z` with `r = a cosh σ`.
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

theorem nearCore.mono {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {o : Plane → ℝ} {a δ δ' S p : ℝ} (h : nearCore Γ D o a δ S p)
    (ha : 0 ≤ a) (hd : δ ≤ δ') : nearCore Γ D o a δ' S p where
  cont := h.cont
  contD := h.contD
  smooth := h.smooth
  inj := h.inj
  close y hy := ⟨(h.close y hy).1.trans (mul_le_mul_of_nonneg_left hd ha),(h.close y hy).2.trans (mul_le_mul_of_nonneg_left hd ha)⟩
  contO := h.contO
  nearO y hy := (h.nearO y hy).trans hd

/-- The end flux in the ambient space and in the model frame. -/
theorem endFlux_place {K : E3 → E3} {Γ : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {W : Set Plane} (s₁ s₂ q : ℝ) :
    endFlux K Γ (fderivWithin ℝ Γ W) s₁ s₂ q = endFlux (pull K p L) (modelMap Γ p L) (modelDiff Γ L W) s₁ s₂ q := by
  have e (y : Plane) : coreForm K Γ (fderivWithin ℝ Γ W) (0,1) y =
      coreForm (pull K p L) (modelMap Γ p L) (modelDiff Γ L W) (0,1) y :=
    coreForm_place (by unfold modelMap; rw [L.apply_symm_apply,add_sub_cancel])
      fun v => (L.apply_symm_apply (fderivWithin ℝ Γ W y v)).symm
  unfold endFlux
  simp only [e]

/-- The mean curvature of the corrected core in the ambient space and in the model frame. -/
theorem trace_model {Γ : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {y : Plane} (h : ContDiffAt ℝ 2 (modelMap Γ p L) y) (N : E3) :
    secondTrace N (modelMap Γ p L) y = secondTrace (L N) Γ y := by
  have e : Γ = fun z => p+L (modelMap Γ p L z) := by
    funext z
    unfold modelMap
    rw [L.apply_symm_apply,add_sub_cancel]
  conv_rhs => rw [e]
  exact (secondTrace_place h N p L).symm

/-- The unit normal of the corrected core on the side of the catenoid normal. -/
def coreNormal (Γ : Plane → E3) (L : E3 ≃ₗᵢ[ℝ] E3) (W : Set Plane) (y : Plane) : E3 := L (unitCross (modelDiff Γ L W y))

theorem bridge_periodic (χ : ℝ → ℝ) (a k b c : ℝ) (B : Plane → ℝ) (x : Plane) :
    forcedBridge false χ a k b c B (x+(0,2*Real.pi)) = forcedBridge false χ a k b c B x := by
  have e : ((x.2+2*Real.pi : ℝ) : Real.Angle) = (x.2 : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
  simp only [forcedBridge,rawPoint,Prod.fst_add,Prod.snd_add,add_zero,Bool.false_eq_true,ite_false,e,forceVector,forceHeight,
    forceAngle,Real.cos_add_two_pi,Real.sin_add_two_pi]

/-- A height is periodic where both points are in the strip. -/
def periodicOn (S : ℝ) (u : Plane → ℝ) : Prop :=
  ∀ y ∈ coreStrip false S, y+(0,2*Real.pi) ∈ coreStrip false S → u (y+(0,2*Real.pi)) = u y

theorem corrected_periodic {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} {a k b c : ℝ} {B : Plane → ℝ} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3}
    {β : Phase × ℝ → Phase} {s : ℝ} {u : Plane → ℝ} (hu : periodicOn S u) :
    let Γ := correctedMap (forcedBridge false χ a k b c B) p L β s u
    ContDiffOn ℝ 2 Γ (coreStrip false S) → ∀ σ ∈ Icc (-S) S,
      Γ (σ,Real.pi) = Γ (σ,-Real.pi) ∧
        fderivWithin ℝ Γ (coreStrip false S) (σ,Real.pi) = fderivWithin ℝ Γ (coreStrip false S) (σ,-Real.pi) := by
  intro Γ reg σ hσ
  let e : Plane := (0,2*Real.pi)
  let W := coreStrip false S
  let Φ := fun z => p+L (forcedBridge false χ a k b c B z)
  have pΦ (z : Plane) : Φ (z+e) = Φ z := by simp only [Φ,e,bridge_periodic]
  have dΦ (z : Plane) : fderiv ℝ Φ (z+e) = fderiv ℝ Φ z := by
    rw [← fderiv_comp_add_right e]
    congr 1
    exact funext pΦ
  have pΓ (z : Plane) (h₁ : z ∈ W) (h₂ : z+e ∈ W) : Γ (z+e) = Γ z := by
    change (β ((Φ (z+e),(Ω (Φ (z+e)))⁻¹ • s • unitCross (fderiv ℝ Φ (z+e))),u (z+e))).1 =
      (β ((Φ z,(Ω (Φ z))⁻¹ • s • unitCross (fderiv ℝ Φ z)),u z)).1
    rw [pΦ,dΦ,hu z h₁ h₂]
  have q : ((σ,-Real.pi) : Plane)+e = (σ,Real.pi) := by
    simp only [e,Prod.mk_add_mk,add_zero]
    congr 1
    ring
  have m₁ : ((σ,-Real.pi) : Plane) ∈ W := ⟨hσ,⟨by change (-4:ℝ) < -Real.pi; linarith [Real.pi_lt_four],by
    change -Real.pi < 4; linarith [Real.pi_pos]⟩⟩
  have m₂ : ((σ,Real.pi) : Plane) ∈ W := ⟨hσ,⟨by change (-4:ℝ) < Real.pi; linarith [Real.pi_pos],Real.pi_lt_four⟩⟩
  refine ⟨by rw [← q]; exact pΓ _ m₁ (by rw [q]; exact m₂),?_⟩
  have d₂ : HasFDerivWithinAt Γ (fderivWithin ℝ Γ W (σ,Real.pi)) W ((σ,-Real.pi)+e) := by
    rw [q]; exact ((reg _ m₂).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  let W' := W ∩ (fun z => z+e) ⁻¹' W
  have d₃ : HasFDerivWithinAt (fun z => Γ (z+e)) (fderivWithin ℝ Γ W (σ,Real.pi)) W' (σ,-Real.pi) := by
    have := d₂.comp (σ,-Real.pi) ((hasFDerivWithinAt_id (𝕜 := ℝ) (σ,-Real.pi) W').add_const e) fun z hz => hz.2
    exact this
  have d₄ : HasFDerivWithinAt Γ (fderivWithin ℝ Γ W (σ,Real.pi)) W' (σ,-Real.pi) :=
    d₃.congr (fun z hz => (pΓ z hz.1 hz.2).symm) (pΓ _ m₁ (by rw [q]; exact m₂)).symm
  have nh : W' ∈ 𝓝[W] ((σ,-Real.pi) : Plane) := by
    have o : (univ ×ˢ Ioo (-4:ℝ) (4-2*Real.pi) : Set Plane) ∈ 𝓝 ((σ,-Real.pi) : Plane) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,by change (-4:ℝ) < -Real.pi; linarith [Real.pi_lt_four],by
        change -Real.pi < 4-2*Real.pi; linarith [Real.pi_lt_four]⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds o] with z h₁ h₂
    refine ⟨h₁,?_,?_⟩
    · change z.1+0 ∈ Icc (-S) S
      rw [add_zero]; exact h₁.1
    · have h₃ : z.2 ∈ Ioo (-4:ℝ) (4-2*Real.pi) := h₂.2
      change z.2+2*Real.pi ∈ Ioo (-4:ℝ) 4
      exact ⟨by linarith [h₃.1,Real.pi_pos],by linarith [h₃.2]⟩
  exact ((d₄.mono_of_mem_nhdsWithin nh).fderivWithin (coreStrip_unique false hS _ m₁)).symm

/-- **The pairing at a full centre on the corrected surface.** -/
theorem corrected_full_pairing {χ₀ : ℝ → ℝ} (hc : Continuous χ₀) (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hI : forceMass χ₀ ≠ 0)
    {S : ℝ} (hS : 1 ≤ S) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {a k b c' δ μ : ℝ} {B : Plane → ℝ} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {s : ℝ}
      {u : Plane → ℝ}, 0 < a → a ≤ 1 → 0 ≤ δ → δ ≤ c → 0 ≤ μ → μ ≤ c*a → coreNear false χ₀ a k b c' S δ B →
      correctedData false S a δ μ (forcedBridge false χ₀ a k b c' B) p L η V β s u → periodicOn S u →
      let Γ := correctedMap (forcedBridge false χ₀ a k b c' B) p L β s u
      let W := coreStrip false S
      ∃ M : Fin 2 → Fin 2 → ℝ, (∀ i j, |M i j-(if i = j then -1 else 0)| ≤ C*(δ+μ/a)) ∧
        ∀ z : Fin 2 → ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-Real.pi) Real.pi,
            secondTrace (coreNormal Γ L W y) Γ y*(Ω (p+L (forcedBridge false χ₀ a k b c' B y))*(a*Real.cosh y.1)^2) =
              ∑ j, z j*(forceSource χ₀ y.1*mode j y.2)) →
          ∀ i, endFlux (tangentTranslation L (EuclideanSpace.single i 1)) Γ (fderivWithin ℝ Γ W) (-S) S Real.pi =
            ∑ j, M i j*z j := by
  have S0 : 0 < S := by linarith
  obtain ⟨c₁,C₁,hc₁,hC₁,core⟩ := corrected_core S0
  obtain ⟨C₂,hC₂,main⟩ := full_core_flux hc hs hI hS
  refine ⟨min c₁ (min (1/4) (1/(4*C₁))),C₂*(1+C₁),by positivity,by positivity,?_⟩
  intro a k b c' δ μ B p L η V β s u ha ha1 hδ hδ1 hμ0 hμ near h per Γ W
  have d₁ : δ ≤ 1/4 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d₂ : C₁*(μ/a) ≤ 1/4 := by
    have h₁ : μ/a ≤ 1/(4*C₁) := (div_le_iff₀ ha).mpr (hμ.trans
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ha.le))
    calc C₁*(μ/a) ≤ C₁*(1/(4*C₁)) := mul_le_mul_of_nonneg_left h₁ hC₁.le
      _ = 1/4 := by field_simp
  have q0 : 0 ≤ μ/a := by positivity
  obtain ⟨reg,nc,-⟩ := core ha ha1 hδ (by linarith) hμ0 (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) near h
  have pl (i : Fin 2) (X : E3) : pull (tangentTranslation L (EuclideanSpace.single i 1)) p L X = axis i := by
    unfold pull tangentTranslation axis
    rw [L.symm_apply_apply]
    fin_cases i <;> simp
  obtain ⟨M,m₁,m₂⟩ := main ha (by positivity) (by linarith) nc
    (fun i => killing_pull (tangentTranslation_killing L (EuclideanSpace.single i 1)) p L)
    (fun i y _ => by rw [pl,sub_self,norm_zero]; positivity)
  refine ⟨M,fun i j => (m₁ i j).trans ?_,fun z hz i => ?_⟩
  · have : 0 ≤ C₂*(C₁*δ+μ/a) := by positivity
    linarith
  · have pe := corrected_periodic S0 (χ := χ₀) (a := a) (k := k) (b := b) (c := c') (B := B) (p := p) (L := L) (β := β) (s := s)
      per reg
    have r := m₂ z (fun y hy => by
      rw [trace_model (nc.smooth y hy).1,(nc.smooth y hy).2]
      exact hz y hy) i
    rw [periodic_sides (by linarith) (fun σ hσ => by unfold modelMap; rw [(pe σ hσ).1])
      (fun σ hσ => by unfold modelDiff; rw [(pe σ hσ).2])] at r
    rw [endFlux_place (p := p) (L := L)]
    exact r

/-- The surface meets the unit sphere orthogonally along the edges `φ = ±π/2`. -/
def orthogonalEdges (S : ℝ) (Γ : Plane → E3) : Prop := ∀ σ ∈ Icc (-S) S, ∀ φ, φ = Real.pi/2 ∨ φ = -(Real.pi/2) →
  ‖Γ (σ,φ)‖ = 1 ∧ ∃ v, fderivWithin ℝ Γ (coreStrip true S) (σ,φ) v = Γ (σ,φ)

/-- The edge curve on the sphere is orthogonal to the position vector. -/
theorem edge_tangent {S : ℝ} (hS : 0 < S) {Γ : Plane → E3} (reg : ContDiffOn ℝ 2 Γ (coreStrip true S)) (h : orthogonalEdges S Γ)
    {σ φ : ℝ} (hσ : σ ∈ Icc (-S) S) (hφ : φ = Real.pi/2 ∨ φ = -(Real.pi/2)) :
    ⟪Γ (σ,φ),fderivWithin ℝ Γ (coreStrip true S) (σ,φ) (1,0)⟫ = 0 := by
  have mφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    rcases hφ with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  have mW : ((σ,φ) : Plane) ∈ coreStrip true S := by
    refine ⟨hσ,?_⟩
    change φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    exact mφ
  have d : HasFDerivWithinAt Γ (fderivWithin ℝ Γ (coreStrip true S) (σ,φ)) (coreStrip true S) (σ,φ) :=
    ((reg _ mW).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have l : HasDerivWithinAt (fun t : ℝ => ((t,φ) : Plane)) (1,0) (Icc (-S) S) σ :=
    ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ φ)).hasDerivWithinAt
  have e : HasDerivWithinAt (fun t => Γ (t,φ)) (fderivWithin ℝ Γ (coreStrip true S) (σ,φ) (1,0)) (Icc (-S) S) σ :=
    HasFDerivWithinAt.comp_hasDerivWithinAt σ d l fun t ht => ⟨ht,mW.2⟩
  have q := e.inner ℝ e
  have c : HasDerivWithinAt (fun t => ⟪Γ (t,φ),Γ (t,φ)⟫) 0 (Icc (-S) S) σ := by
    refine (hasDerivWithinAt_const σ _ (1:ℝ)).congr (fun t ht => ?_) ?_
    · rw [real_inner_self_eq_norm_sq,(h t ht φ hφ).1,one_pow]
    · rw [real_inner_self_eq_norm_sq,(h σ hσ φ hφ).1,one_pow]
  have := (uniqueDiffOn_Icc (by linarith : -S < S) σ hσ).eq_deriv _ q c
  rw [real_inner_comm (Γ (σ,φ))] at this
  linarith [real_inner_comm (Γ (σ,φ)) (fderivWithin ℝ Γ (coreStrip true S) (σ,φ) (1,0))]

/-- **The pairing at a half centre on the corrected surface.** The frame `L` is linear, and `ax` is the axis of the rotation in
the frame. -/
theorem corrected_half_pairing {χ₀ : ℝ → ℝ} (hc : Continuous χ₀) (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hI : forceMass χ₀ ≠ 0)
    {S : ℝ} (hS : 1 ≤ S) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {a k b c' δ μ c₀ : ℝ} {B : Plane → ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {s : ℝ}
      {u : Plane → ℝ}, 0 < a → a ≤ 1 → 0 ≤ δ → δ ≤ c → 0 ≤ μ → μ ≤ c*a → coreNear true χ₀ a k b c' S δ B →
      correctedData true S a δ μ (forcedBridge true χ₀ a k b c' B) 0 L η V β s u →
      (∀ X, rotationField c₀ (L X) = L (cross ax X)) → ‖ax‖ ≤ 8 → ‖cross ax sphereChartXAxis-axis 1‖ ≤ δ →
      let Γ := correctedMap (forcedBridge true χ₀ a k b c' B) 0 L β s u
      let W := coreStrip true S
      orthogonalEdges S Γ →
      ∃ M : ℝ, |M+1| ≤ C*(δ+μ/a) ∧
        ∀ z : ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
            secondTrace (coreNormal Γ L W y) Γ y*(Ω (0+L (forcedBridge true χ₀ a k b c' B y))*(a*Real.cosh y.1)^2) =
              z*(2*forceSource χ₀ y.1*Real.sin y.2)) →
          endFlux (rotationField c₀) Γ (fderivWithin ℝ Γ W) (-S) S (Real.pi/2) = M*z := by
  have S0 : 0 < S := by linarith
  obtain ⟨c₁,C₁,hc₁,hC₁,core⟩ := corrected_core S0
  obtain ⟨C₂,hC₂,main⟩ := half_core_flux hc hs hI hS
  let N := 9*(1+C₁)
  have hN : 0 < N := by unfold N; positivity
  refine ⟨min c₁ (1/(4*N)),C₂*N,by positivity,by positivity,?_⟩
  intro a k b c' δ μ c₀ B L ax η V β s u ha ha1 hδ hδ1 hμ0 hμ near h hK nx nax Γ W edge
  have q0 : 0 ≤ μ/a := by positivity
  have q₁ : μ/a ≤ 1/(4*N) := (div_le_iff₀ ha).mpr (hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le))
  have q₂ : δ ≤ 1/(4*N) := hδ1.trans (min_le_right _ _)
  have q₃ : N*(δ+μ/a) ≤ 1/2 := by
    calc N*(δ+μ/a) ≤ N*(1/(4*N)+1/(4*N)) := mul_le_mul_of_nonneg_left (add_le_add q₂ q₁) hN.le
      _ = 1/2 := by field_simp; norm_num
  have μa : μ ≤ μ/a := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hμ0 ha1)
  have N1 : 1 ≤ N := by unfold N; linarith
  have δ1 : δ ≤ 1 := q₂.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨reg,nc,cl⟩ := core ha ha1 hδ δ1 hμ0 (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) near h
  have sub := coreStrip_sub true (S := S)
  have nc' := nc.mono (δ' := N*(δ+μ/a)) ha.le (by
    have h₁ : 0 ≤ C₁*δ := by positivity
    have h₂ : 0 ≤ C₁*(μ/a) := by positivity
    unfold N; linarith)
  have pl (X : E3) : pull (rotationField c₀) 0 L X = cross ax X := by
    unfold pull
    rw [zero_add,hK,L.symm_apply_apply]
  obtain ⟨M,m₁,m₂⟩ := main ha (by positivity) q₃ nc' (killing_pull (rotationField_killing c₀) 0 L) (fun y hy => by
    have hy' := sub hy
    rw [pl]
    have e : cross ax (modelMap Γ 0 L y)-axis 1 = cross ax (modelMap Γ 0 L y-sphereChartXAxis)+
        (cross ax sphereChartXAxis-axis 1) := by rw [cross_sub_right]; abel
    have n₁ : ‖modelMap Γ 0 L y-sphereChartXAxis‖ ≤ C₁*μ+δ := by
      have h₁ := cl y hy'
      have h₂ := (near y (coreStrip_bounds hy').1 (coreStrip_bounds hy').2).2.2.1
      have e' : modelMap Γ 0 L y-sphereChartXAxis = (modelMap Γ 0 L y-forcedBridge true χ₀ a k b c' B y)+
          (forcedBridge true χ₀ a k b c' B y-sphereChartXAxis) := by abel
      rw [e']
      exact (norm_add_le _ _).trans (add_le_add h₁ (by simpa [BridgeTail.bridgeCentre] using h₂))
    change ‖cross ax (modelMap Γ 0 L y)-axis 1‖ ≤ _
    rw [e]
    have n₂ : ‖cross ax (modelMap Γ 0 L y-sphereChartXAxis)‖ ≤ 8*(C₁*μ+δ) :=
      (cross_norm_le _ _).trans (mul_le_mul nx n₁ (norm_nonneg _) (by norm_num))
    refine (norm_add_le _ _).trans ((add_le_add n₂ nax).trans ?_)
    have h₁ : C₁*μ ≤ C₁*(μ/a) := mul_le_mul_of_nonneg_left μa hC₁.le
    have h₂ : 0 ≤ C₁*δ := by positivity
    have h₃ : 0 ≤ C₁*(μ/a) := by positivity
    unfold N; linarith)
  refine ⟨M,m₁.trans (le_of_eq (by ring)),fun z hz => ?_⟩
  have r := m₂ z (fun y hy => by
    rw [trace_model (nc.smooth y hy).1,(nc.smooth y hy).2]
    exact hz y hy)
  have mm (y : Plane) : modelMap Γ 0 L y = L.symm (Γ y) := by unfold modelMap; rw [sub_zero]
  rw [spherical_sides (by linarith) (fun X => by
    unfold pull
    rw [zero_add,← L.inner_map_map,L.apply_symm_apply]
    exact rotationField_tangent _ _) (fun σ hσ φ hφ => by
      obtain ⟨n,v,hv⟩ := edge σ hσ φ hφ
      have t := edge_tangent S0 reg edge hσ hφ
      refine ⟨by rw [mm,L.symm.norm_map,n],?_,v,?_⟩
      · rw [mm]
        exact (L.symm.inner_map_map _ _).trans t
      · rw [mm]
        exact congrArg L.symm hv)] at r
  rw [endFlux_place (p := 0) (L := L)]
  exact r

end SteklovLean.Realization.Flux
