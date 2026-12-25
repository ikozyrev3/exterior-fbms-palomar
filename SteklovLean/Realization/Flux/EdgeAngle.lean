module

public import SteklovLean.Realization.Finite.BoundaryAngle
public import SteklovLean.Realization.Flux.CorePairing

@[expose] public section

/-!
# The spherical edges of corrected half bridges

* `core_edge`: along `φ = ±π/2` a half bridge lies on the unit sphere and `Y_φ` is parallel to `Y`, if the middle graph
  satisfies the Neumann condition `∂₁B(0,t) = 0`;
* `edge_principal`: there the derivative of the unit normal in direction `φ` is parallel to `Y`;
* `corrected_edges`: with the Neumann condition `u_φ = 0` the corrected surface also meets the sphere orthogonally;
* `half_pairing`: `corrected_half_pairing` with the orthogonality discharged.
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
  SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "cross" => articleAmbientCross

/-- The two edge angles. -/
def isEdge (φ : ℝ) : Prop := φ = Real.pi/2 ∨ φ = -(Real.pi/2)

theorem isEdge.mem {φ : ℝ} (h : isEdge φ) : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  rcases h with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]

/-- The Neumann condition of the middle graph up to the radius `r`. -/
def middleNeumann (B : Plane → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ r → DifferentiableAt ℝ B (0,t) ∧ fderiv ℝ B (0,t) (1,0) = 0

/-- **The edge of a half bridge** lies on the sphere, and `Y_φ` is parallel to `Y`. -/
theorem core_edge {χ : ℝ → ℝ} {a k c S : ℝ} {B : Plane → ℝ} (ha : 0 < a) (hB : middleNeumann B (a*Real.cosh S)) {σ φ : ℝ}
    (hσ : σ ∈ Icc (-S) S) (hφ : isEdge φ) (hd : DifferentiableAt ℝ (forcedBridge true χ a k 0 c B) (σ,φ)) :
    ‖forcedBridge true χ a k 0 c B (σ,φ)‖ = 1 ∧
      ∃ l : ℝ, fderiv ℝ (forcedBridge true χ a k 0 c B) (σ,φ) (0,1) = l • forcedBridge true χ a k 0 c B (σ,φ) := by
  let b := curry B
  have hφ' : φ = Real.pi/2 ∨ φ = -Real.pi/2 := by rw [neg_div]; exact hφ
  have S0 : 0 ≤ S := by linarith [hσ.1,hσ.2]
  have s1 : |Real.sin φ| = 1 := by rcases hφ' with rfl | rfl <;> simp [neg_div]
  obtain ⟨n₁,n₂⟩ := hB (a*Real.cosh σ*Real.sin φ) (by
    rw [abs_mul,s1,mul_one,abs_of_pos (mul_pos ha (Real.cosh_pos _))]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [Real.cosh_le_cosh,abs_of_nonneg S0]
    exact abs_le.mpr hσ)
  have der := forced_angular_local χ a k c b σ φ hφ' n₁ n₂
  let Y := forcedHalf χ a k c b σ φ
  have cφ : Real.cos φ = 0 := by rcases hφ' with rfl | rfl <;> simp [neg_div]
  have Y0 : Y.ofLp 0 = 0 := by
    change forcedHalf χ a k c b σ φ 0 = 0
    rw [forced_first,cφ,zero_mul]
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  have h := (sphereChart_hasFDerivAt Y den.ne').comp_hasDerivAt φ der
  rw [map_smul,sphereChartDerivative_boundary_axis Y Y0,smul_smul] at h
  have hn := sphereChart_norm_sq_sub_one Y den.ne'
  rw [Y0] at hn
  simp at hn
  refine ⟨?_,(-Real.sin φ*forcedFactor χ a k c σ φ)*(sphereChartDenom Y)⁻¹,?_⟩
  · change ‖sphereChart Y‖ = 1
    nlinarith [norm_nonneg (sphereChart Y)]
  · have g : HasDerivAt (fun t : ℝ => ((σ,t) : Plane)) (0,1) φ := (hasDerivAt_const φ σ).prodMk (hasDerivAt_id' φ)
    exact (HasFDerivAt.comp_hasDerivAt φ hd.hasFDerivAt g).unique h

/-- **The edges are lines of curvature**: `n_φ` is parallel to `Φ`. -/
theorem edge_principal {S : ℝ} (hS : 0 < S) {Φ n : Plane → E3} {σ φ : ℝ} (hσ : σ ∈ Icc (-S) S)
    (edge : ∀ t ∈ Icc (-S) S, ‖Φ (t,φ)‖ = 1 ∧ ∃ l : ℝ, fderiv ℝ Φ (t,φ) (0,1) = l • Φ (t,φ))
    (smooth : ContDiffAt ℝ 2 Φ (σ,φ)) (inj : ∀ t ∈ Icc (-S) S, Injective (fderiv ℝ Φ (t,φ))) {n' : Plane →L[ℝ] E3}
    (dn : HasFDerivAt n n' (σ,φ)) (unit : ∀ᶠ z in 𝓝 ((σ,φ) : Plane), ‖n z‖ = 1)
    (orth : ∀ᶠ z in 𝓝 ((σ,φ) : Plane), ∀ v, ⟪n z,fderiv ℝ Φ z v⟫ = 0)
    (orthE : ∀ t ∈ Icc (-S) S, ∀ v, ⟪n (t,φ),fderiv ℝ Φ (t,φ) v⟫ = 0) :
    ⟪Φ (σ,φ),n (σ,φ)⟫ = 0 ∧ ∃ (l k : ℝ), l ≠ 0 ∧ fderiv ℝ Φ (σ,φ) (0,1) = l • Φ (σ,φ) ∧ n' (0,1) = k • Φ (σ,φ) := by
  have l0 (t : ℝ) (ht : t ∈ Icc (-S) S) {l : ℝ} (h : fderiv ℝ Φ (t,φ) (0,1) = l • Φ (t,φ)) : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have := inj t ht (h.trans (map_zero _).symm)
    simp at this
  have zero (t : ℝ) (ht : t ∈ Icc (-S) S) : ⟪Φ (t,φ),n (t,φ)⟫ = 0 := by
    obtain ⟨-,l,hl⟩ := edge t ht
    have h := orthE t ht (0,1)
    rw [hl,real_inner_smul_right,real_inner_comm] at h
    exact (mul_eq_zero.mp h).resolve_left (l0 t ht hl)
  obtain ⟨r,l,hl⟩ := edge σ hσ
  have hl0 := l0 σ hσ hl
  have line : HasDerivWithinAt (fun t : ℝ => ((t,φ) : Plane)) (1,0) (Icc (-S) S) σ :=
    ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ φ)).hasDerivWithinAt
  have dΦ : HasDerivWithinAt (fun t => Φ (t,φ)) (fderiv ℝ Φ (σ,φ) (1,0)) (Icc (-S) S) σ :=
    HasFDerivAt.comp_hasDerivWithinAt σ (smooth.differentiableAt (by norm_num)).hasFDerivAt line
  have dN : HasDerivWithinAt (fun t => n (t,φ)) (n' (1,0)) (Icc (-S) S) σ := HasFDerivAt.comp_hasDerivWithinAt σ dn line
  have ud := uniqueDiffOn_Icc (by linarith : -S < S) σ hσ
  have mixed : ⟪Φ (σ,φ),n' (1,0)⟫ = 0 := by
    have h := ud.eq_deriv _ (dΦ.inner ℝ dN) ((hasDerivWithinAt_const σ _ (0:ℝ)).congr (fun t ht => zero t ht) (zero σ hσ))
    linarith [orth.self_of_nhds (1,0),real_inner_comm (n (σ,φ)) (fderiv ℝ Φ (σ,φ) (1,0))]
  have tangent : ⟪Φ (σ,φ),fderiv ℝ Φ (σ,φ) (1,0)⟫ = 0 := by
    have h := ud.eq_deriv _ (dΦ.inner ℝ dΦ) ((hasDerivWithinAt_const σ _ (1:ℝ)).congr
      (fun t ht => by rw [real_inner_self_eq_norm_sq,(edge t ht).1,one_pow]) (by rw [real_inner_self_eq_norm_sq,r,one_pow]))
    linarith [real_inner_comm (Φ (σ,φ)) (fderiv ℝ Φ (σ,φ) (1,0))]
  obtain ⟨j₁,j₂⟩ := normal_jets smooth dn unit orth (0,1) (1,0)
  rw [hl,real_inner_smul_right,real_inner_comm (Φ (σ,φ)) (n' (1,0)),mixed,mul_zero] at j₂
  refine ⟨zero σ hσ,l,⟪n' (0,1),Φ (σ,φ)⟫,hl0,hl,?_⟩
  set d := n' (0,1)-⟪n' (0,1),Φ (σ,φ)⟫ • Φ (σ,φ) with hd
  have d₀ : ⟪n (σ,φ),d⟫ = 0 := by
    rw [hd,inner_sub_right,real_inner_smul_right,j₁,real_inner_comm (Φ (σ,φ)) (n (σ,φ)),zero σ hσ]; ring
  have d₁ : ⟪d,Φ (σ,φ)⟫ = 0 := by
    rw [hd,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,r]; ring
  have d₂ : ⟪d,fderiv ℝ Φ (σ,φ) (1,0)⟫ = 0 := by
    rw [hd,inner_sub_left,real_inner_smul_left,tangent,j₂]; ring
  obtain ⟨w,hw⟩ := tangent_of_orthogonal (inj σ hσ) unit.self_of_nhds orth.self_of_nhds d₀
  have ew : w = w.1 • ((1,0) : Plane)+w.2 • ((0,1) : Plane) := by ext <;> simp
  have z : ⟪d,d⟫ = 0 := by
    conv_lhs => arg 3; rw [← hw,ew,map_add,map_smul,map_smul,hl]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,d₁,d₂]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp z)

/-- The Neumann condition `Λu = 0` of the height: `u_φ = 0` on both edges. -/
def heightNeumann (S : ℝ) (u : Plane → ℝ) : Prop :=
  ∀ σ ∈ Icc (-S) S, ∀ φ, isEdge φ → fderivWithin ℝ u (coreStrip true S) (σ,φ) (0,1) = 0

/-- **The corrected half bridge meets the sphere orthogonally.** -/
theorem corrected_edges {S : ℝ} (hS : 0 < S) : ∃ c : ℝ, 0 < c ∧
    ∀ {χ : ℝ → ℝ} {a k c' δ μ : ℝ} {B : Plane → ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {s : ℝ}
      {u : Plane → ℝ}, 0 < a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 ≤ μ → μ ≤ c*a → coreNear true χ a k 0 c' S δ B →
      correctedData true S a δ μ (forcedBridge true χ a k 0 c' B) 0 L η V β s u → middleNeumann B (a*Real.cosh S) →
      heightNeumann S u → orthogonalEdges S (correctedMap (forcedBridge true χ a k 0 c' B) 0 L β s u) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,core⟩ := corrected_core hS
  obtain ⟨c₂,hc₂,side⟩ := uniform_point_exterior
  refine ⟨min c₁ c₂,by positivity,?_⟩
  intro χ a k c' δ μ B L η V β s u ha ha1 hδ hδ1 hμ0 hμ near h hB hu σ hσ φ hφ₀
  have hφ : isEdge φ := hφ₀
  let Y := forcedBridge true χ a k 0 c' B
  let Φ := fun z => 0+L (Y z)
  let W := coreStrip true S
  let Γ := correctedMap Y 0 L β s u
  obtain ⟨reg,nc,-⟩ := core ha ha1 hδ hδ1 hμ0 (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) near h
  have mem (t : ℝ) (ht : t ∈ Icc (-S) S) : ((t,φ) : Plane) ∈ W := by
    refine ⟨ht,?_⟩
    change φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    exact hφ.mem
  have fact (t : ℝ) (ht : t ∈ Icc (-S) S) := near (t,φ) (coreStrip_bounds (mem t ht)).1 (coreStrip_bounds (mem t ht)).2
  let T₀ : E3 →L[ℝ] E3 := L.toContinuousLinearEquiv.toContinuousLinearMap
  have dΦ (t : ℝ) (ht : t ∈ Icc (-S) S) (v : Plane) : fderiv ℝ Φ (t,φ) v = L (fderiv ℝ Y (t,φ) v) := by
    have := ((T₀.hasFDerivAt.comp (t,φ) ((fact t ht).1.differentiableAt (by norm_num)).hasFDerivAt).const_add 0).fderiv
    change fderiv ℝ Φ (t,φ) = _ at this
    rw [this]; rfl
  have sc (t : ℝ) (ht : t ∈ Icc (-S) S) := (fact t ht).2.2.2.place 0 L
  have inj (t : ℝ) (ht : t ∈ Icc (-S) S) : Injective (fderiv ℝ Φ (t,φ)) :=
    (sc t ht).inj (mul_pos ha (Real.cosh_pos _)) (by norm_num)
  have edge (t : ℝ) (ht : t ∈ Icc (-S) S) : ‖Φ (t,φ)‖ = 1 ∧ ∃ l : ℝ, fderiv ℝ Φ (t,φ) (0,1) = l • Φ (t,φ) := by
    obtain ⟨h₁,l,h₂⟩ := core_edge ha hB ht hφ ((fact t ht).1.differentiableAt (by norm_num))
    refine ⟨by simp only [Φ,zero_add,L.norm_map]; exact h₁,l,?_⟩
    rw [dΦ t ht,h₂,map_smul]
    simp only [Φ,zero_add]; rfl
  have sm : ContDiffAt ℝ 2 Φ (σ,φ) := (sc σ hσ).smooth
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal sm (inj σ hσ)
  let n := fun z => s • unitCross (fderiv ℝ Φ z)
  have unit : ∀ᶠ z in 𝓝 ((σ,φ) : Plane), ‖n z‖ = 1 := by
    filter_upwards [n₂] with z hz
    rw [norm_smul,Real.norm_eq_abs,h.sign,hz,one_mul]
  have orth (z v : Plane) : ⟪n z,fderiv ℝ Φ z v⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_comm,unitCross_orthogonal,mul_zero]
  have dn : HasFDerivAt n (s • fderiv ℝ (fun z => unitCross (fderiv ℝ Φ z)) (σ,φ)) (σ,φ) :=
    (n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s
  obtain ⟨o,l,k,hl0,hl,hk⟩ := edge_principal hS hσ edge sm inj dn unit (Eventually.of_forall orth) fun t _ => orth (t,φ)
  have my := mem σ hσ
  have r := (edge σ hσ).1
  have small := h.small _ my
  have r₂ : ‖Γ (σ,φ)‖ = 1 := (side h.flow (Φ (σ,φ)) (n (σ,φ)) (u (σ,φ)) r.ge unit.self_of_nhds (h.phase _ my) small.2.1
    (small.1.trans (hμ.trans ((mul_le_of_le_one_right (by positivity) ha1).trans (min_le_right _ _))))).1 r o
  refine ⟨r₂,?_⟩
  let ν : Plane := (-l⁻¹) • (0,1)
  have eν : fderiv ℝ Φ (σ,φ) ν = -Φ (σ,φ) := by
    rw [map_smul,hl,smul_smul,neg_mul,inv_mul_cancel₀ hl0,neg_one_smul]
  have du := ((h.height _ my).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have dG := ((reg _ my).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have key := chart_boundary_angle h.flow h.smooth (n := n) (k := -l⁻¹*k) (sm.differentiableAt (by norm_num))
    (coreStrip_unique true hS _ my) r dn o du (h.phase _ my) small.2.1 eν (by rw [map_smul,hk,smul_smul])
    (by rw [map_smul,hu σ hσ φ hφ,smul_zero]) dG
  change fderivWithin ℝ Γ W (σ,φ) ν = (1-(-l⁻¹*k)*u (σ,φ)) • -Γ (σ,φ) at key
  set q := 1-(-l⁻¹*k)*u (σ,φ) with hq
  have ν0 : ν ≠ 0 := by
    intro e
    have := congrArg Prod.snd e
    simp [ν,hl0] at this
  have q0 : q ≠ 0 := by
    intro e
    rw [e,zero_smul] at key
    have i := nc.inj (σ,φ) ⟨hσ,hφ.mem⟩
    refine ν0 (i ?_)
    rw [map_zero]
    change L.symm (fderivWithin ℝ Γ W (σ,φ) ν) = 0
    rw [key,map_zero]
  refine ⟨(-q⁻¹) • ν,?_⟩
  change fderivWithin ℝ Γ W (σ,φ) ((-q⁻¹) • ν) = Γ (σ,φ)
  rw [map_smul,key,smul_smul,smul_neg,neg_mul,inv_mul_cancel₀ q0,neg_one_smul,neg_neg]

/-- **The pairing at a half centre**, with Neumann conditions in place of the orthogonality. -/
theorem half_pairing {χ₀ : ℝ → ℝ} (hc : Continuous χ₀) (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hI : forceMass χ₀ ≠ 0)
    {S : ℝ} (hS : 1 ≤ S) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {a k c' δ μ c₀ : ℝ} {B : Plane → ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {s : ℝ}
      {u : Plane → ℝ}, 0 < a → a ≤ 1 → 0 ≤ δ → δ ≤ c → 0 ≤ μ → μ ≤ c*a → coreNear true χ₀ a k 0 c' S δ B →
      correctedData true S a δ μ (forcedBridge true χ₀ a k 0 c' B) 0 L η V β s u →
      (∀ X, rotationField c₀ (L X) = L (cross ax X)) → ‖ax‖ ≤ 8 → ‖cross ax sphereChartXAxis-axis 1‖ ≤ δ →
      middleNeumann B (a*Real.cosh S) → heightNeumann S u →
      let Γ := correctedMap (forcedBridge true χ₀ a k 0 c' B) 0 L β s u
      let W := coreStrip true S
      ∃ M : ℝ, |M+1| ≤ C*(δ+μ/a) ∧
        ∀ z : ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
            secondTrace (coreNormal Γ L W y) Γ y*(Ω (0+L (forcedBridge true χ₀ a k 0 c' B y))*(a*Real.cosh y.1)^2) =
              z*(2*forceSource χ₀ y.1*Real.sin y.2)) →
          endFlux (rotationField c₀) Γ (fderivWithin ℝ Γ W) (-S) S (Real.pi/2) = M*z := by
  obtain ⟨c₁,C,hc₁,hC,main⟩ := corrected_half_pairing hc hs hI hS
  obtain ⟨c₂,hc₂,edges⟩ := corrected_edges (show 0 < S by linarith)
  refine ⟨min c₁ (min c₂ 1),C,by positivity,hC,?_⟩
  intro a k c' δ μ c₀ B L ax η V β s u ha ha1 hδ hδ1 hμ0 hμ near h hK nx nax hB hu Γ W
  exact main ha ha1 hδ (hδ1.trans (min_le_left _ _)) hμ0 (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
    near h hK nx nax (edges ha ha1 hδ (hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))) hμ0
      (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ha.le)) near h hB hu)

end SteklovLean.Realization.Flux
