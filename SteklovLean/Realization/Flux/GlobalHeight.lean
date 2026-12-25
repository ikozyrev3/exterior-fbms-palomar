module

public import SteklovLean.Realization.Flux.CapCarry
public import SteklovLean.Realization.Flux.FamilyPairing
public import SteklovLean.Realization.Flux.SideCharts

@[expose] public section

/-!
# Global heights on a surface

`heightOn M r μ w`: `w` is a height on the surface `M`, of class `C²`, with `|w| ≤ μ` and `|∇w| ≤ μ/r`, and with vanishing
derivative in the direction of the position vector on the sphere (Neumann). These properties follow from a bound `μ` of the
scaled `C^{2,α}` norm of the article. `graphOver β ν w` is the auxiliary graph of `w` over `M` with the unit normal `ν`,
`sourceEq` the equation `Ω r² H = q` for its mean curvature.

The heights on the core and on the two tails of a bridge are the pull-backs of `w`; the conditions of the preceding files on
them are derived here.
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
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **A Neumann height on `M`** of size `μ` with respect to the scale `r`. -/
structure heightOn (M : Set E3) (r : E3 → ℝ) (μ : ℝ) (w : E3 → ℝ) : Prop where
  smooth : ∀ Φ D y, surfaceChart M Φ D y → ContDiffAt ℝ 3 Φ y → ContDiffWithinAt ℝ 2 (w ∘ Φ) D y
  bound : ∀ X ∈ M, |w X| ≤ μ
  grad : ∀ Φ D y, surfaceChart M Φ D y → ContDiffAt ℝ 3 Φ y →
    ∀ v, |fderivWithin ℝ (w ∘ Φ) D y v| ≤ μ/r (Φ y)*‖fderiv ℝ Φ y v‖
  neumann : ∀ Φ D y, surfaceChart M Φ D y → ContDiffAt ℝ 3 Φ y → ‖Φ y‖ = 1 →
    ∀ v, fderiv ℝ Φ y v = -Φ y → fderivWithin ℝ (w ∘ Φ) D y v = 0

/-- The auxiliary graph of the height `w` over `M` with the normal field `ν`. -/
def graphOver (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (X : E3) : E3 := (β ((X,(Ω X)⁻¹ • ν X),w X)).1

/-- **The normalized mean curvature of the graph** of `w` over `M` is `q`: at every inner point of a chart, with the normal of the
graph on the side of `ν`. -/
def sourceEq (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (r : E3 → ℝ) (w q : E3 → ℝ) : Prop :=
  ∀ Φ D y, surfaceChart M Φ D y → ContDiffAt ℝ 3 Φ y → y ∈ interior D → ∀ s : ℝ, |s| = 1 → ν (Φ y) = s • unitCross (fderiv ℝ Φ y) →
    secondTrace (s • unitCross (fderiv ℝ (graphOver β ν w ∘ Φ) y)) (graphOver β ν w ∘ Φ) y*(Ω (Φ y)*r (Φ y)^2) = q (Φ y)

/-! ### Signs -/

theorem unit_normal_cases {G : Plane →L[ℝ] E3} (inj : Injective G) {N : E3} (hN : ‖N‖ = 1) (o : ∀ v, ⟪N,G v⟫ = 0) :
    N = ⟪N,unitCross G⟫ • unitCross G ∧ ⟪N,unitCross G⟫^2 = 1 := by
  have c0 := crossOf_ne_zero inj
  have n1 : ‖unitCross G‖ = 1 := by
    unfold unitCross
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr c0)]
  have o' (v : Plane) : ⟪unitCross G,G v⟫ = 0 := by rw [real_inner_comm]; exact unitCross_orthogonal _ v
  set c := ⟪N,unitCross G⟫ with hc
  have d₀ : ⟪unitCross G,N-c • unitCross G⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,n1,real_inner_comm,← hc]; ring
  obtain ⟨v,hv⟩ := tangent_of_orthogonal inj n1 o' d₀
  have z : ⟪N-c • unitCross G,N-c • unitCross G⟫ = 0 := by
    conv_lhs => arg 3; rw [← hv]
    rw [inner_sub_left,real_inner_smul_left,o,o',mul_zero,sub_zero]
  have e : N = c • unitCross G := sub_eq_zero.mp (inner_self_eq_zero.mp z)
  refine ⟨e,?_⟩
  have h : ‖N‖^2 = c^2 := by rw [e,norm_smul,n1,mul_one,Real.norm_eq_abs,sq_abs]
  rw [← h,hN,one_pow]

/-- On a connected set of parameters the normal field is `s` times the cross product, with one sign `s`. -/
theorem sign_const {M : Set E3} {ν : E3 → E3} (hν : unitNormalOn M ν) {Φ : Plane → E3} {G : Plane → Plane →L[ℝ] E3} {A : Set Plane}
    (hA : IsPreconnected A) (ne : A.Nonempty) (cΦ : ContinuousOn Φ A) (cG : ContinuousOn G A) (m : MapsTo Φ A M)
    (inj : ∀ y ∈ A, Injective (G y)) (o : ∀ y ∈ A, ∀ v, ⟪ν (Φ y),G y v⟫ = 0) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ y ∈ A, ν (Φ y) = s • unitCross (G y) := by
  have key (y : Plane) (hy : y ∈ A) := unit_normal_cases (inj y hy) (hν.2 _ (m hy)).1 (o y hy)
  have cc : ContinuousOn (fun y => crossOf (G y)) A := crossOf_continuousOn cG
  have cu : ContinuousOn (fun y => unitCross (G y)) A := (cc.norm.inv₀ fun y hy => norm_ne_zero_iff.mpr (crossOf_ne_zero (inj y hy))).smul cc
  have cf : ContinuousOn (fun y => ⟪ν (Φ y),unitCross (G y)⟫) A := (hν.1.comp cΦ m).inner cu
  rcases hA.eq_or_eq_neg_of_sq_eq (g := fun _ => (1:ℝ)) cf continuousOn_const
      (fun y hy => by simpa using (key y hy).2) (fun _ => one_ne_zero) with h | h
  · exact ⟨1,by simp,fun y hy => by rw [(key y hy).1,show ⟪ν (Φ y),unitCross (G y)⟫ = 1 from h hy]⟩
  · exact ⟨-1,by simp,fun y hy => by rw [(key y hy).1,show ⟪ν (Φ y),unitCross (G y)⟫ = -1 from h hy]⟩

/-! ### The core -/

/-- The parameter domain of a core chart. -/
def coreDomainOf (half : Bool) : Set Plane := if half then halfStrip else univ

theorem coreStrip_domain {half : Bool} {S : ℝ} : coreStrip half S ⊆ coreDomainOf half := by
  intro y hy
  cases half
  · exact mem_univ _
  · have h := hy.2
    change y.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) at h
    exact abs_le.mpr h

/-- The core is a chart of `M` of bounded geometry at the scale `r`. -/
def coreCharted (M : Set E3) (r : E3 → ℝ) (half : Bool) (S C : ℝ) (Y : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) : Prop :=
  ∀ y ∈ coreStrip half S, surfaceChart M (fun z => p+L (Y z)) (coreDomainOf half) y ∧ ContDiffAt ℝ 3 (fun z => p+L (Y z)) y ∧
    0 < r (p+L (Y y)) ∧ chartScale (fun z => p+L (Y z)) y (r (p+L (Y y))) C

/-- **The height on the core.** -/
theorem heightOn.core {M : Set E3} {r : E3 → ℝ} {μ η C S : ℝ} {w : E3 → ℝ} (h : heightOn M r μ w) (hS : 0 < S) (hC : 1 ≤ C)
    (hη : μ < η) {half : Bool} {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (ch : coreCharted M r half S C Y p L) {V : Set Phase}
    (hV : normalPhases M V) {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (sm : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {s : ℝ}
    (hs : |s| = 1) : coreHeight half S (C*μ) Y p L η V β s fun y => w (p+L (Y y)) := by
  refine ⟨fl,sm,hs,fun y hy => chart_phase hV (ch y hy).1 hs,fun y hy => ?_,fun y hy => ?_⟩
  · exact (h.smooth _ _ y (ch y hy).1 (ch y hy).2.1).mono coreStrip_domain
  · obtain ⟨c,c₃,r0,sc⟩ := ch y hy
    have b := h.bound _ (chart_point c)
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans b
    refine ⟨b.trans (le_mul_of_one_le_left μ0 hC),b.trans_lt hη,fun v => ?_⟩
    have d := ((h.smooth _ _ y c c₃).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.mono (coreStrip_domain (S := S))
    have e : fderivWithin ℝ (fun z => w (p+L (Y z))) (coreStrip half S) y =
        fderivWithin ℝ (w ∘ fun z => p+L (Y z)) (coreDomainOf half) y := d.fderivWithin (coreStrip_unique half hS y hy)
    rw [e]
    calc _ ≤ μ/r (p+L (Y y))*‖fderiv ℝ (fun z => p+L (Y z)) y v‖ := h.grad _ _ y c c₃ v
      _ ≤ μ/r (p+L (Y y))*(C*r (p+L (Y y))*‖v‖) := mul_le_mul_of_nonneg_left (sc.upper v) (by positivity)
      _ = C*μ*‖v‖ := by field_simp

/-- **The Neumann condition on the core** of a half bridge. -/
theorem heightOn.core_neumann {M : Set E3} {r : E3 → ℝ} {μ C S : ℝ} {w : E3 → ℝ} (h : heightOn M r μ w) (hS : 0 < S)
    {χ : ℝ → ℝ} {a k c : ℝ} {B : Plane → ℝ} {L : E3 ≃ₗᵢ[ℝ] E3} (ha : 0 < a) (hB : middleNeumann B (a*Real.cosh S))
    (ch : coreCharted M r true S C (forcedBridge true χ a k 0 c B) 0 L) :
    heightNeumann S fun y => w (0+L (forcedBridge true χ a k 0 c B y)) := by
  intro σ hσ φ hφ
  let Y := forcedBridge true χ a k 0 c B
  have my : ((σ,φ) : Plane) ∈ coreStrip true S := by
    refine ⟨hσ,?_⟩
    change φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    exact isEdge.mem hφ
  obtain ⟨c₂,c₃,-,-⟩ := ch _ my
  have dY : DifferentiableAt ℝ Y (σ,φ) := by
    have h₁ := L.symm.toContinuousLinearEquiv.differentiableAt.comp (σ,φ) ((c₃.differentiableAt (by norm_num)).sub_const 0)
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change Y z = L.symm (0+L (Y z)-0)
    rw [zero_add,sub_zero,L.symm_apply_apply]
  obtain ⟨n,l,hl⟩ := core_edge ha hB hσ hφ dY
  have e₁ (v : Plane) : fderiv ℝ (fun z => 0+L (Y z)) (σ,φ) v = L (fderiv ℝ Y (σ,φ) v) := by
    have := ((L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (σ,φ) dY.hasFDerivAt).const_add 0).fderiv
    change fderiv ℝ (fun z => 0+L (Y z)) (σ,φ) = _ at this
    rw [this]; rfl
  have l0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    have := c₂.inj (((e₁ (0,1)).trans (by rw [show fderiv ℝ Y (σ,φ) (0,1) = 0 from hl,map_zero])).trans (map_zero _).symm)
    simp at this
  have key := h.neumann _ _ (σ,φ) c₂ c₃ (by rw [zero_add,L.norm_map]; exact n) ((-l⁻¹) • (0,1)) (by
    rw [e₁,map_smul,show fderiv ℝ Y (σ,φ) (0,1) = l • Y (σ,φ) from hl,smul_smul,neg_mul,inv_mul_cancel₀ l0,neg_one_smul,map_neg,zero_add])
  have d := ((h.smooth _ _ _ c₂ c₃).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.mono (coreStrip_domain (half := true) (S := S))
  have e : fderivWithin ℝ (fun z => w (0+L (Y z))) (coreStrip true S) (σ,φ) =
      fderivWithin ℝ (w ∘ fun z => 0+L (Y z)) (coreDomainOf true) (σ,φ) := d.fderivWithin (coreStrip_unique true hS _ my)
  rw [map_smul,smul_eq_mul] at key
  change fderivWithin ℝ (fun z => w (0+L (Y z))) (coreStrip true S) (σ,φ) (0,1) = 0
  rw [e]
  exact (mul_eq_zero.mp key).resolve_left (neg_ne_zero.mpr (inv_ne_zero l0))

/-! ### The tails -/

/-- The charts of the two tails on `W`, a relatively open part of `D`. -/
def sideCharted (M : Set E3) (r : E3 → ℝ) (Φ : ℝ → Plane → E3) (D W : Set Plane) (C : ℝ) : Prop :=
  ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ W, 0 < flatRadius x ∧ flatRadius x ≤ 2*r (Φ d x) ∧ ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧
    Φ d =ᶠ[𝓝[D] x] Ψ ∧ graphScale Ψ x (flatRadius x) C ∧ surfaceChart M Ψ D x

theorem graphScale_upper {Ψ : Plane → E3} {x : Plane} {R C : ℝ} (hR : 0 < R) (s : ContDiffAt ℝ 2 Ψ x) (h : graphScale Ψ x R C)
    (v : Plane) : ‖fderiv ℝ Ψ x v‖ ≤ C*‖v‖ := by
  have u := h.upper v
  rw [(rescaled_jet R s).2.1,norm_smul,Real.norm_eq_abs,abs_of_pos hR] at u
  refine le_of_mul_le_mul_left ?_ hR
  linarith

/-- **The heights on the tails.** -/
theorem heightOn.sides {M : Set E3} {r : E3 → ℝ} {μ η C c r₀ : ℝ} {w : E3 → ℝ} (h : heightOn M r μ w) (hC : 0 < C) (hη : μ < η)
    (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {V : Set Phase} (hV : normalPhases M V) {Φ : ℝ → Plane → E3} {D O : Set Plane} (hO : IsOpen O)
    (ch : sideCharted M r Φ D (D ∩ O) C) (low : ∀ x ∈ O, r₀ ≤ flatRadius x) (hc : 0 ≤ c) (hμ : μ*(1+2*C) ≤ c*r₀) {s : ℝ} (hs : |s| = 1) :
    sideHeights Φ D (D ∩ O) C c η V s fun d x => w (Φ d x) := by
  have nbh {x : Plane} (hx : x ∈ D ∩ O) : 𝓝[D ∩ O] x = 𝓝[D] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hO.mem_nhds hx.2))
  have hsd {d : ℝ} (hd : d = 1 ∨ d = -1) : |s*d| = 1 := by rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp
  refine ⟨fun d hd x hx => ?_,fun d hd x hx => ?_,fun d hd x hx => ?_⟩
  · obtain ⟨-,-,Ψ,c₃,e,g,c₂⟩ := ch d hd x hx
    exact ⟨Ψ,c₃,e,g,ext _ (chart_point c₂),chart_phase hV c₂ (hsd hd)⟩
  · obtain ⟨-,-,Ψ,c₃,e,g,c₂⟩ := ch d hd x hx
    have t := h.smooth _ _ x c₂ c₃
    exact (t.congr_of_eventuallyEq (e.mono fun z hz => congrArg w hz) (congrArg w (e.self_of_nhdsWithin hx.1))).mono inter_subset_left
  · obtain ⟨r1,r2,Ψ,c₃,e,g,c₂⟩ := ch d hd x hx
    have e₀ := e.self_of_nhdsWithin hx.1
    have b := h.bound _ (chart_point c₂)
    have μ0 : 0 ≤ μ := (abs_nonneg _).trans b
    have l := low x hx.2
    have k : μ*(1+2*C) ≤ c*flatRadius x := hμ.trans (mul_le_mul_of_nonneg_left l hc)
    have k₂ : 0 ≤ μ*(2*C) := by positivity
    refine ⟨by simp only [e₀]; exact b.trans_lt hη,by simp only [e₀]; linarith,fun v => ?_⟩
    have de : fderivWithin ℝ (fun x => w (Φ d x)) D x = fderivWithin ℝ (w ∘ Ψ) D x :=
      Filter.EventuallyEq.fderivWithin_eq (e.mono fun z hz => congrArg w hz) (congrArg w e₀)
    rw [e₀] at r2
    have rp : 0 < r (Ψ x) := by linarith
    rw [de]
    calc _ ≤ μ/r (Ψ x)*‖fderiv ℝ Ψ x v‖ := h.grad _ _ x c₂ c₃ v
      _ ≤ μ/r (Ψ x)*(C*‖v‖) := mul_le_mul_of_nonneg_left (graphScale_upper r1 (c₃.of_le (by norm_num)) g v) (by positivity)
      _ ≤ (2*μ/flatRadius x)*(C*‖v‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ rp r1]
        nlinarith
      _ = μ*(2*C)/flatRadius x*‖v‖ := by ring
      _ ≤ c*‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_iff₀ r1]
        linarith

/-- **The data at the edge** of a half centre. -/
theorem heightOn.edge {M : Set E3} {r : E3 → ℝ} {μ C : ℝ} {w : E3 → ℝ} (h : heightOn M r μ w) (free : freeBoundary M)
    (curve : ∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) {V : Set Phase} (hV : normalPhases M V) {Φ : ℝ → Plane → E3} {W : Set Plane}
    (sub : W ⊆ halfPlane) (ch : sideCharted M r Φ halfPlane W C) (sph : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ W, x.1 = 0 → ‖Φ d x‖ = 1) {s : ℝ}
    (hs : |s| = 1) : edgeData Φ M W V s fun d x => w (Φ d x) := by
  refine ⟨free,fun d hd x hx hx0 => ?_⟩
  obtain ⟨-,-,Ψ,c₃,e,g,c₂⟩ := ch d hd x hx
  have e₀ := e.self_of_nhdsWithin (sub hx)
  have n : ‖Ψ x‖ = 1 := by rw [← e₀]; exact sph d hd x hx hx0
  refine ⟨Ψ,c₃,e,c₂,curve _ (chart_point c₂) n,n,
    chart_phase hV c₂ (by rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp),fun v hv => ?_⟩
  have de : fderivWithin ℝ (fun x => w (Φ d x)) halfPlane x = fderivWithin ℝ (w ∘ Ψ) halfPlane x :=
    Filter.EventuallyEq.fderivWithin_eq (e.mono fun z hz => congrArg w hz) (congrArg w e₀)
  rw [de]
  exact h.neumann _ _ x c₂ c₃ n v hv

end SteklovLean.Realization.Flux
