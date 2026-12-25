module

public import SteklovLean.Realization.Flux.CorePlacement
public import SteklovLean.Realization.Flux.StackFlux

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The core pairing on the constructed surfaces

For every height `u` of size `μ ≤ c a` on a core of a constructed surface, `C²` and with the Neumann condition on spherical
edges, and all coefficients `z` with `Ω r² H = Ψ z` on the core, the flux through the ends of the core is `M z`, where
`|M+Id| ≤ C(τ+μ/a)` and `M` does not depend on `z`:

* `doubling_full_core_pairing`: full centres of the doublings with `γ ≥ 1`;
* `half_core_pairing_window`: half centres of all doublings with waist `τ` small, uniformly in the parameter `d`;
* `doubling_half_core_pairing`, `genusZero_core_pairing`: its two instances;
* `stacking_core_pairing`: half centres of the stackings, with error `C(τ|log τ|+μ/a)`, since the frame is recentred.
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
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.ForceBallField
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "cross" => articleAmbientCross

/-- A `C²` height of size `μ` on a placed core, with an auxiliary flow defined along the core. -/
structure coreHeight (half : Bool) (S μ : ℝ) (Y : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (η : ℝ) (V : Set Phase)
    (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ) : Prop where
  flow : auxiliaryFlow η V β
  smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)
  sign : |s| = 1
  phase : ∀ y ∈ coreStrip half S,
    (p+L (Y y),(Ω (p+L (Y y)))⁻¹ • s • unitCross (fderiv ℝ (fun z => p+L (Y z)) y)) ∈ V
  height : ContDiffOn ℝ 2 u (coreStrip half S)
  small : ∀ y ∈ coreStrip half S, |u y| ≤ μ ∧ |u y| < η ∧ ∀ v, |fderivWithin ℝ u (coreStrip half S) y v| ≤ μ*‖v‖

theorem coreHeight.corrected {half : Bool} {S a δ μ : ℝ} {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {η : ℝ} {V : Set Phase}
    {β : Phase × ℝ → Phase} {s : ℝ} {u : Plane → ℝ} (h : coreHeight half S μ Y p L η V β s u)
    (e : ∀ y ∈ coreStrip half S, 1 ≤ ‖p+L (Y y)‖ ∧ |Ω (p+L (Y y))-1| ≤ δ) : correctedData half S a δ μ Y p L η V β s u :=
  ⟨h.flow,h.smooth,h.sign,fun y hy => (e y hy).1,h.phase,h.height,h.small,fun y hy => (e y hy).2⟩

/-- The pairing at a full centre with error `E`: `F = M z`, `|M+Id₂| ≤ E`. -/
def fullPairs (χ : ℝ → ℝ) (S a E : ℝ) (Y : Plane → E3) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (β : Phase × ℝ → Phase) (s : ℝ)
    (u : Plane → ℝ) : Prop :=
  let Γ := correctedMap Y p L β s u
  let W := coreStrip false S
  ∃ M : Fin 2 → Fin 2 → ℝ, (∀ i j, |M i j-(if i = j then -1 else 0)| ≤ E) ∧
    ∀ z : Fin 2 → ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-Real.pi) Real.pi,
        secondTrace (coreNormal Γ L W y) Γ y*(Ω (p+L (Y y))*(a*Real.cosh y.1)^2) =
          ∑ j, z j*(forceSource χ y.1*mode j y.2)) →
      ∀ i, endFlux (tangentTranslation L (EuclideanSpace.single i 1)) Γ (fderivWithin ℝ Γ W) (-S) S Real.pi = ∑ j, M i j*z j

/-- The pairing at a half centre with error `E`: `F = M z`, `|M+1| ≤ E`. -/
def halfPairs (c₀ : ℝ) (χ : ℝ → ℝ) (S a E : ℝ) (Y : Plane → E3) (L : E3 ≃ₗᵢ[ℝ] E3) (β : Phase × ℝ → Phase) (s : ℝ)
    (u : Plane → ℝ) : Prop :=
  let Γ := correctedMap Y 0 L β s u
  let W := coreStrip true S
  ∃ M : ℝ, |M+1| ≤ E ∧
    ∀ z : ℝ, (∀ y ∈ Ioo (-S) S ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
        secondTrace (coreNormal Γ L W y) Γ y*(Ω (0+L (Y y))*(a*Real.cosh y.1)^2) = z*(2*forceSource χ y.1*Real.sin y.2)) →
      endFlux (rotationField c₀) Γ (fderivWithin ℝ Γ W) (-S) S (Real.pi/2) = M*z

/-- With a small error the pairing is invertible: the flux vanishes exactly when `z = 0`. -/
theorem halfPairs.zero_iff {E : ℝ} (hE : E < 1) {M z F : ℝ} (hM : |M+1| ≤ E) (hF : F = M*z) : F = 0 ↔ z = 0 := by
  have M0 : M ≠ 0 := by
    rintro rfl
    rw [zero_add,abs_one] at hM
    linarith
  rw [hF,mul_eq_zero]
  exact ⟨fun h => h.resolve_left M0,.inr⟩

theorem fullPairs.zero_iff {E : ℝ} (hE : E < 1/2) {M : Fin 2 → Fin 2 → ℝ} {z F : Fin 2 → ℝ}
    (hM : ∀ i j, |M i j-(if i = j then -1 else 0)| ≤ E) (hF : ∀ i, F i = ∑ j, M i j*z j) : F = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h₀ := hF 0
    have h₁ := hF 1
    rw [h] at h₀ h₁
    simp only [Pi.zero_apply,Fin.sum_univ_two] at h₀ h₁
    have a := abs_le.mp (hM 0 0)
    have b := abs_le.mp (hM 0 1)
    have c := abs_le.mp (hM 1 0)
    have d := abs_le.mp (hM 1 1)
    simp at a b c d
    have E0 : 0 ≤ E := by linarith
    have det : M 0 0*M 1 1-M 0 1*M 1 0 ≠ 0 := by
      have p₁ : (1-E)*(1-E) ≤ M 0 0*M 1 1 := by nlinarith
      have p₂ : M 0 1*M 1 0 ≤ E*E := by
        have := mul_le_mul (abs_le.mpr b) (abs_le.mpr c) (abs_nonneg _) E0
        rw [← abs_mul] at this
        exact (le_abs_self _).trans this
      nlinarith
    have z₀ : (M 0 0*M 1 1-M 0 1*M 1 0)*z 0 = 0 := by linear_combination -(M 1 1)*h₀+(M 0 1)*h₁
    have z₁ : (M 0 0*M 1 1-M 0 1*M 1 0)*z 1 = 0 := by linear_combination (M 1 0)*h₀-(M 0 0)*h₁
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp z₀).resolve_left det
    · exact (mul_eq_zero.mp z₁).resolve_left det
  · rintro rfl
    funext i
    simp [hF i]

/-- **Full centres of the doublings.** -/
theorem doubling_full_core_pairing (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {α K S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hS : 1 ≤ S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let l := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        let a := τ*A.fullWeight i
        let R := annulusRadius l (A.fullPole i).val.1
        let Y := forcedBridge false χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B))
          (a/R*finiteDoublingFullRadialForce d A i) (a/R*finiteDoublingFullAngularForce d A i) B
        ∀ (L : E3 ≃ₗᵢ[ℝ] E3) (μ η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ), 0 ≤ μ → μ ≤ c*a →
          coreHeight false S μ Y (centrePoint A (.inl i)) L η V β s u → periodicOn S u →
          fullPairs χ S a (C*(τ+μ/a)) Y (centrePoint A (.inl i)) L β s u := by
  obtain ⟨c,C,hc₁,hC,main⟩ := corrected_full_pairing hc.continuous hs hI hS
  obtain ⟨D,hD,place⟩ := doubling_full_placement γ b hc (K := K) ha ha1 (show 0 ≤ S by linarith)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨c,C*(D+1),hc₁,by positivity,?_⟩
  filter_upwards [place,win,waist_eventually gp (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < min (c/D) (1/K) by positivity)))]
    with d place win small F hF z hz l A τ i B gap hdata a R Y L μ η V β s u hμ0 hμ h per
  obtain ⟨near,pos⟩ := place F hF z hz i B gap hdata
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp (show τ < _ from small _ (win F hF z hz).1)
  rw [lt_div_iff₀ (by positivity)] at s₁ s₂
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have a0 : 0 < a := hdata.1
  have a1 : a ≤ 1 := hdata.2.1.trans (by linarith)
  obtain ⟨M,m₁,m₂⟩ := main a0 a1 (by positivity : 0 ≤ D*τ) (by linarith) hμ0 hμ near
    (h.corrected fun y hy => ⟨by linarith [(pos L y hy).1],by rw [(pos L y hy).2,sub_self,abs_zero]; positivity⟩) per
  refine ⟨M,fun i j => (m₁ i j).trans ?_,m₂⟩
  have q : 0 ≤ μ/a := by positivity
  have : 0 ≤ D*(μ/a) := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-- **Half centres of all doublings** with small waist, uniformly in `d ≤ 1/2`. -/
theorem half_core_pairing_window {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {α K S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hS : 1 ≤ S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ {U V : Type} [Fintype U] [Fintype V]
      (A : FiniteDoublingData (realizationCriticalParameter d) U V),
      (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
        let l := realizationCriticalParameter d
        let a := τ*A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c' := a*finiteDoublingBoundaryForce d A j/l
        halfSmall χ a k c' →
        let Y := forcedBridge true χ a k 0 c' (uncurry B)
        ∀ (θ : Real.Angle) (μ η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ), 0 ≤ μ → μ ≤ c*a →
          coreHeight true S μ Y 0 (halfFrame l θ) η V β s u → heightNeumann S u →
          halfPairs l χ S a (C*(τ+μ/a)) Y (halfFrame l θ) β s u := by
  have S0 : 0 ≤ S := by linarith
  obtain ⟨c,C,hc₁,hC,main⟩ := half_pairing hc.continuous hs hI hS
  obtain ⟨e,r₀,K',he,hr₀,hK',data⟩ := doubling_half_data ha ha1
  obtain ⟨e',he',neu⟩ := markedGraph_neumann
  let N := max 1 (max K' K)
  have n1 : K' ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n2 : K ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,hD,core⟩ := forced_core_near hc true ha ha1 (le_max_left 1 _ : 1 ≤ N) hr₀ S0
  let T := K*Real.cosh S
  have hT : 0 < T := mul_pos hK (Real.cosh_pos _)
  refine ⟨c,C*(D+1),hc₁,by positivity,?_⟩
  filter_upwards [core,root_log_small (lt_min he he'),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (show (0:ℝ) < min (min (c/D) (1/D)) (min (1/(2*T)) (min (1/T^2) (1/K))) by positivity)),self_mem_nhdsWithin]
    with τ core root sm ht d hd hd1 U V _ _ A hp j B v hdata l a k c' hsm Y θ μ η V β s u hμ0 hμ h hu
  change 0 < τ at ht
  obtain ⟨⟨s₁,s₅⟩,s₂,s₃,s₄⟩ := (show (τ < c/D ∧ τ < 1/D) ∧ τ < 1/(2*T) ∧ τ < 1/T^2 ∧ τ < 1/K by
    simpa only [mem_Iio,lt_min_iff] using sm)
  rw [lt_div_iff₀ (by positivity)] at s₁ s₂ s₃ s₄ s₅
  have ρ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp root.1
  obtain ⟨B',k',eB,mid,_⟩ := data d hd hd1 τ ht r₁ A hp K j B v hdata
  have ek : k = k' := traceFree_eq (by positivity) eB mid
  have a0 : 0 < a := hdata.1
  have aK : a ≤ K*τ := hdata.2.2.1
  have near : coreNear true χ a k 0 c' S (D*τ) (uncurry B) := by
    rw [ek]
    exact core a 0 c' k' 0 0 (uncurry B) B' a0 (aK.trans (mul_le_mul_of_nonneg_right n2 ht.le))
      (by rw [abs_zero,zero_add]; exact hdata.2.2.2.1.trans (mul_le_mul_of_nonneg_right n2 a0.le)) eB
      (middleGraph_weaken n1 le_rfl mid)
  have aT : a*Real.cosh S ≤ T*τ := by
    calc a*Real.cosh S ≤ K*τ*Real.cosh S := mul_le_mul_of_nonneg_right aK (Real.cosh_pos _).le
      _ = T*τ := by unfold T; ring
  have rt : T*τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by nlinarith)
  have mk := hdata.2.2.2.2.2.2.2.2.2.2.1.1.2
  have ext : ∀ y ∈ coreStrip true S, 1 ≤ ‖Y y‖ := fun y hy => half_core_exterior hsm (by linarith) hy
  have nB : middleNeumann (uncurry B) (a*Real.cosh S) := fun t ht' => by
    have lt : |t| < 4*Real.sqrt τ := by linarith
    have nt : ‖((0,t) : Plane)‖ = |t| := by simp [Prod.norm_def]
    obtain ⟨_,_,_,_,sB⟩ := mk (0,t) (by rw [nt]; exact lt.le)
    exact ⟨sB.differentiableAt (by simp),neu d hd hd1 _ ρ0 r₂ mk t lt⟩
  have hl := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨x₁,x₂⟩ := rotation_axis (realizationCriticalParameter_ge_half hd1) hl.2
  have q : 0 ≤ μ/a := by positivity
  obtain ⟨M,m₁,m₂⟩ := main (c₀ := l) a0 (by linarith) (by positivity : 0 ≤ D*τ) (by linarith) hμ0 hμ near
    (h.corrected (half_core_weight near (by linarith) ext _)) (rotation_halfFrame hl.1 hl.2 θ) x₁
    (by rw [x₂,sub_self,norm_zero]; positivity) nB hu
  refine ⟨M,m₁.trans ?_,m₂⟩
  have : 0 ≤ D*(μ/a) := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-- **Half centres of the doublings with `γ ≥ 1`**, uniformly on the force ball. -/
theorem doubling_half_core_pairing (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0) {α K S : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hS : 1 ≤ S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let l := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
        let a := τ*A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c' := a*finiteDoublingBoundaryForce d A j/l
        halfSmall χ a k c' →
        let Y := forcedBridge true χ a k 0 c' (uncurry B)
        let L := halfFrame l (A.boundaryAngle j)
        ∀ (μ η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ), 0 ≤ μ → μ ≤ c*a →
          coreHeight true S μ Y 0 L η V β s u → heightNeumann S u → halfPairs l χ S a (C*(τ+μ/a)) Y L β s u := by
  obtain ⟨c,C,hc₁,hC,main⟩ := half_core_pairing_window hc hs hI ha ha1 hK hS
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨c,C,hc₁,hC,?_⟩
  filter_upwards [win,waist_eventually (half_pos (doublingSourceGamma_pos γ b)) main,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d win main hd hd1 F hF z hz l A τ j B v hdata a k c' hsm Y L μ η V β s u hμ0 hμ h hu
  have w := win F hF z hz
  exact main _ w.1 d hd hd1.le A w.2.2.2.2.1 j B v hdata hsm _ μ η V β s u hμ0 hμ h hu


/-- **Half centres of the stackings.** The frame is recentred by `(b,p)` of size `τ|log τ|`. -/
theorem stacking_core_pairing {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-1) 1) (hI : forceMass χ ≠ 0)
    {α A r r₀ S : ℝ} (hA : 0 < A) (hr : 0 < r) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) (hS : 1 ≤ S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c' : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfInnerData A r τ a c' α B v → ∀ outer : ℝ → Plane → ℝ,
      let D := halfBridgeOf χ a c' B v outer
      halfSmall D.χ D.a D.k D.c →
      (∀ t, |t| < r₀ → DifferentiableAt ℝ (uncurry B) (0,t) ∧ fderiv ℝ (uncurry B) (0,t) (1,0) = 0) →
      let Y := forcedBridge true D.χ D.a D.k 0 D.c (uncurry D.B)
      ∀ (θ : Real.Angle) (b p : ℝ), |b|+|p| ≤ A*(τ*|Real.log τ|) →
      ∀ (μ η : ℝ) (V : Set Phase) (β : Phase × ℝ → Phase) (s : ℝ) (u : Plane → ℝ), 0 ≤ μ → μ ≤ c*a →
        coreHeight true S μ Y 0 (stackFrame θ b p) η V β s u → heightNeumann S u →
        halfPairs (4/5) χ S a (C*(τ*|Real.log τ|+μ/a)) Y (stackFrame θ b p) β s u := by
  obtain ⟨c,C,hc₁,hC,main⟩ := half_pairing hc.continuous hs hI hS
  obtain ⟨D₀,hD₀,place⟩ := stacking_half_placement hc hA hr hr₀ ha ha1 (show 0 ≤ S by linarith)
  let N := D₀+8*A
  have hN : 0 < N := by unfold N; positivity
  refine ⟨c,C*(N+1),hc₁,by positivity,?_⟩
  have lim : Tendsto (fun τ : ℝ => τ*|Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_mul_log.tendsto 0).abs
    simp only [zero_mul,abs_zero] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [abs_mul,abs_of_pos hτ]
  filter_upwards [place,lim.eventually_lt_const (show (0:ℝ) < min (c/N) (1/N) by positivity),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/A by positivity)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)]
    with τ place small ht sA lg a c' B v hdata outer D hsm neu Y θ b p hbp μ η V β s u hμ0 hμ h hu
  change 0 < τ at ht
  change τ < 1/A at sA
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp small
  rw [lt_div_iff₀ (by positivity)] at s₁ s₂ sA
  have lg1 : 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  set t := τ*|Real.log τ| with et
  have t0 : 0 < t := by positivity
  have le : τ ≤ t := le_mul_of_one_le_right ht.le lg1
  have δ1 : N*t ≤ 1 := by linarith
  obtain ⟨near,nB,pos⟩ := place a c' B v hdata outer hsm neu
  have dl : D₀*τ ≤ N*t := by
    calc D₀*τ ≤ D₀*t := mul_le_mul_of_nonneg_left le hD₀.le
      _ ≤ N*t := mul_le_mul_of_nonneg_right (by unfold N; linarith) t0.le
  have a0 : 0 < a := hdata.2.1
  have a1 : a ≤ 1 := hdata.2.2.2.1.trans (by linarith)
  have At : 8*(A*t) ≤ N*t := by
    have : 0 ≤ D₀*t := by positivity
    unfold N; linarith
  have bp1 : |b|+|p| ≤ 1 := by linarith
  have ax := stackAxis_near (b := b) (p := p) (by linarith [abs_nonneg p]) (by linarith [abs_nonneg b])
  have ax' : ‖stackAxis b p-vec3 (3/4) 0 1‖ ≤ N*t := by linarith
  have e34 : cross (vec3 (3/4) 0 1) sphereChartXAxis = axis 1 := by
    rw [cross_eq]
    unfold axis
    rw [ite_eq_right (by decide)]
    ext i
    fin_cases i <;> simp [vec3,sphereChartXAxis,PiLp.single_apply]
  have n34 : ‖vec3 (3/4) 0 1‖ ≤ 2 := by
    have e : ‖vec3 (3/4) 0 1‖^2 = 25/16 := by rw [← real_inner_self_eq_norm_sq,inner_eq]; simp; norm_num
    nlinarith [norm_nonneg (vec3 (3/4) 0 1)]
  have x₁ : ‖stackAxis b p‖ ≤ 8 := by
    have := norm_le_norm_add_norm_sub' (stackAxis b p) (vec3 (3/4) 0 1)
    linarith
  have x₂ : ‖cross (stackAxis b p) sphereChartXAxis-axis 1‖ ≤ N*t := by
    have e : cross (stackAxis b p) sphereChartXAxis-axis 1 = cross (stackAxis b p-vec3 (3/4) 0 1) sphereChartXAxis := by
      rw [← e34]
      simp only [← crossL_apply,map_sub,ContinuousLinearMap.sub_apply]
    rw [e]
    refine (cross_norm_le _ _).trans ?_
    rw [show ‖sphereChartXAxis‖ = 1 by simp [sphereChartXAxis],mul_one]
    exact ax'
  have q : 0 ≤ μ/a := by positivity
  obtain ⟨M,m₁,m₂⟩ := main (c₀ := 4/5) a0 a1 (by positivity : 0 ≤ N*t) (by linarith) hμ0 hμ (near.mono a0.le dl)
    (h.corrected fun y hy => ⟨(pos _ y hy).1,(pos _ y hy).2.trans dl⟩) (rotation_stackFrame θ b p) x₁ x₂ nB hu
  refine ⟨M,m₁.trans ?_,m₂⟩
  have : 0 ≤ N*(μ/a) := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

end SteklovLean.Realization.Flux
