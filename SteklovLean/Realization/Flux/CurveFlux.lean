module

public import SteklovLean.Realization.Flux.CapForce
public import SteklovLean.Realization.Flux.CorrectedCut

@[expose] public section

/-!
# The cut at the horizontal radius of the corrected surface

`ring_flux_full`, `ring_flux_half`: on the minimal tails the flux is the same through any two curves `r = g(φ)` around the centre;
at a half centre the edge on the sphere has no flux. `full_corrected`, `half_corrected`: for the graph of a small global height the
points of horizontal radius `R` form one such curve on each tail, and the flux through it is the flux through the cut `r = R` in
the parameters of the original surface.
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

/-- The flux of `K` through the curve `r = g(φ)`, `|φ| ≤ p`, of the surface `Γ`, with the conormal that points away from the cap. -/
def curveFlux (K : E3 → E3) (Γ : Plane → E3) (D : Set Plane) (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ φ in (-p)..p, curveForm K Γ (fderivWithin ℝ Γ D) g φ

theorem curveFlux_const (K : E3 → E3) (Γ : Plane → E3) (D : Set Plane) (R p : ℝ) :
    curveFlux K Γ D (fun _ => R) p = cutFlux K Γ D R (-p) p := by
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp [curveForm,cutDensity,cutVelocity]

/-- The curve `r = g(φ)`, `φ ∈ I`, is the set of the points with `f = R` over the radii between `a` and `b`. -/
def levelCurve (I : Set ℝ) (f : Plane → ℝ) (a b R : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∀ φ ∈ I, g φ ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, f (r • cutNormal φ) = R ↔ r = g φ

theorem levelCurve.periodic {f : Plane → ℝ} {a b R : ℝ} {g : ℝ → ℝ} (h : levelCurve univ f a b R g) (φ : ℝ) :
    g (φ+2*Real.pi) = g φ := by
  have m := h.2 (φ+2*Real.pi) (mem_univ _)
  refine ((h.2 φ (mem_univ _)).2 _ m.1).mp ?_
  have e : cutNormal (φ+2*Real.pi) = cutNormal φ := by simp [cutNormal]
  rw [← e]
  exact (m.2 _ m.1).mpr rfl

theorem below_max {g : ℝ → ℝ} (hg : Continuous g) {p b : ℝ} (hp : 0 ≤ p) (h : ∀ φ ∈ Icc (-p) p, g φ < b) :
    ∃ m < b, ∀ φ ∈ Icc (-p) p, g φ ≤ m := by
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : -p ≤ p)) hg.continuousOn
  exact ⟨g x,h x hx,fun φ hφ => m hφ⟩

/-- **Full centres**: the flux through all curves around the centre is the same. -/
theorem ring_flux_full {K : E3 → E3} (hK : killing K) {Γ : Plane → E3} {a b : ℝ} (ha : 0 < a) (reg : ContDiffOn ℝ 2 Γ (univ ∩ ring a b))
    (inj : ∀ x ∈ univ ∩ ring a b, Injective (fderivWithin ℝ Γ univ x))
    (min0 : ∀ x ∈ interior (univ ∩ ring a b), secondTrace (unitCross (fderiv ℝ Γ x)) Γ x = 0) {g₁ g₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 g₁) (h₂ : ContDiff ℝ 2 g₂) (p₁ : ∀ φ, g₁ (φ+2*Real.pi) = g₁ φ) (p₂ : ∀ φ, g₂ (φ+2*Real.pi) = g₂ φ)
    (m₁ : ∀ φ, g₁ φ ∈ Ioo a b) (m₂ : ∀ φ, g₂ φ ∈ Ioo a b) : curveFlux K Γ univ g₁ Real.pi = curveFlux K Γ univ g₂ Real.pi := by
  rw [univ_inter] at reg inj min0
  have oW := ring_open a b
  obtain ⟨n₁,l₁,b₁⟩ := below_max h₁.continuous Real.pi_pos.le fun φ _ => (m₁ φ).2
  obtain ⟨n₂,l₂,b₂⟩ := below_max h₂.continuous Real.pi_pos.le fun φ _ => (m₂ φ).2
  obtain ⟨R,r₁,r₂⟩ := exists_between (max_lt l₁ l₂)
  have key {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (per : ∀ φ, g (φ+2*Real.pi) = g φ) (m : ∀ φ, g φ ∈ Ioo a b)
      (l : ∀ φ ∈ Icc (-Real.pi) Real.pi, g φ < R) :
      curveFlux K Γ univ g Real.pi = ∫ φ in (-Real.pi)..Real.pi, cutDensity K Γ (ring a b) R φ := by
    have mem (φ r : ℝ) (hr : r ∈ Icc (g φ) R) : r • cutNormal φ ∈ ring a b := by
      have := flatRadius_cut (show 0 < r by linarith [(m φ).1,hr.1]) φ
      exact ⟨by rw [this]; exact (m φ).1.trans_le hr.1,by rw [this]; exact hr.2.trans_lt r₂⟩
    rw [annulus_full hK oW.uniqueDiffOn reg (fun x hx => by
        have := inj x hx
        rwa [fderivWithin_univ,← fderivWithin_of_isOpen oW hx] at this) min0
      ⟨hg,fun φ hφ => ⟨ha.trans (m φ).1,l φ hφ⟩,fun φ _ r hr => mem φ r hr,
        fun φ _ r hr => by rw [oW.interior_eq]; exact mem φ r (Ioo_subset_Icc_self hr)⟩ per]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    have := mem φ (g φ) ⟨le_rfl,(l φ hφ).le⟩
    simp only [curveForm,fderivWithin_univ,fderivWithin_of_isOpen oW this]
  rw [key h₁ p₁ m₁ fun φ hφ => (b₁ φ hφ).trans_lt ((le_max_left _ _).trans_lt r₁),
    key h₂ p₂ m₂ fun φ hφ => (b₂ φ hφ).trans_lt ((le_max_right _ _).trans_lt r₁)]

/-- **Half centres**: the edges lie on the sphere, orthogonally to the surface, and `K` is tangent to the sphere. -/
theorem ring_flux_half {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {Γ : Plane → E3} {a b : ℝ} (ha : 0 < a)
    (reg : ContDiffOn ℝ 2 Γ (halfPlane ∩ ring a b)) (inj : ∀ x ∈ halfPlane ∩ ring a b, Injective (fderivWithin ℝ Γ halfPlane x))
    (min0 : ∀ x ∈ interior (halfPlane ∩ ring a b), secondTrace (unitCross (fderiv ℝ Γ x)) Γ x = 0)
    (edge : ∀ x ∈ halfPlane ∩ ring a b, x.1 = 0 → ‖Γ x‖ = 1 ∧ ∃ w, fderivWithin ℝ Γ halfPlane x w = Γ x) {g₁ g₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ 2 g₁) (h₂ : ContDiff ℝ 2 g₂) (m₁ : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), g₁ φ ∈ Ioo a b)
    (m₂ : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), g₂ φ ∈ Ioo a b) :
    curveFlux K Γ halfPlane g₁ (Real.pi/2) = curveFlux K Γ halfPlane g₂ (Real.pi/2) := by
  have pp := Real.pi_pos
  obtain ⟨n₁,l₁,b₁⟩ := below_max h₁.continuous (by linarith : 0 ≤ Real.pi/2) fun φ hφ => (m₁ φ hφ).2
  obtain ⟨n₂,l₂,b₂⟩ := below_max h₂.continuous (by linarith : 0 ≤ Real.pi/2) fun φ hφ => (m₂ φ hφ).2
  obtain ⟨R,r₁,r₂⟩ := exists_between (max_lt l₁ l₂)
  have key {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (m : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), g φ ∈ Ioo a b)
      (l : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), g φ < R) :
      curveFlux K Γ halfPlane g (Real.pi/2) = ∫ φ in (-(Real.pi/2))..(Real.pi/2), cutDensity K Γ (halfRingOpen a b) R φ := by
    have mem (φ : ℝ) (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (r : ℝ) (hr : r ∈ Icc (g φ) R) :
        0 < r ∧ r • cutNormal φ ∈ halfRingOpen a b := by
      have r0 : 0 < r := by linarith [(m φ hφ).1,hr.1]
      have := flatRadius_cut r0 φ
      exact ⟨r0,cut_mem r0.le hφ,by rw [this]; exact (m φ hφ).1.trans_le hr.1,by rw [this]; exact hr.2.trans_lt r₂⟩
    rw [annulus_half hK tan (halfRing_unique _ _) reg (fun x hx => by rw [halfRing_deriv hx.2]; exact inj x hx) min0
      ⟨hg,fun φ hφ => ⟨ha.trans (m φ hφ).1,l φ hφ⟩,fun φ hφ r hr => (mem φ hφ r hr).2,fun φ hφ r hr => by
        obtain ⟨r0,h⟩ := mem φ (Ioo_subset_Icc_self hφ) r (Ioo_subset_Icc_self hr)
        exact halfRing_interior (mul_pos r0 (Real.cos_pos_of_mem_Ioo hφ)) h.2⟩ fun φ hφ r hr => by
        have hφ' : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by rcases hφ with rfl | rfl <;> constructor <;> linarith
        obtain ⟨r0,h⟩ := mem φ hφ' r hr
        obtain ⟨e,he,ce⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ cutNormal φ = (0,e) := by
          rcases hφ with rfl | rfl
          · exact ⟨1,.inl rfl,by simp [cutNormal]⟩
          · exact ⟨-1,.inr rfl,by simp [cutNormal]⟩
        have x0 : (r • cutNormal φ).1 = 0 := by rw [ce]; simp
        obtain ⟨n,w,hw⟩ := edge _ h x0
        refine ⟨n,?_,w,by rw [halfRing_deriv h.2]; exact hw⟩
        have ex : r • cutNormal φ = (0,r*e) := by rw [ce]; simp
        have dif := reg.differentiableOn (by norm_num) _ h
        rw [ex] at h dif ⊢
        rw [ce]
        exact half_edge_tangent he dif h.2 fun x hx hx0 => (edge x hx hx0).1]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    have := (mem φ hφ (g φ) ⟨le_rfl,(l φ hφ).le⟩).2
    simp only [curveForm,halfRing_deriv this.2]
  rw [key h₁ m₁ fun φ hφ => (b₁ φ hφ).trans_lt ((le_max_left _ _).trans_lt r₁),
    key h₂ m₂ fun φ hφ => (b₂ φ hφ).trans_lt ((le_max_right _ _).trans_lt r₁)]

/-! ### Horizontal coordinates -/

/-- The horizontal coordinates at a full centre: the tangential coordinates of the frame. -/
def fullPlane (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (X : E3) : Plane := articlePregluingVerticalGraphProjection (L.symm (X-p))

/-- The horizontal coordinates at a half centre: those of the vertical chart `Ξ`. -/
def halfPlaneAt (L : E3 ≃ₗᵢ[ℝ] E3) (X : E3) : Plane := chartPlane (L.symm X)

def planeProjection : E3 →L[ℝ] Plane := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

theorem planeProjection_norm (v : E3) : ‖planeProjection v‖ ≤ ‖v‖ :=
  max_le (PiLp.norm_apply_le v 0) (PiLp.norm_apply_le v 1)

theorem fullPlane_flat (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) : flatMap (fullPlane p L) univ 1 := by
  let P : E3 →L[ℝ] Plane := planeProjection.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have e : fullPlane p L = fun X => P (X-p) := rfl
  have d (X : E3) : HasFDerivAt (fullPlane p L) P X := by
    rw [e]
    exact P.hasFDerivAt.comp X ((hasFDerivAt_id X).sub_const p)
  have n : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact (planeProjection_norm _).trans (L.symm.norm_map v).le
  refine ⟨convex_univ,fun X _ => ?_,fun X _ => by rw [(d X).fderiv]; exact n,fun X _ Y _ => by rw [(d X).fderiv,(d Y).fderiv]; simp⟩
  rw [e]
  exact P.contDiff.contDiffAt.comp X (contDiffAt_id.sub contDiffAt_const)

theorem halfPlaneAt_flat : ∃ A : ℝ, 1 ≤ A ∧ ∀ L : E3 ≃ₗᵢ[ℝ] E3, flatMap (halfPlaneAt L) (closedBall (L sphereChartXAxis) (1/4)) A := by
  obtain ⟨A,H,-,-,b,l,d⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨max 1 (max A H),le_max_left _ _,fun L => ?_⟩
  let S : E3 →L[ℝ] E3 := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have mem {X : E3} (h : X ∈ closedBall (L sphereChartXAxis) (1/4)) : L.symm X ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall_iff_norm] at h ⊢
    rw [← L.norm_map,map_sub,L.apply_symm_apply]
    exact h
  have D {X : E3} (h : X ∈ closedBall (L sphereChartXAxis) (1/4)) :
      HasFDerivAt (halfPlaneAt L) (planeProjection.comp ((fderiv ℝ sphereChartInverse (L.symm X)).comp S)) X :=
    planeProjection.hasFDerivAt.comp X ((d _ (mem h)).hasFDerivAt.comp X S.hasFDerivAt)
  have norm (T : E3 →L[ℝ] E3) : ‖planeProjection.comp (T.comp S)‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      refine (planeProjection_norm _).trans ((T.le_opNorm _).trans ?_)
      change ‖T‖*‖L.symm v‖ ≤ _
      rw [L.symm.norm_map]
  refine ⟨convex_closedBall _ _,fun X hX => ?_,fun X hX => ?_,fun X hX Y hY => ?_⟩
  · have ne : L.symm X+sphereChartXAxis ≠ 0 := fun h => by
      have m := mem_closedBall_iff_norm.mp (mem hX)
      rw [eq_neg_of_add_eq_zero_left h,show -sphereChartXAxis-sphereChartXAxis = -((2:ℝ) • sphereChartXAxis) by
        rw [two_smul]; abel,norm_neg,norm_smul] at m
      simp [sphereChartXAxis] at m
      norm_num at m
    have h₁ := (sphereChartInverse_contDiffAt_of_not_southPole _ ne).of_le (le_top : (2 : WithTop ℕ∞) ≤ _)
    exact planeProjection.contDiff.contDiffAt.comp X (h₁.comp X S.contDiff.contDiffAt)
  · rw [(D hX).fderiv]
    exact (norm _).trans ((b _ (mem hX)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [(D hX).fderiv,(D hY).fderiv]
    have e : planeProjection.comp ((fderiv ℝ sphereChartInverse (L.symm X)).comp S)-
        planeProjection.comp ((fderiv ℝ sphereChartInverse (L.symm Y)).comp S) =
        planeProjection.comp ((fderiv ℝ sphereChartInverse (L.symm X)-fderiv ℝ sphereChartInverse (L.symm Y)).comp S) := by
      ext v <;> simp
    rw [e]
    refine (norm _).trans ((l _ (mem hX) _ (mem hY)).trans ?_)
    rw [← map_sub,L.symm.norm_map]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

/-! ### The corrected cuts -/

/-- **The corrected cut at a full centre.** -/
theorem full_corrected {C : ℝ} (hC : 1 ≤ C) : ∃ c K₀ : ℝ, 0 < c ∧ 0 < K₀ ∧
    ∀ {T : FullBridge} {R' r₀ : ℝ}, 0 < r₀ → r₀ < R' → R' ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*r₀ →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => p+L (flatGraph (T.f d) y)) univ (univ ∩ ring r₀ R') C → ∀ {d : ℝ}, d = 1 ∨ d = -1 →
      let Γ := graphOver β ν w ∘ fun y => p+L (flatGraph (T.f d) y)
      let f := fun x => flatRadius (fullPlane p L (Γ x))
      (∀ R, r₀+2*(K₀*μ) < R → R+2*(K₀*μ) < R' → ∃ g, levelCurve univ f r₀ R' R g) ∧
        ∀ q, sourceEq M β ν r w q → (∀ x ∈ ring r₀ R', q (p+L (flatGraph (T.f d) x)) = 0) →
          ∀ {R g}, levelCurve univ f r₀ R' R g → ∀ R₁ ∈ Ioo r₀ R', ∀ K : E3 → E3, killing K →
            curveFlux K Γ univ g Real.pi = cutFlux K Γ univ R₁ (-Real.pi) Real.pi := by
  obtain ⟨c,K₀,hc,hK₀,main⟩ := side_close (show 0 < C by linarith) (le_refl (1:ℝ))
  refine ⟨min c (1/(16*K₀)),K₀,by positivity,hK₀,?_⟩
  intro T R' r₀ h₀ h₁ hR' M ν r w μ η V β hν ext hV fl sm hw hη hμ p L side d hd Γ f
  have mem {φ r : ℝ} (hr : r ∈ Ioo r₀ R') : r • cutNormal φ ∈ univ ∩ ring r₀ R' := by
    have := flatRadius_cut (h₀.trans hr.1) φ
    exact ⟨mem_univ _,by rw [this]; exact hr.1,by rw [this]; exact hr.2⟩
  have half : (r₀+R')/2 ∈ Ioo r₀ R' := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,sgn⟩ := side_sign hν uniqueDiffOn_univ (ring_open r₀ R') side
    (by rw [univ_inter]; exact ring_connected h₀) ⟨_,mem (φ := 0) half⟩ hd
  obtain ⟨reg,inj,near⟩ := main ext hV fl sm hw hη uniqueDiffOn_univ h₀ (h₁.le.trans hR') hR'
    (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)) side hd hs sgn
  have near := near (fullPlane_flat p L) fun x _ => ⟨subset_univ _,by
    change articlePregluingVerticalGraphProjection (L.symm (p+L (flatGraph (T.f d) x)-p)) = x
    rw [add_sub_cancel_left,L.symm_apply_apply]
    exact articlePregluingVerticalGraphProjection_point _ _⟩
  obtain ⟨-,-,Ψ,-,-,-,ch⟩ := side d hd _ (mem (φ := 0) half)
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point ch))
  refine ⟨fun R l₁ l₂ => ?_,fun q eq q0 R g hg R₁ hR₁ K hK => ?_⟩
  · have small : 16*(K₀*μ) ≤ r₀ := by
      have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le)
      have h' : μ ≤ 1/(16*K₀)*r₀ := (le_mul_of_one_le_right μ0 (by linarith)).trans h
      calc 16*(K₀*μ) = 16*K₀*μ := by ring
        _ ≤ 16*K₀*(1/(16*K₀)*r₀) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = r₀ := by field_simp
    obtain ⟨g,cg,hg⟩ := radial_level uniqueDiffOn_univ near (fun φ _ r hr => mem hr) (by positivity) small h₀
      (by linarith : r₀ < R-2*(K₀*μ)) l₂
    exact ⟨g,contDiffOn_univ.mp cg,fun φ hφ => ⟨⟨by linarith [(hg φ hφ).1.1],by linarith [(hg φ hφ).1.2]⟩,(hg φ hφ).2⟩⟩
  · rw [← curveFlux_const]
    exact ring_flux_full hK h₀ reg inj (fun x hx => side_minimal eq side hd hs sgn hx (q0 x (interior_subset hx).2) fun z _ => rfl)
      hg.1 contDiff_const hg.periodic (fun _ => rfl) (fun φ => (hg.2 φ (mem_univ _)).1) fun _ => hR₁

/-- **The corrected cut at a half centre.** -/
theorem half_corrected {C : ℝ} (hC : 1 ≤ C) : ∃ c K₀ : ℝ, 0 < c ∧ 0 < K₀ ∧
    ∀ {T : StackHalfBridge} {ρ R' r₀ : ℝ}, T.valid ρ → ρ ≤ 1/400 → 0 < r₀ → r₀ < R' → R' ≤ 4*ρ → T.a*(Real.cosh 1+1) ≤ r₀ →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → μ*(1+2*C) ≤ c*r₀ → freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
    ∀ {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => 0+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring r₀ R') C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖0+L (collarGraph T ρ d x)‖ = 1) →
      ∀ {d : ℝ}, d = 1 ∨ d = -1 →
      let Γ := graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ d y)
      let f := fun x => flatRadius (halfPlaneAt L (Γ x))
      let I := Icc (-(Real.pi/2)) (Real.pi/2)
      (∀ R, r₀+2*(K₀*μ) < R → R+2*(K₀*μ) < R' → ∃ g, levelCurve I f r₀ R' R g) ∧
        ∀ q, sourceEq M β ν r w q → (∀ x ∈ halfPlane ∩ ring r₀ R', q (0+L (collarGraph T ρ d x)) = 0) →
          ∀ {R g}, levelCurve I f r₀ R' R g → ∀ R₁ ∈ Ioo r₀ R', ∀ K : E3 → E3, killing K → (∀ X, ⟪K X,X⟫ = 0) →
            curveFlux K Γ halfPlane g (Real.pi/2) = cutFlux K Γ halfPlane R₁ (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨A,hA,flat⟩ := halfPlaneAt_flat
  obtain ⟨c,K₀,hc,hK₀,main⟩ := side_close (show 0 < C by linarith) hA
  obtain ⟨c₂,hc₂,rim⟩ := side_edge
  refine ⟨min (min c c₂) (1/(16*K₀)),K₀,by positivity,hK₀,?_⟩
  intro T ρ R' r₀ hv hρ1 h₀ h₁ hR' ha₀ M ν r w μ η V β hν ext hV fl sm hw hη hμ free curve L side sph d hd Γ f I
  have pp := Real.pi_pos
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have ρ0 : 0 < ρ := by linarith
  have hR1 : R' ≤ 1 := by linarith
  have mem {φ r : ℝ} (hφ : φ ∈ I) (hr : r ∈ Ioo r₀ R') : r • cutNormal φ ∈ halfPlane ∩ ring r₀ R' := by
    have := flatRadius_cut (h₀.trans hr.1) φ
    exact ⟨cut_mem (h₀.trans hr.1).le hφ,by rw [this]; exact hr.1,by rw [this]; exact hr.2⟩
  have half : (r₀+R')/2 ∈ Ioo r₀ R' := ⟨by linarith,by linarith⟩
  have I0 : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,sgn⟩ := side_sign hν halfPlane_unique (ring_open r₀ R') side (halfRing_connected h₀ h₁) ⟨_,mem I0 half⟩ hd
  obtain ⟨reg,inj,near⟩ := main ext hV fl sm hw hη halfPlane_unique h₀ (h₁.le.trans hR1) hR1
    (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) h₀.le)) side hd hs sgn
  have near := near (flat L) fun x hx => ⟨by
      have hv' := hv
      obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := hv'
      have t : x ∈ tailPlane T.a ρ := ⟨hx.1,ha₀.trans hx.2.1.le,(hx.2.2.trans_le hR').le⟩
      have n : ‖collarGraph T ρ d x-sphereChartXAxis‖ ≤ 15*ρ := half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 ρ0 (by linarith) hb
        (collar_patch hv hd t)
      refine closedBall_subset_closedBall' ?_
      rw [zero_add,dist_eq_norm,← map_sub,L.norm_map]
      linarith,by
      change chartPlane (L.symm (0+L (collarGraph T ρ d x))) = x
      rw [zero_add,L.symm_apply_apply]
      exact (plane_collar (by linarith) (hx.2.2.trans_le hR').le).1⟩
  obtain ⟨-,-,Ψ,-,-,-,ch⟩ := side d hd _ (mem I0 half)
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ (chart_point ch))
  refine ⟨fun R l₁ l₂ => ?_,fun q eq q0 R g hg R₁ hR₁ K hK tan => ?_⟩
  · have small : 16*(K₀*μ) ≤ r₀ := by
      have h := hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le)
      have h' : μ ≤ 1/(16*K₀)*r₀ := (le_mul_of_one_le_right μ0 (by linarith)).trans h
      calc 16*(K₀*μ) = 16*K₀*μ := by ring
        _ ≤ 16*K₀*(1/(16*K₀)*r₀) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = r₀ := by field_simp
    have pI : -(Real.pi/2) < Real.pi/2 := by linarith
    obtain ⟨g₀,cg,hg⟩ := radial_level (uniqueDiffOn_Icc pI) near (fun φ hφ r hr => mem hφ hr) (by positivity) small h₀
      (by linarith : r₀ < R-2*(K₀*μ)) l₂
    obtain ⟨g,sg,eg⟩ := extend_two pI cg
    refine ⟨g,sg,fun φ hφ => ?_⟩
    rw [eg hφ]
    exact ⟨⟨by linarith [(hg φ hφ).1.1],by linarith [(hg φ hφ).1.2]⟩,(hg φ hφ).2⟩
  · rw [← curveFlux_const]
    refine ring_flux_half hK tan h₀ reg inj (fun x hx => side_minimal eq side hd hs sgn hx (q0 x (interior_subset hx)) fun z _ => rfl)
      (fun x hx x0 => ?_) hg.1 contDiff_const (fun φ hφ => (hg.2 φ hφ).1) fun _ _ => hR₁
    have wide {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
        (hf : DifferentiableWithinAt ℝ f (halfPlane ∩ ring r₀ R') x) : DifferentiableWithinAt ℝ f halfPlane x :=
      (differentiableWithinAt_inter ((ring_open _ _).mem_nhds hx.2)).mp hf
    have nb : 𝓝[halfPlane ∩ ring r₀ R'] x = 𝓝[halfPlane] x :=
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds ((ring_open r₀ R').mem_nhds hx.2))
    have hs' : |s*d| = 1 := by rw [abs_mul,hs,hd',one_mul]
    have es : s*d*d = s := by rw [mul_assoc,dd,mul_one]
    obtain ⟨-,he⟩ := hw.edge free curve hV inter_subset_left side sph hs'
    obtain ⟨Ψ,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := he d hd x hx x0
    rw [es] at e₆
    have b : |w (0+L (collarGraph T ρ d x))| ≤ μ := by
      have e : 0+L (collarGraph T ρ d x) = Ψ x := e₂.self_of_nhdsWithin hx.1
      rw [e]; exact hw.bound _ (chart_point e₃)
    have μc : μ ≤ c₂ := by
      have h := hμ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) h₀.le)
      exact (le_mul_of_one_le_right μ0 (by linarith)).trans (h.trans (mul_le_of_le_one_right hc₂.le (h₁.le.trans hR1)))
    have eΓ : Γ =ᶠ[𝓝[halfPlane] x] auxiliaryChartGraph β (fun y => 0+L (collarGraph T ρ d y))
        (fun z => s • unitCross (fderivWithin ℝ (fun y => 0+L (collarGraph T ρ d y)) halfPlane z))
        (fun y => w (0+L (collarGraph T ρ d y))) := by
      rw [← nb]
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Γ,comp_apply,graphOver,sgn z hz]
      rfl
    have e₀ := eΓ.self_of_nhdsWithin hx.1
    have dv : DifferentiableWithinAt ℝ (fun y => w (0+L (collarGraph T ρ d y))) halfPlane x := by
      have := (hw.smooth _ _ x e₃ e₁).differentiableWithinAt (by norm_num)
      exact this.congr_of_eventuallyEq (e₂.mono fun z hz => congrArg w hz) (congrArg w (e₂.self_of_nhdsWithin hx.1))
    have key := rim fl sm halfPlane_unique hs e₁ e₂ e₃ free e₄ e₅ e₆ dv (b.trans_lt hη) (b.trans μc) e₇
      ((wide (reg.differentiableOn (by norm_num) x hx)).congr_of_eventuallyEq eΓ.symm e₀.symm)
      (by rw [← eΓ.fderivWithin_eq e₀]; exact inj x hx)
    rw [← e₀,← eΓ.fderivWithin_eq e₀] at key
    exact key

end SteklovLean.Realization.Flux
