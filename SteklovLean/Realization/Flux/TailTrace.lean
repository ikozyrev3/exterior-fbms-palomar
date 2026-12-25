module

public import SteklovLean.Realization.Flux.CapSource
public import SteklovLean.Realization.Flux.Regraph
public import SteklovLean.Realization.Flux.SideJets

@[expose] public section

/-!
# The corrected tails at full and half centres

`full_trace`, `half_trace`: the corrected tail of a bridge is, near the cut of horizontal radius `R`, the graph of a function `g` in the
frame of the bridge, the trace of `g` differs from the original trace by `O(μ)` in the scaled `C¹` norm, and the flux of a Killing
field through the corrected cut is the flux of the graph of `g`.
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

/-- The coordinates of the frame at a full centre. -/
def fullSpace (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (X : E3) : E3 := L.symm (X-p)

/-- The coordinates of the vertical chart at a half centre. -/
def halfSpace (L : E3 ≃ₗᵢ[ℝ] E3) (X : E3) : E3 := sphereChartInverse (L.symm X)

theorem fullSpace_map (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) : spaceMap (fullSpace p L) univ 1 := by
  let P : E3 →L[ℝ] E3 := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d (X : E3) : HasFDerivAt (fullSpace p L) P X := P.hasFDerivAt.comp X ((hasFDerivAt_id X).sub_const p)
  have n : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact (L.symm.norm_map v).le
  refine ⟨convex_univ,fun X _ => ?_,fun X _ => by rw [(d X).fderiv]; exact n,fun X _ Y _ => by rw [(d X).fderiv,(d Y).fderiv]; simp⟩
  exact (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt

theorem halfSpace_map : ∃ A : ℝ, 1 ≤ A ∧ ∀ L : E3 ≃ₗᵢ[ℝ] E3, spaceMap (halfSpace L) (closedBall (L sphereChartXAxis) (1/4)) A := by
  obtain ⟨A,H,-,-,b,l,d⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨max 1 (max A H),le_max_left _ _,fun L => ?_⟩
  let S : E3 →L[ℝ] E3 := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have mem {X : E3} (h : X ∈ closedBall (L sphereChartXAxis) (1/4)) : L.symm X ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall_iff_norm] at h ⊢
    rw [← L.norm_map,map_sub,L.apply_symm_apply]
    exact h
  have D {X : E3} (h : X ∈ closedBall (L sphereChartXAxis) (1/4)) :
      HasFDerivAt (halfSpace L) ((fderiv ℝ sphereChartInverse (L.symm X)).comp S) X := (d _ (mem h)).hasFDerivAt.comp X S.hasFDerivAt
  have norm (T : E3 →L[ℝ] E3) : ‖T.comp S‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      refine (T.le_opNorm _).trans ?_
      change ‖T‖*‖L.symm v‖ ≤ _
      rw [L.symm.norm_map]
  refine ⟨convex_closedBall _ _,fun X hX => ?_,fun X hX => ?_,fun X hX Y hY => ?_⟩
  · have ne := (sphereChartInverse_small le_rfl (mem_closedBall_iff_norm.mp (mem hX))).1
    have h₁ := (sphereChartInverse_contDiffAt_of_not_southPole _ ne).of_le (le_top : (2 : WithTop ℕ∞) ≤ _)
    exact h₁.comp X S.contDiff.contDiffAt
  · rw [(D hX).fderiv]
    exact (norm _).trans ((b _ (mem hX)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · rw [(D hX).fderiv,(D hY).fderiv,← ContinuousLinearMap.sub_comp]
    refine (norm _).trans ((l _ (mem hX) _ (mem hY)).trans ?_)
    rw [← map_sub,L.symm.norm_map]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

/-- **The corrected tail at a full centre.** -/
theorem full_trace {C : ℝ} (hC : 1 ≤ C) : ∃ c E : ℝ, 0 < c ∧ 0 < E ∧
    ∀ {T : FullBridge} {r₀ : ℝ}, 0 < r₀ → 4*r₀ ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → 0 ≤ μ → μ ≤ c*r₀ →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => p+L (flatGraph (T.f d) y)) univ (univ ∩ ring r₀ (4*r₀)) C → ∀ {R r₁ : ℝ}, r₁ ≤ r₀ → 2*r₀ < R → R < 3*r₀ →
      ∀ d, d = 1 ∨ d = -1 → ∃ g : Plane → ℝ, nearTrace univ fullAngles R (E*μ) (T.f d) g ∧ ∀ {K : E3 → E3}, killing K → ∀ {g₁ : ℝ → ℝ},
        levelCurve univ (fullTailRadius β ν w T p L d) r₁ (4*r₀) R g₁ →
          curveFlux K (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f d) y)) univ g₁ Real.pi =
            cutFlux K (fun y => p+L (flatGraph g y)) univ R (-Real.pi) Real.pi := by
  obtain ⟨c₁,_,hc₁,_,close⟩ := side_close (show 0 < C by linarith) (le_refl (1:ℝ))
  obtain ⟨c₂,K₂,hc₂,hK₂,jets⟩ := side_jets (show 0 < C by linarith) (le_refl (1:ℝ))
  let N := max 1 K₂
  have hN : 1 ≤ N := le_max_left _ _
  have NK : K₂ ≤ N := le_max_right _ _
  refine ⟨min (min c₁ c₂/(1+2*C)) (1/(26*N)),20*N^2,by positivity,by positivity,?_⟩
  intro T r₀ h₀ hr M ν r w μ η V β hν ext hV fl sm hw hη μ0 hμ p L side R r₁ hr₁ hR hR' d hd
  have μ₁ : μ*(1+2*C) ≤ min c₁ c₂*r₀ := by
    have := mul_le_mul_of_nonneg_right (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)) (show 0 ≤ 1+2*C by linarith)
    calc μ*(1+2*C) ≤ min c₁ c₂/(1+2*C)*r₀*(1+2*C) := this
      _ = _ := by field_simp
  have μ₂ : 26*(N*μ) ≤ r₀ := by
    have := mul_le_mul_of_nonneg_left (hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le)) (show 0 ≤ 26*N by positivity)
    calc 26*(N*μ) = 26*N*μ := by ring
      _ ≤ 26*N*(1/(26*N)*r₀) := this
      _ = r₀ := by field_simp
  have half : 2*r₀ ∈ Ioo r₀ (4*r₀) := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,sgn⟩ := side_sign hν uniqueDiffOn_univ (ring_open r₀ (4*r₀)) side
    (by rw [univ_inter]; exact ring_connected h₀) ⟨_,mem_univ _,(mem_ring_cut (φ := 0) (h₀.trans half.1)).mpr half⟩ hd
  obtain ⟨reg,inj,-⟩ := close ext hV fl sm hw hη uniqueDiffOn_univ h₀ (by linarith) hr
    (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)) side hd hs sgn
  obtain ⟨j₁,j₂⟩ := jets ext hV fl sm hw hη uniqueDiffOn_univ h₀ (by linarith) hr
    (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le)) side hd hs sgn (fullSpace_map p L) fun x _ => subset_univ _
  have q0 : 0 ≤ μ/r₀ := by positivity
  obtain ⟨g,ng,cg⟩ := regraph hN (I := univ) (p := Real.pi) (.inl ⟨rfl,rfl,rfl⟩) uniqueDiffOn_univ (κ := fullSpace p L) (S := fun Y => p+L Y)
    (Γ := graphOver β ν w ∘ fun y => p+L (flatGraph (T.f d) y)) (Φ := fun y => p+L (flatGraph (T.f d) y)) (f := T.f d) h₀ μ0 μ₂ hr₁ hR hR'
    reg inj (fun x hx => ((fullSpace_map p L).smooth _ (mem_univ _)).comp_contDiffWithinAt x (reg x hx))
    (fun x _ => by simp [fullSpace]) (fun x _ => by simp [fullSpace]) (fun x hx => by
      obtain ⟨-,-,a,T',B',b₁,b₂,b₃,b₄⟩ := j₁ x hx
      exact ⟨a.trans (mul_le_mul_of_nonneg_right NK μ0),T',B',b₁,b₂,b₃.trans (mul_le_mul_of_nonneg_right NK q0),b₄.trans NK⟩)
    (fun x y h => (j₂ x y h).trans (by gcongr)) fun h => (univ_ne_half h).elim
  exact ⟨g,⟨ng.1.mono (subset_univ _),fun θ _ => ng.2 θ (mem_univ _)⟩,fun {K} hK {g₁} lc => cg hK lc⟩

/-- **The corrected edges lie on the sphere.** -/
theorem tail_edge : ∃ c : ℝ, 0 < c ∧ ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) → heightOn M r μ w → μ < η → μ ≤ c →
    freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) → ∀ {Φ : ℝ → Plane → E3} {r₀ R' C : ℝ},
      sideCharted M r Φ halfPlane (halfPlane ∩ ring r₀ R') C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖Φ d x‖ = 1) → ∀ {d s : ℝ}, d = 1 ∨ d = -1 → |s| = 1 →
      (∀ x ∈ halfPlane ∩ ring r₀ R', ν (Φ d x) = s • unitCross (fderivWithin ℝ (Φ d) halfPlane x)) →
      ContDiffOn ℝ 2 (graphOver β ν w ∘ Φ d) (halfPlane ∩ ring r₀ R') →
      (∀ x ∈ halfPlane ∩ ring r₀ R', Injective (fderivWithin ℝ (graphOver β ν w ∘ Φ d) halfPlane x)) →
      ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖graphOver β ν w (Φ d x)‖ = 1 := by
  obtain ⟨c₂,hc₂,rim⟩ := side_edge
  refine ⟨c₂,hc₂,?_⟩
  intro M ν r w μ η V β hV fl sm hw hη μc free curve Φ r₀ R' C side sph d s hd hs sgn reg inj x hx x0
  have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  have nb : 𝓝[halfPlane ∩ ring r₀ R'] x = 𝓝[halfPlane] x := ring_nhds hx.2
  have hs' : |s*d| = 1 := by rw [abs_mul,hs,hd',one_mul]
  have es : s*d*d = s := by rw [mul_assoc,dd,mul_one]
  obtain ⟨-,he⟩ := hw.edge free curve hV inter_subset_left side sph hs'
  obtain ⟨Ψ,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := he d hd x hx x0
  rw [es] at e₆
  have b : |w (Φ d x)| ≤ μ := by
    rw [show Φ d x = Ψ x from e₂.self_of_nhdsWithin hx.1]; exact hw.bound _ (chart_point e₃)
  have eΓ : graphOver β ν w ∘ Φ d =ᶠ[𝓝[halfPlane] x] auxiliaryChartGraph β (Φ d)
      (fun z => s • unitCross (fderivWithin ℝ (Φ d) halfPlane z)) (fun y => w (Φ d y)) := by
    rw [← nb]
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [comp_apply,graphOver,sgn z hz]
    rfl
  have e₀ := eΓ.self_of_nhdsWithin hx.1
  have dv : DifferentiableWithinAt ℝ (fun y => w (Φ d y)) halfPlane x := by
    have := (hw.smooth _ _ x e₃ e₁).differentiableWithinAt (by norm_num)
    exact this.congr_of_eventuallyEq (e₂.mono fun z hz => congrArg w hz) (congrArg w (e₂.self_of_nhdsWithin hx.1))
  have wide : DifferentiableWithinAt ℝ (graphOver β ν w ∘ Φ d) halfPlane x :=
    (reg.differentiableOn (by norm_num) x hx).mono_of_mem_nhdsWithin (by rw [← nb]; exact self_mem_nhdsWithin)
  have key := rim fl sm halfPlane_unique hs e₁ e₂ e₃ free e₄ e₅ e₆ dv (b.trans_lt hη) (b.trans μc) e₇
    (wide.congr_of_eventuallyEq eΓ.symm e₀.symm) (by rw [← eΓ.fderivWithin_eq e₀]; exact inj x hx)
  rw [← e₀] at key
  exact key.1

/-- **The corrected tail at a half centre.** -/
theorem half_trace {C : ℝ} (hC : 1 ≤ C) : ∃ c E : ℝ, 0 < c ∧ 0 < E ∧
    ∀ {T : StackHalfBridge} {r₀ : ℝ}, T.valid r₀ → r₀ ≤ 1/400 → T.a*(Real.cosh 1+1) ≤ r₀ → 0 < r₀ →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → 0 ≤ μ → μ ≤ c*r₀ → freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
    ∀ {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => 0+L (collarGraph T r₀ d y)) halfPlane (halfPlane ∩ ring r₀ (4*r₀)) C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ (4*r₀), x.1 = 0 → ‖0+L (collarGraph T r₀ d x)‖ = 1) →
      ∀ {R r₁ : ℝ}, r₁ ≤ r₀ → 2*r₀ < R → R < 3*r₀ →
      ∀ d, d = 1 ∨ d = -1 → ∃ g : Plane → ℝ, nearTrace halfPlane halfAngles R (E*μ) (T.collar r₀ d) g ∧
        ∀ {K : E3 → E3}, killing K → ∀ {g₁ : ℝ → ℝ},
        levelCurve halfAngles (halfTailRadius β ν w T r₀ L d) r₁ (4*r₀) R g₁ →
          curveFlux K (graphOver β ν w ∘ fun y => 0+L (collarGraph T r₀ d y)) halfPlane g₁ (Real.pi/2) =
            cutFlux K (fun y => L (chartGraph g y)) halfPlane R (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨A,hA,flat⟩ := halfSpace_map
  obtain ⟨c₁,_,hc₁,_,close⟩ := side_close (show 0 < C by linarith) hA
  obtain ⟨c₂,K₂,hc₂,hK₂,jets⟩ := side_jets (show 0 < C by linarith) hA
  obtain ⟨c₃,hc₃,rim⟩ := tail_edge
  let N := max 1 K₂
  have hN : 1 ≤ N := le_max_left _ _
  have NK : K₂ ≤ N := le_max_right _ _
  refine ⟨min (min c₁ c₂/(1+2*C)) (min c₃ (1/(26*N))),20*N^2,by positivity,by positivity,?_⟩
  intro T r₀ hv hρ1 ha₀ h₀ M ν r w μ η V β hν ext hV fl sm hw hη μ0 hμ free curve L side sph R r₁ hr₁ hR hR' d hd
  have hr : 4*r₀ ≤ 1 := by linarith
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
  have μ₁ : μ*(1+2*C) ≤ min c₁ c₂*r₀ := by
    have := mul_le_mul_of_nonneg_right (hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)) (show 0 ≤ 1+2*C by linarith)
    calc μ*(1+2*C) ≤ min c₁ c₂/(1+2*C)*r₀*(1+2*C) := this
      _ = _ := by field_simp
  have μ₃ : μ ≤ c₃ := (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h₀.le)).trans
    (mul_le_of_le_one_right hc₃.le (by linarith))
  have μ₂ : 26*(N*μ) ≤ r₀ := by
    have := mul_le_mul_of_nonneg_left (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) h₀.le))
      (show 0 ≤ 26*N by positivity)
    calc 26*(N*μ) = 26*N*μ := by ring
      _ ≤ 26*N*(1/(26*N)*r₀) := this
      _ = r₀ := by field_simp
  have half : 2*r₀ ∈ Ioo r₀ (4*r₀) := ⟨by linarith,by linarith⟩
  have pp := Real.pi_pos
  have I0 : (0:ℝ) ∈ halfAngles := ⟨by linarith,by linarith⟩
  obtain ⟨s,hs,sgn⟩ := side_sign hν halfPlane_unique (ring_open r₀ (4*r₀)) side (halfRing_connected h₀ (by linarith))
    ⟨_,cut_mem (by linarith) I0,(mem_ring_cut (φ := 0) (h₀.trans half.1)).mpr half⟩ hd
  obtain ⟨reg,inj,-⟩ := close ext hV fl sm hw hη halfPlane_unique h₀ (by linarith) hr
    (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)) side hd hs sgn
  have ball : ∀ x ∈ halfPlane ∩ ring r₀ (4*r₀), closedBall (0+L (collarGraph T r₀ d x)) (1/100) ⊆ closedBall (L sphereChartXAxis) (1/4) := by
    intro x hx
    have hv' := hv
    obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := hv'
    have t : x ∈ tailPlane T.a r₀ := ⟨hx.1,ha₀.trans hx.2.1.le,hx.2.2.le⟩
    have n : ‖collarGraph T r₀ d x-sphereChartXAxis‖ ≤ 15*r₀ := half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 h₀ (by linarith) hb
      (collar_patch hv hd t)
    refine closedBall_subset_closedBall' ?_
    rw [zero_add,dist_eq_norm,← map_sub,L.norm_map]
    linarith
  obtain ⟨j₁,j₂⟩ := jets ext hV fl sm hw hη halfPlane_unique h₀ (by linarith) hr
    (μ₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h₀.le)) side hd hs sgn (flat L) ball
  have back {X : E3} (hX : X ∈ closedBall (L sphereChartXAxis) (1/4)) : L (sphereChart (halfSpace L X)) = X := by
    have ne : L.symm X+sphereChartXAxis ≠ 0 := by
      refine (sphereChartInverse_small (r := 1/4) le_rfl ?_).1
      rw [mem_closedBall_iff_norm] at hX
      rw [← L.norm_map,map_sub,L.apply_symm_apply]
      exact hX
    rw [halfSpace,sphereChart_rightInverse _ ne,L.apply_symm_apply]
  have base : ∀ x ∈ halfPlane ∩ ring r₀ (4*r₀), halfSpace L (0+L (collarGraph T r₀ d x)) = flatGraph (T.collar r₀ d) x := fun x hx => by
    rw [halfSpace,zero_add,L.symm_apply_apply]
    refine sphereChartInverse_leftInverse_of_denom_pos _ ?_
    have h₁ : (articlePregluingVerticalGraphPoint (T.collar r₀ d) x).ofLp 0 = x.1 := articlePregluingVerticalGraphPoint_coord0 _ _
    have h₂ : |x.1| ≤ flatRadius x := by
      refine Real.abs_le_sqrt ?_
      unfold articlePregluingRadiusSq
      linarith [sq_nonneg x.2]
    unfold sphereChartDenom
    rw [h₁]
    linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint (T.collar r₀ d) x‖,le_abs_self x.1,hx.2.2]
  have q0 : 0 ≤ μ/r₀ := by positivity
  obtain ⟨g,ng,cg⟩ := regraph hN (I := halfAngles) (p := Real.pi/2) (.inr ⟨rfl,rfl,rfl⟩) halfPlane_unique (κ := halfSpace L)
    (S := fun Y => L (sphereChart Y))
    (Γ := graphOver β ν w ∘ fun y => 0+L (collarGraph T r₀ d y)) (Φ := fun y => 0+L (collarGraph T r₀ d y)) (f := T.collar r₀ d) h₀ μ0 μ₂ hr₁ hR hR'
    reg inj (fun x hx => ((flat L).smooth _ (j₁ x hx).1).comp_contDiffWithinAt x (reg x hx))
    (fun x hx => back (j₁ x hx).1) base (fun x hx => by
      obtain ⟨-,-,a,T',B',b₁,b₂,b₃,b₄⟩ := j₁ x hx
      exact ⟨a.trans (mul_le_mul_of_nonneg_right NK μ0),T',B',b₁,b₂,b₃.trans (mul_le_mul_of_nonneg_right NK q0),b₄.trans NK⟩)
    (fun x y h => (j₂ x y h).trans (by gcongr)) fun _ x hx x0 => by
      have n := rim hV fl sm hw hη μ₃ free curve side sph hd hs sgn reg inj x hx x0
      change (sphereChartInverse (L.symm (graphOver β ν w (0+L (collarGraph T r₀ d x))))).ofLp 0 = 0
      rw [sphereChartInverse_axis_coord,L.symm.norm_map,n]
      norm_num
  exact ⟨g,ng,fun {K} hK {g₁} lc => cg hK lc⟩

end SteklovLean.Realization.Flux
