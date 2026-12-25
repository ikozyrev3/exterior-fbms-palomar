module

public import SteklovLean.Realization.Finite.FullCollarNhds
public import SteklovLean.Realization.Flux.ChartTransition
public import SteklovLean.Realization.Flux.CoreAssembly

@[expose] public section

/-!
# Full centres: from the core to the cuts

`full_cap_carry`: let the corrected surface of a full bridge be given by the height `u` over the core and by the heights `v (±1)`
over its two graphs, `u = v d ∘ polarMap rad` on the tails. If the corrected graphs are immersed and minimal between the core and
the cuts, the flux through the two cuts `r = R` is the flux through the two ends `σ = ±S` of the core.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory intervalIntegral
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

/-- The open ring `r₁ < |x| < r₂`. -/
def ring (r₁ r₂ : ℝ) : Set Plane := {x | r₁ < flatRadius x ∧ flatRadius x < r₂}

theorem ring_open (r₁ r₂ : ℝ) : IsOpen (ring r₁ r₂) :=
  (isOpen_lt continuous_const flatRadius_continuous).inter (isOpen_lt flatRadius_continuous continuous_const)

/-- The horizontal radius of a full bridge. -/
def fullRad (T : FullBridge) (y : Plane) : ℝ := forcedRadius false T.χ T.a T.k T.b T.c y.2 y.1

/-- The corrected graph on the side `d`. -/
def sideGraph (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (β : Phase × ℝ → Phase) (s : ℝ) (v : ℝ → Plane → ℝ) (d : ℝ) : Plane → E3 :=
  auxiliaryChartGraph β (fun y => p+L (flatGraph (T.f d) y))
    (fun z => (s*d) • unitCross (fderiv ℝ (fun y => p+L (flatGraph (T.f d) y)) z)) (v d)

theorem fullRad_facts {T : FullBridge} {ρ : ℝ} (hv : T.valid ρ) :
    ContDiff ℝ ∞ (fullRad T) ∧ (∀ y, |fullRad T y-T.a*Real.cosh y.1| ≤ T.a/2) ∧ (∀ y, 0 < fullRad T y) ∧
    (∀ σ φ, fullRad T (σ,φ+2*Real.pi) = fullRad T (σ,φ)) ∧
    ∀ (d : ℝ) (y : Plane), |d| = 1 → 1 < d*y.1 → 0 < d*(fullRad T y*fderiv ℝ (fullRad T) y (1,0)) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := hv
  have sm : ContDiff ℝ ∞ (fullRad T) := forced_radius_smooth c1 false T.a T.k T.b T.c
  have dev (y : Plane) : |fullRad T y-T.a*Real.cosh y.1| ≤ T.a/2 := full_deviation c1 c2 c3 c4 c5 d1 d2 d3 y.1 y.2
  refine ⟨sm,dev,fun y => ?_,fun σ φ => ?_,fun d y hd h => ?_⟩
  · linarith [(abs_le.mp (dev y)).1,mul_le_mul_of_nonneg_left (Real.one_le_cosh y.1) d1.le]
  · unfold fullRad
    simp only [← fullRadius_coe,Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
  · rw [← (polarMap_deriv (sm.contDiffAt.differentiableAt (by simp))).2.2.2]
    exact (fullHorizontal_det (φ := y.2) c1 c2 c3 c4 c5 d1 d2 d3 hd h).2

/-- On its tails the core is a graph over the horizontal position. -/
theorem full_tail_graph {T : FullBridge} {ρ d : ℝ} (hv : T.valid ρ) (ht : T.tailed ρ) (hd : |d| = 1) {y : Plane} (h₀ : 0 ≤ d*y.1)
    (h₁ : T.a*(Real.cosh 1+1) ≤ fullRad T y) (h₂ : fullRad T y ≤ ρ) :
    T.core y = flatGraph (T.f d) (polarMap (fullRad T) y) := by
  have e : fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) = fullRad T y := fullRadius_coe _ _ _ _ _ _ _
  have h := full_core_on_collar hv ht hd (q := (y.1,(y.2 : Real.Angle))) h₀ (by rw [e]; exact h₁) (by rw [e]; exact h₂)
  rw [e] at h
  exact h.symm

/-- The corrected core and the corrected graph agree on a tail. -/
theorem full_tail_corrected {T : FullBridge} {ρ d s : ℝ} (hv : T.valid ρ) (ht : T.tailed ρ) (hd : |d| = 1) {p : E3}
    {L : E3 ≃ₗᵢ[ℝ] E3} {β : Phase × ℝ → Phase} {u : Plane → ℝ} {v : ℝ → Plane → ℝ} {y : Plane} (h₀ : 1 < d*y.1)
    (h₁ : T.a*(Real.cosh 1+1) < fullRad T y) (h₂ : fullRad T y < ρ)
    (reg : DifferentiableAt ℝ (T.f d) (polarMap (fullRad T) y)) (hu : u y = v d (polarMap (fullRad T) y)) :
    correctedMap T.core p L β s u y = sideGraph T p L β s v d (polarMap (fullRad T) y) := by
  obtain ⟨sm,-,-,-,det⟩ := fullRad_facts hv
  obtain ⟨dT,-,-,dt⟩ := polarMap_deriv (rad := fullRad T) (y := y) (sm.contDiffAt.differentiableAt (by simp))
  refine graph_transition (T := polarMap (fullRad T)) (d := d) ?_ dT.differentiableAt ?_ hd (by rw [dt]; exact det d y hd h₀) rfl hu
  · filter_upwards [(show Continuous fun z : Plane => d*z.1 by fun_prop).continuousAt.eventually_const_lt h₀,
      sm.continuous.continuousAt.eventually_const_lt h₁,sm.continuous.continuousAt.eventually_lt_const h₂] with z a b c
    simp only [comp_apply]
    rw [full_tail_graph hv ht hd (by linarith) b.le c.le]
  · have : DifferentiableAt ℝ (flatGraph (T.f d)) (polarMap (fullRad T) y) := by
      unfold flatGraph articlePregluingVerticalGraphPoint
      fun_prop
    exact (L.toContinuousLinearEquiv.differentiableAt.comp _ this).const_add p

/-- **The flux through the cuts is the flux out of the core.** -/
theorem full_cap_carry {T : FullBridge} {ρ s S R R' r₀ : ℝ} (hv : T.valid ρ) (ht : T.tailed ρ) (hS : 1 < S)
    (S₀ : T.a*(Real.cosh 1+1) ≤ r₀) (S₁ : r₀ < T.a*(Real.cosh S-1/2)) (S₂ : T.a*(Real.cosh S+1/2) < ρ) (hR : ρ ≤ R) (hR' : R < R')
    {K : E3 → E3} (hK : killing K) {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {β : Phase × ℝ → Phase} {u : Plane → ℝ} {v : ℝ → Plane → ℝ}
    (reg₀ : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring (r₀) R', DifferentiableAt ℝ (T.f d) x)
    (reg : ∀ d, d = 1 ∨ d = -1 → ContDiffOn ℝ 2 (sideGraph T p L β s v d) (ring (r₀) R'))
    (inj : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring (r₀) R', Injective (fderiv ℝ (sideGraph T p L β s v d) x))
    (min0 : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring (r₀) R',
      secondTrace (unitCross (fderiv ℝ (sideGraph T p L β s v d) x)) (sideGraph T p L β s v d) x = 0)
    (link : ∀ d, d = 1 ∨ d = -1 → ∀ y ∈ coreStrip false S, 1 < d*y.1 → r₀ < fullRad T y →
      u y = v d (polarMap (fullRad T) y)) :
    cutFlux K (sideGraph T p L β s v 1) univ R (-Real.pi) Real.pi+cutFlux K (sideGraph T p L β s v (-1)) univ R (-Real.pi) Real.pi =
      endFlux K (correctedMap T.core p L β s u) (fderivWithin ℝ (correctedMap T.core p L β s u) (coreStrip false S)) (-S) S Real.pi := by
  obtain ⟨sm,dev,pos,per,det⟩ := fullRad_facts hv
  have a0 : 0 < T.a := hv.2.1.1
  have c0 := Real.cosh_pos 1
  set W := ring (r₀) R' with eW
  have oW : IsOpen W := ring_open _ _
  have bd (d : ℝ) (hd : d = 1 ∨ d = -1) (φ : ℝ) : r₀ < fullRad T (d*S,φ) ∧ fullRad T (d*S,φ) < ρ := by
    have h := abs_le.mp (dev (d*S,φ))
    have e : Real.cosh (d*S) = Real.cosh S := by rcases hd with rfl | rfl <;> simp
    simp only [e] at h
    constructor <;> linarith
  have rn {r : ℝ} (hr : 0 < r) (φ : ℝ) : flatRadius (r • cutNormal φ) = r := flatRadius_cut hr φ
  have strip (d : ℝ) (hd : d = 1 ∨ d = -1) : stripIn W (fun t => fullRad T (d*S,t)) R Real.pi := by
    have m (φ r : ℝ) (hr : r ∈ Icc (fullRad T (d*S,φ)) R) : r • cutNormal φ ∈ W := by
      have l := (bd d hd φ).1
      have r0 : 0 < r := by linarith [hr.1,pos (d*S,φ)]
      exact ⟨by rw [rn r0]; linarith [hr.1],by rw [rn r0]; linarith [hr.2]⟩
    exact ⟨(sm.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),fun φ _ => ⟨pos _,(bd d hd φ).2.trans_le hR⟩,
      fun φ _ r hr => m φ r hr,fun φ _ r hr => by rw [oW.interior_eq]; exact m φ r (Ioo_subset_Icc_self hr)⟩
  have carry (d : ℝ) (hd : d = 1 ∨ d = -1) := annulus_full hK oW.uniqueDiffOn (reg d hd)
    (fun x hx => by rw [fderivWithin_of_isOpen oW hx]; exact inj d hd x hx)
    (fun x hx => min0 d hd x (interior_subset hx)) (strip d hd) (fun φ => per _ φ)
  have trans (d : ℝ) (hd : d = 1 ∨ d = -1) (φ : ℝ) (hφ : φ ∈ Icc (-Real.pi) Real.pi) :
      coreForm K (correctedMap T.core p L β s u) (fderivWithin ℝ (correctedMap T.core p L β s u) (coreStrip false S)) (0,1) (d*S,φ) =
        d*curveForm K (sideGraph T p L β s v d) (fderivWithin ℝ (sideGraph T p L β s v d) W) (fun t => fullRad T (d*S,t)) φ := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
    have d1 : 1 < d*(d*S) := by rw [← mul_assoc,dd,one_mul]; exact hS
    have mem : ((d*S,φ) : Plane) ∈ coreStrip false S := by
      refine coreStrip_sub false ⟨?_,hφ⟩
      rcases hd with rfl | rfl <;> constructor <;> simp <;> linarith
    have pr (y : Plane) (h₁ : r₀ < fullRad T y) (h₂ : fullRad T y < ρ) : polarMap (fullRad T) y ∈ W := by
      have r := rn (pos y) y.2
      exact ⟨by unfold polarMap; rw [r]; exact h₁,by unfold polarMap; rw [r]; linarith⟩
    obtain ⟨b₁,b₂⟩ := bd d hd φ
    have hp := pr _ b₁ b₂
    have cz : ContinuousAt (fun z : Plane => d*z.1) (d*S,φ) := by fun_prop
    refine curve_transition (coreStrip_unique false (by linarith) _ mem) mem (sm.contDiffAt.differentiableAt (by simp)) ?_
      (((reg d hd).contDiffAt (oW.mem_nhds hp)).differentiableAt (by norm_num)).differentiableWithinAt hd'
      (det d (d*S,φ) hd' d1)
    filter_upwards [self_mem_nhdsWithin,
      (cz.eventually_const_lt d1).filter_mono nhdsWithin_le_nhds,
      (sm.continuous.continuousAt.eventually_const_lt b₁).filter_mono nhdsWithin_le_nhds,
      (sm.continuous.continuousAt.eventually_lt_const b₂).filter_mono nhdsWithin_le_nhds] with z hz h₀ h₁ h₂
    exact ⟨pr z h₁ h₂,full_tail_corrected hv ht hd' h₀ (S₀.trans_lt h₁) h₂ (reg₀ d hd _ (pr z h₁ h₂)) (link d hd z hz h₀ h₁)⟩
  have flat (d : ℝ) : cutFlux K (sideGraph T p L β s v d) univ R (-Real.pi) Real.pi =
      cutFlux K (sideGraph T p L β s v d) W R (-Real.pi) Real.pi := by
    refine integral_congr fun φ _ => ?_
    have R0 : 0 < R := by linarith [pos (S,φ),(bd 1 (.inl rfl) φ).2,(show fullRad T (1*S,φ) = fullRad T (S,φ) by rw [one_mul])]
    have m : R • cutNormal φ ∈ W := ⟨by rw [rn R0]; linarith [(bd 1 (.inl rfl) φ).1,(bd 1 (.inl rfl) φ).2],by rw [rn R0]; exact hR'⟩
    simp only [cutDensity,fderivWithin_univ,fderivWithin_of_isOpen oW m]
  rw [flat,flat]
  have t₁ := trans 1 (.inl rfl)
  have t₂ := trans (-1) (.inr rfl)
  have c₁ := carry 1 (.inl rfl)
  have c₂ := carry (-1) (.inr rfl)
  simp only [one_mul (M := ℝ) S,neg_one_mul (α := ℝ) S] at t₁ t₂ c₁ c₂
  exact cap_flux (rad := fullRad T) Real.pi_pos.le (fun φ hφ => by rw [t₁ φ hφ,one_mul]) (fun φ hφ => t₂ φ hφ) c₁ c₂

end SteklovLean.Realization.Flux
