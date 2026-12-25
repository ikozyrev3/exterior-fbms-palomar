module

public import SteklovLean.Realization.Flux.FullCapCarry

@[expose] public section

/-!
# Half centres: from the core to the cuts

`half_cap_carry` is the statement of `full_cap_carry` at a half centre. The two graphs are defined on a half ring, so their
normals and all derivatives are taken from inside the half plane. On the edge of the half plane the corrected graphs lie on the
sphere and are orthogonal to it, and the Killing field is tangent to the sphere.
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
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The part of a ring in the closed half plane. -/
def halfRingOpen (r₁ r₂ : ℝ) : Set Plane := halfPlane ∩ ring r₁ r₂

theorem halfRing_unique (r₁ r₂ : ℝ) : UniqueDiffOn ℝ (halfRingOpen r₁ r₂) := halfPlane_unique.inter (ring_open _ _)

theorem halfRing_interior {r₁ r₂ : ℝ} {x : Plane} (h₀ : 0 < x.1) (h : x ∈ ring r₁ r₂) : x ∈ interior (halfRingOpen r₁ r₂) := by
  rw [mem_interior_iff_mem_nhds]
  exact inter_mem (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds h₀) fun y (hy : 0 < y.1) => hy.le)
    ((ring_open _ _).mem_nhds h)

theorem halfRing_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {r₁ r₂ : ℝ} {x : Plane}
    (h : x ∈ ring r₁ r₂) : fderivWithin ℝ f (halfRingOpen r₁ r₂) x = fderivWithin ℝ f halfPlane x :=
  fderivWithin_inter ((ring_open _ _).mem_nhds h)

/-- The horizontal radius of a half bridge. -/
def halfRad (T : StackHalfBridge) (y : Plane) : ℝ := forcedFactor T.χ T.a T.k T.c y.1 y.2

/-- The corrected graph on the side `d`, with the normal from inside the half plane. -/
def halfSideGraph (T : StackHalfBridge) (ρ : ℝ) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (β : Phase × ℝ → Phase) (s : ℝ) (v : ℝ → Plane → ℝ)
    (d : ℝ) : Plane → E3 :=
  auxiliaryChartGraph β (fun y => p+L (collarGraph T ρ d y))
    (fun z => (s*d) • unitCross (fderivWithin ℝ (fun y => p+L (collarGraph T ρ d y)) halfPlane z)) (v d)

theorem halfRad_facts {T : StackHalfBridge} {ρ : ℝ} (hv : T.valid ρ) :
    ContDiff ℝ ∞ (halfRad T) ∧ (∀ y ∈ halfStrip, |halfRad T y-T.a*Real.cosh y.1| ≤ T.a/2) ∧ (∀ y ∈ halfStrip, 0 < halfRad T y) ∧
    ∀ (d : ℝ), ∀ y ∈ halfStrip, |d| = 1 → 1 < d*y.1 → 0 < d*(halfRad T y*fderiv ℝ (halfRad T) y (1,0)) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := hv
  have sm : ContDiff ℝ ∞ (halfRad T) := forced_radius_smooth c1 true T.a T.k 0 T.c
  have dev (y : Plane) (hy : y ∈ halfStrip) : |halfRad T y-T.a*Real.cosh y.1| ≤ T.a/2 :=
    forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 y.1 hy
  have pos (y : Plane) (hy : y ∈ halfStrip) : 0 < halfRad T y := by
    linarith [(abs_le.mp (dev y hy)).1,mul_le_mul_of_nonneg_left (Real.one_le_cosh y.1) d1.le]
  refine ⟨sm,dev,pos,fun d y hy hd h => ?_⟩
  have dd : d*d = 1 := by nlinarith [sq_abs d]
  have e : (fun t => halfRad T (t,y.2)) = fun t => forcedRadius true T.χ T.a (d*T.k) 0 T.c y.2 (d*t) := by
    funext t
    have := forced_reflect c2 true T.a T.k 0 T.c y.2 (d*t) d hd
    rwa [← mul_assoc,dd,one_mul] at this
  have hk' : T.a*(14+3*|d*T.k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  have lo := forced_deriv_lower (half := true) (b := 0) (c := T.c) (φ := y.2) c1 c2 c3 c4 c5 d1 hk' (by simpa using d3) (fun _ => hy) h.le
  have p₁ : 0 < deriv (forcedRadius true T.χ T.a (d*T.k) 0 T.c y.2) (d*y.1) :=
    lt_of_lt_of_le (by have := Real.sinh_pos_iff.mpr (show 0 < d*y.1 by linarith); positivity) lo
  have h1 : HasDerivAt (fun t => d*t) d y.1 := by simpa using (hasDerivAt_id y.1).const_mul d
  have h2 := HasDerivAt.comp y.1 (differentiableAt_of_deriv_ne_zero p₁.ne').hasDerivAt h1
  have h3 : HasDerivAt (fun t => halfRad T (t,y.2)) (fderiv ℝ (halfRad T) y (1,0)) y.1 :=
    HasFDerivAt.comp_hasDerivAt y.1 (l := halfRad T) (f := fun t => (t,y.2))
      (sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt ((hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2))
  rw [e] at h3
  rw [h3.unique h2,mul_left_comm,mul_comm _ d,← mul_assoc d d,dd,one_mul]
  exact mul_pos (pos y hy) p₁

/-- **Auxiliary graphs in two charts, up to the edge.** -/
theorem graph_transition_within {β : Phase × ℝ → Phase} {Φ₁ Φ₂ : Plane → E3} {T : Plane → Plane} {W D : Set Plane}
    {u₁ u₂ : Plane → ℝ} {s₁ s₂ d : ℝ} {y : Plane} (uW : UniqueDiffWithinAt ℝ W y) (mem : y ∈ W)
    (e : ∀ᶠ z in 𝓝[W] y, T z ∈ D ∧ Φ₁ z = Φ₂ (T z)) (h₁ : DifferentiableAt ℝ Φ₁ y) (hT : DifferentiableAt ℝ T y)
    (hΦ : DifferentiableWithinAt ℝ Φ₂ D (T y)) (hd : |d| = 1) (det : 0 < d*planeDet (fderiv ℝ T y)) (hs : s₁*d = s₂)
    (hu : u₁ y = u₂ (T y)) :
    auxiliaryChartGraph β Φ₁ (fun z => s₁ • unitCross (fderiv ℝ Φ₁ z)) u₁ y =
      auxiliaryChartGraph β Φ₂ (fun z => s₂ • unitCross (fderivWithin ℝ Φ₂ D z)) u₂ (T y) := by
  have at0 := e.self_of_nhdsWithin mem
  have nh : W ∩ T ⁻¹' D ∈ 𝓝[W] y := by
    filter_upwards [self_mem_nhdsWithin,e] with z a b using ⟨a,b.1⟩
  have c := (hΦ.hasFDerivWithinAt.comp y hT.hasFDerivAt.hasFDerivWithinAt
    fun z (hz : z ∈ W ∩ T ⁻¹' D) => hz.2).mono_of_mem_nhdsWithin nh
  have c' : HasFDerivWithinAt Φ₁ ((fderivWithin ℝ Φ₂ D (T y)).comp (fderiv ℝ T y)) W y :=
    c.congr_of_eventuallyEq (e.mono fun z hz => hz.2) at0.2
  have e₂ : unitCross (fderiv ℝ Φ₁ y) = d • unitCross (fderivWithin ℝ Φ₂ D (T y)) := by
    rw [uW.eq h₁.hasFDerivAt.hasFDerivWithinAt c',unitCross_comp _ hd det]
  change (β ((Φ₁ y,(Ω (Φ₁ y))⁻¹ • s₁ • unitCross (fderiv ℝ Φ₁ y)),u₁ y)).1 =
    (β ((Φ₂ (T y),(Ω (Φ₂ (T y)))⁻¹ • s₂ • unitCross (fderivWithin ℝ Φ₂ D (T y))),u₂ (T y))).1
  rw [at0.2,e₂,hu,smul_smul s₁ d,hs]

/-- On its tails the core is a graph over the horizontal position. -/
theorem half_tail_graph {T : StackHalfBridge} {ρ d : ℝ} (hv : T.valid ρ) (hd : |d| = 1) {y : Plane} (hy : y ∈ halfStrip)
    (h₀ : 0 ≤ d*y.1) (h₁ : T.a*(Real.cosh 1+1) ≤ halfRad T y) (h₂ : halfRad T y ≤ ρ) :
    polarMap (halfRad T) y ∈ halfPlane ∧ coreChart T y = collarGraph T ρ d (polarMap (halfRad T) y) := by
  have pos := (halfRad_facts hv).2.2.1 y hy
  exact ⟨mul_nonneg pos.le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hy)),(core_on_collar hv hd hy h₀ h₁ h₂).symm⟩

/-- The edge of the corrected graph on the sphere is orthogonal to the position vector. -/
theorem half_edge_tangent {Γ : Plane → E3} {r₁ r₂ t e : ℝ} (he : e = 1 ∨ e = -1)
    (dif : DifferentiableWithinAt ℝ Γ (halfRingOpen r₁ r₂) (0,t)) (mem : ((0,t) : Plane) ∈ ring r₁ r₂)
    (edge : ∀ x ∈ halfRingOpen r₁ r₂, x.1 = 0 → ‖Γ x‖ = 1) :
    ⟪Γ (0,t),fderivWithin ℝ Γ (halfRingOpen r₁ r₂) (0,t) (0,e)⟫ = 0 := by
  have l : HasDerivAt (fun q : ℝ => ((0,t+e*q) : Plane)) (0,e) 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ?_
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul e).const_add t
  have near : ∀ᶠ q : ℝ in 𝓝 0, ((0,t+e*q) : Plane) ∈ halfRingOpen r₁ r₂ := by
    have c : ContinuousAt (fun q : ℝ => ((0,t+e*q) : Plane)) 0 := l.continuousAt
    filter_upwards [c.eventually_mem ((ring_open r₁ r₂).mem_nhds (by simpa using mem))] with q hq
    exact ⟨show (0:ℝ) ≤ 0 from le_rfl,hq⟩
  have p0 : ((0,t+e*0) : Plane) = (0,t) := by simp
  have g : HasDerivAt (fun q : ℝ => Γ (0,t+e*q)) (fderivWithin ℝ Γ (halfRingOpen r₁ r₂) (0,t) (0,e)) 0 := by
    have h : HasFDerivWithinAt Γ (fderivWithin ℝ Γ (halfRingOpen r₁ r₂) (0,t)) (halfRingOpen r₁ r₂) ((0,t+e*0) : Plane) := by
      rw [p0]; exact dif.hasFDerivWithinAt
    have := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun q : ℝ => ((0,t+e*q) : Plane)) (0:ℝ) h
      (l.hasDerivWithinAt (s := {q : ℝ | ((0,t+e*q) : Plane) ∈ halfRingOpen r₁ r₂})) fun q hq => hq
    exact this.hasDerivAt near
  have q := g.inner ℝ g
  have c : HasDerivAt (fun q : ℝ => ⟪Γ (0,t+e*q),Γ (0,t+e*q)⟫) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [near] with q hq
    rw [real_inner_self_eq_norm_sq,edge _ hq rfl,one_pow]
  have h := q.unique c
  rw [p0] at h
  linarith [real_inner_comm (Γ (0,t)) (fderivWithin ℝ Γ (halfRingOpen r₁ r₂) (0,t) (0,e))]

/-- **The flux through the cuts is the flux out of the core**, at a half centre. -/
theorem half_cap_carry {T : StackHalfBridge} {ρ s S R R' r₀ : ℝ} (hv : T.valid ρ) (hS : 1 < S)
    (S₀ : T.a*(Real.cosh 1+1) ≤ r₀) (S₁ : r₀ < T.a*(Real.cosh S-1/2)) (S₂ : T.a*(Real.cosh S+1/2) < ρ) (hR : ρ ≤ R) (hR' : R < R')
    {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {β : Phase × ℝ → Phase} {u : Plane → ℝ}
    {v : ℝ → Plane → ℝ} (core : ∀ y ∈ coreStrip true S, DifferentiableAt ℝ (coreChart T) y)
    (reg₀ : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfRingOpen (r₀) R', DifferentiableWithinAt ℝ (collarGraph T ρ d) halfPlane x)
    (reg : ∀ d, d = 1 ∨ d = -1 → ContDiffOn ℝ 2 (halfSideGraph T ρ p L β s v d) (halfRingOpen (r₀) R'))
    (inj : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfRingOpen (r₀) R',
      Injective (fderivWithin ℝ (halfSideGraph T ρ p L β s v d) halfPlane x))
    (min0 : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ interior (halfRingOpen (r₀) R'),
      secondTrace (unitCross (fderiv ℝ (halfSideGraph T ρ p L β s v d) x)) (halfSideGraph T ρ p L β s v d) x = 0)
    (edge : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfRingOpen (r₀) R', x.1 = 0 →
      ‖halfSideGraph T ρ p L β s v d x‖ = 1 ∧
        ∃ w, fderivWithin ℝ (halfSideGraph T ρ p L β s v d) halfPlane x w = halfSideGraph T ρ p L β s v d x)
    (link : ∀ d, d = 1 ∨ d = -1 → ∀ y ∈ coreStrip true S, 1 < d*y.1 → r₀ < halfRad T y →
      u y = v d (polarMap (halfRad T) y)) :
    cutFlux K (halfSideGraph T ρ p L β s v 1) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
        cutFlux K (halfSideGraph T ρ p L β s v (-1)) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
      endFlux K (correctedMap (coreChart T) p L β s u) (fderivWithin ℝ (correctedMap (coreChart T) p L β s u) (coreStrip true S))
        (-S) S (Real.pi/2) := by
  obtain ⟨sm,dev,pos,det⟩ := halfRad_facts hv
  have a0 : 0 < T.a := hv.2.1.1
  have c0 := Real.cosh_pos 1
  have pp := Real.pi_pos
  set W := halfRingOpen r₀ R' with eW
  have inS {σ φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : ((σ,φ) : Plane) ∈ halfStrip := abs_le.mpr hφ
  have bd (d : ℝ) (hd : d = 1 ∨ d = -1) (φ : ℝ) (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) :
      r₀ < halfRad T (d*S,φ) ∧ halfRad T (d*S,φ) < ρ := by
    have h := abs_le.mp (dev (d*S,φ) (inS hφ))
    have e : Real.cosh (d*S) = Real.cosh S := by rcases hd with rfl | rfl <;> simp
    simp only [e] at h
    constructor <;> linarith
  have rn {r : ℝ} (hr : 0 < r) (φ : ℝ) : flatRadius (r • cutNormal φ) = r := flatRadius_cut hr φ
  have m (d : ℝ) (hd : d = 1 ∨ d = -1) (φ : ℝ) (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (r : ℝ)
      (hr : r ∈ Icc (halfRad T (d*S,φ)) R) : 0 < r ∧ r • cutNormal φ ∈ W := by
    have l := (bd d hd φ hφ).1
    have r0 : 0 < r := by linarith [hr.1,pos (d*S,φ) (inS hφ)]
    exact ⟨r0,cut_mem r0.le hφ,by rw [rn r0]; linarith [hr.1],by rw [rn r0]; linarith [hr.2]⟩
  have strip (d : ℝ) (hd : d = 1 ∨ d = -1) : stripIn W (fun t => halfRad T (d*S,t)) R (Real.pi/2) := by
    refine ⟨(sm.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
      fun φ hφ => ⟨pos _ (inS hφ),(bd d hd φ hφ).2.trans_le hR⟩,fun φ hφ r hr => (m d hd φ hφ r hr).2,fun φ hφ r hr => ?_⟩
    obtain ⟨r0,h⟩ := m d hd φ (Ioo_subset_Icc_self hφ) r (Ioo_subset_Icc_self hr)
    exact halfRing_interior (mul_pos r0 (Real.cos_pos_of_mem_Ioo hφ)) h.2
  have carry (d : ℝ) (hd : d = 1 ∨ d = -1) := annulus_half hK tan (halfRing_unique _ _) (reg d hd)
    (fun x hx => by rw [halfRing_deriv hx.2]; exact inj d hd x hx) (min0 d hd) (strip d hd) (fun φ hφ r hr => by
      have hφ' : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by rcases hφ with rfl | rfl <;> constructor <;> linarith
      obtain ⟨r0,h⟩ := m d hd φ hφ' r hr
      obtain ⟨e,he,ce⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ cutNormal φ = (0,e) := by
        rcases hφ with rfl | rfl
        · exact ⟨1,.inl rfl,by simp [cutNormal]⟩
        · exact ⟨-1,.inr rfl,by simp [cutNormal]⟩
      have x0 : (r • cutNormal φ).1 = 0 := by rw [ce]; simp
      obtain ⟨n,w,hw⟩ := edge d hd _ h x0
      refine ⟨n,?_,w,by rw [halfRing_deriv h.2]; exact hw⟩
      have ex : r • cutNormal φ = (0,r*e) := by rw [ce]; simp
      have dif := (reg d hd).differentiableOn (by norm_num) _ h
      rw [ex] at h dif ⊢
      rw [ce]
      exact half_edge_tangent he dif h.2 fun x hx hx0 => (edge d hd x hx hx0).1)
  have trans (d : ℝ) (hd : d = 1 ∨ d = -1) (φ : ℝ) (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) :
      coreForm K (correctedMap (coreChart T) p L β s u)
          (fderivWithin ℝ (correctedMap (coreChart T) p L β s u) (coreStrip true S)) (0,1) (d*S,φ) =
        d*curveForm K (halfSideGraph T ρ p L β s v d) (fderivWithin ℝ (halfSideGraph T ρ p L β s v d) W)
          (fun t => halfRad T (d*S,t)) φ := by
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have dd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
    have d1 : 1 < d*(d*S) := by rw [← mul_assoc,dd,one_mul]; exact hS
    have mem : ((d*S,φ) : Plane) ∈ coreStrip true S := by
      refine coreStrip_sub true ⟨?_,hφ⟩
      rcases hd with rfl | rfl <;> constructor <;> simp <;> linarith
    have sub (y : Plane) (hy : y ∈ coreStrip true S) : y ∈ halfStrip := by
      have h₂ := hy.2
      change y.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) at h₂
      exact abs_le.mpr h₂
    have pr (y : Plane) (hy : y ∈ halfStrip) (h₁ : r₀ < halfRad T y) (h₂ : halfRad T y < ρ) : polarMap (halfRad T) y ∈ W := by
      have r := rn (pos y hy) y.2
      exact ⟨cut_mem (pos y hy).le (abs_le.mp hy),by unfold polarMap; rw [r]; exact h₁,by unfold polarMap; rw [r]; linarith⟩
    obtain ⟨b₁,b₂⟩ := bd d hd φ hφ
    have hp := pr _ (sub _ mem) b₁ b₂
    have uS := coreStrip_unique true (show 0 < S by linarith)
    have cz (y : Plane) : ContinuousAt (fun z : Plane => d*z.1) y := by fun_prop
    have ev (y : Plane) (h₀ : 1 < d*y.1) (h₁ : r₀ < halfRad T y) (h₂ : halfRad T y < ρ) : ∀ᶠ z in 𝓝[coreStrip true S] y,
        z ∈ coreStrip true S ∧ 1 < d*z.1 ∧ r₀ < halfRad T z ∧ halfRad T z < ρ := by
      filter_upwards [self_mem_nhdsWithin,((cz y).eventually_const_lt h₀).filter_mono nhdsWithin_le_nhds,
        (sm.continuous.continuousAt.eventually_const_lt h₁).filter_mono nhdsWithin_le_nhds,
        (sm.continuous.continuousAt.eventually_lt_const h₂).filter_mono nhdsWithin_le_nhds] with z hz a b c using ⟨hz,a,b,c⟩
    refine curve_transition (uS _ mem) mem (sm.contDiffAt.differentiableAt (by simp)) ?_
      ((reg d hd).differentiableOn (by norm_num) _ hp) hd' (det d (d*S,φ) (sub _ mem) hd' d1)
    filter_upwards [ev _ d1 b₁ b₂] with z ⟨hz,h₀,h₁,h₂⟩
    have hz' := pr z (sub z hz) h₁ h₂
    refine ⟨hz',?_⟩
    obtain ⟨dT,-,-,dt⟩ := polarMap_deriv (rad := halfRad T) (y := z) (sm.contDiffAt.differentiableAt (by simp))
    refine graph_transition_within (T := polarMap (halfRad T)) (d := d) (uS _ hz) hz ?_
      ((L.toContinuousLinearEquiv.differentiableAt.comp _ (core z hz)).const_add p) dT.differentiableAt
      ((L.toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt _ (reg₀ d hd _ hz')).const_add p) hd'
      (by rw [dt]; exact det d z (sub z hz) hd' h₀) rfl (link d hd z hz h₀ h₁)
    filter_upwards [ev z h₀ h₁ h₂] with q ⟨hq,q₀,q₁,q₂⟩
    obtain ⟨g₁,g₂⟩ := half_tail_graph hv hd' (sub q hq) (by linarith) (S₀.trans q₁.le) q₂.le
    exact ⟨g₁,by rw [g₂]⟩
  have flat (d : ℝ) : cutFlux K (halfSideGraph T ρ p L β s v d) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
      cutFlux K (halfSideGraph T ρ p L β s v d) W R (-(Real.pi/2)) (Real.pi/2) := by
    refine integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    have h := (m 1 (.inl rfl) φ hφ R ⟨(bd 1 (.inl rfl) φ hφ).2.le.trans hR,le_rfl⟩).2
    simp only [cutDensity,eW,halfRing_deriv h.2]
  rw [flat,flat]
  have t₁ := trans 1 (.inl rfl)
  have t₂ := trans (-1) (.inr rfl)
  have c₁ := carry 1 (.inl rfl)
  have c₂ := carry (-1) (.inr rfl)
  simp only [one_mul (M := ℝ) S,neg_one_mul (α := ℝ) S] at t₁ t₂ c₁ c₂
  exact cap_flux (rad := halfRad T) (by positivity) (fun φ hφ => by rw [t₁ φ hφ,one_mul]) (fun φ hφ => t₂ φ hφ) c₁ c₂

end SteklovLean.Realization.Flux
