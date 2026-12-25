module

public import SteklovLean.Realization.Finite.StackCollarNhds
public import SteklovLean.Realization.Finite.StackMiddleNeumann

@[expose] public section

/-!
# The Neumann condition of graphs at the edge of the half plane

`edgeNeumann h y`: near the point `(0,y)` the function `h` is on the half plane the restriction of a `C²` function with
vanishing derivative in the first direction. A graph over the half plane in the sphere chart meets the unit sphere
orthogonally exactly under this condition. It is stable under sums, products and radial interpolation, and it holds for the
middle graph of a half centre (`markedGraph.edgeNeumann`), because the critical annulus meets the sphere orthogonally.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale InitialError
local notation "Plane" => ℝ × ℝ

/-- The one-sided Neumann condition of a function on the half plane at the edge point `(0,y)`. -/
def edgeNeumann (h : Plane → ℝ) (y : ℝ) : Prop :=
  ∃ G : Plane → ℝ, ContDiffAt ℝ 2 G (0,y) ∧ h =ᶠ[𝓝[halfPlane] (0,y)] G ∧ fderiv ℝ G (0,y) (1,0) = 0

variable {f g h : Plane → ℝ} {y : ℝ}

theorem edgeNeumann.congr (hf : edgeNeumann f y) (e : h =ᶠ[𝓝[halfPlane] (0,y)] f) : edgeNeumann h y := by
  obtain ⟨G,s,eq,d⟩ := hf
  exact ⟨G,s,e.trans eq,d⟩

theorem edgeNeumann.add (hf : edgeNeumann f y) (hg : edgeNeumann g y) : edgeNeumann (fun x => f x+g x) y := by
  obtain ⟨F,s,e,d⟩ := hf
  obtain ⟨G,s',e',d'⟩ := hg
  refine ⟨fun x => F x+G x,s.add s',?_,?_⟩
  · filter_upwards [e,e'] with x h h'
    rw [h,h']
  · rw [fderiv_fun_add (s.differentiableAt (by simp)) (s'.differentiableAt (by simp)),ContinuousLinearMap.add_apply,d,d',
      add_zero]

theorem edgeNeumann.mul (hf : edgeNeumann f y) (hg : edgeNeumann g y) : edgeNeumann (fun x => f x*g x) y := by
  obtain ⟨F,s,e,d⟩ := hf
  obtain ⟨G,s',e',d'⟩ := hg
  refine ⟨fun x => F x*G x,s.mul s',?_,?_⟩
  · filter_upwards [e,e'] with x h h'
    rw [h,h']
  · rw [fderiv_fun_mul (s.differentiableAt (by simp)) (s'.differentiableAt (by simp))]
    simp [d,d']

theorem edgeNeumann.const (c : ℝ) : edgeNeumann (fun _ => c) y :=
  ⟨fun _ => c,contDiffAt_const,EventuallyEq.rfl,by simp⟩

/-- Radial functions satisfy the condition. -/
theorem edgeNeumann.radial {η : ℝ → ℝ} (s : ContDiffAt ℝ 2 η (y^2)) :
    edgeNeumann (fun x => η (articlePregluingRadiusSq x)) y := by
  have q : articlePregluingRadiusSq (0,y) = y^2 := by simp [articlePregluingRadiusSq]
  have c : ContDiff ℝ 2 articlePregluingRadiusSq := by unfold articlePregluingRadiusSq; fun_prop
  have d : HasFDerivAt articlePregluingRadiusSq
      ((2*0:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ+(2*y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0,y) := by
    have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0,y) : Plane))).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,y) : Plane))).pow 2)
    refine (h₁.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ext <;> simp
    · simp [articlePregluingRadiusSq]
  rw [← q] at s
  refine ⟨_,s.comp _ c.contDiffAt,EventuallyEq.rfl,?_⟩
  have := (s.differentiableAt (by simp)).hasFDerivAt.comp (0,y) d
  rw [this.fderiv]
  simp

/-- **Radial interpolation keeps the Neumann condition.** -/
theorem edgeNeumann.blend {r₀ r₁ : ℝ} (hf : edgeNeumann f y) (hg : edgeNeumann g y) :
    edgeNeumann (articlePregluingGraphBlend r₀ r₁ f g) y := by
  have w : edgeNeumann (articlePregluingRadialWeight r₀ r₁) y := by
    refine edgeNeumann.radial (η := fun t => 1-Real.smoothTransition ((t-r₀^2)/(r₁^2-r₀^2))) ?_
    have : ContDiff ℝ 2 fun t : ℝ => (t-r₀^2)/(r₁^2-r₀^2) := by fun_prop
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp this)).contDiffAt
  have w' : edgeNeumann (fun x => 1-articlePregluingRadialWeight r₀ r₁ x) y := by
    have := (edgeNeumann.const (y := y) 1).add ((edgeNeumann.const (y := y) (-1)).mul w)
    refine this.congr (Eventually.of_forall fun x => ?_)
    ring
  exact (w.mul hf).add (w'.mul hg)

/-- **The curves of the critical annulus which leave the sphere**, in the horizontal chart of a half centre: they start in
the first direction, and the height of the annulus is stationary along them. The bounds are uniform in the parameter. -/
theorem edge_curve : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ε →
    let c := realizationCriticalParameter d
    let H := nativeBoundaryHorizontal c φ.toReal
    ∀ (y : ℝ) (w : Plane), |y| < 4*ρ → ‖w‖ ≤ 4*|y| → H w = (0,y) →
      w.1 = 0 ∧ (articleAnnulusHalfCenterFrame c φ.toReal 0).symm (annulusPosition c (Real.artanh c) (φ.toReal+w.2))+
        sphereChartXAxis ≠ 0 ∧ ∃ l : ℝ, l ≠ 0 ∧ HasDerivAt (fun s : ℝ => H (s,w.2)) (l,0) 0 ∧ H (0,w.2) = (0,y) ∧
      HasDerivAt (fun s : ℝ => nativeBoundaryChartHeight c φ.toReal (s,w.2)) 0 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ‖H (s,w.2)‖ < 4*ρ ∧ (0 ≤ s → 0 ≤ (H (s,w.2)).1) ∧
        ∀ v : Plane, ‖v‖ ≤ 4*‖H (s,w.2)‖ → H v = H (s,w.2) → v = (s,w.2) := by
  obtain ⟨r₁,δ,hr₁,hδ,inj⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  obtain ⟨r₂,hr₂,side⟩ := criticalBranch_nativeBoundary_uniform_sides
  obtain ⟨r₃,hr₃,near⟩ := criticalBranch_native_framed_uniform_near
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r/32,by positivity,?_⟩
  intro d hd hd1 φ ρ hρ hρr c H y w hy w₁ w₂
  set θ := φ.toReal
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have ny : ‖((0,y) : Plane)‖ = |y| := by simp [Prod.norm_def]
  have small : ‖w‖ < r := by linarith
  have mem {w : Plane} (h : ‖w‖ < r) : w ∈ ball (0:Plane) r₁ ∧ w ∈ ball (0:Plane) r₂ ∧ w ∈ ball (0:Plane) r₃ := by
    simp only [mem_ball_zero_iff]
    exact ⟨h.trans_le (min_le_left _ _),h.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have w0 : w.1 = 0 := by
    obtain ⟨s₁,s₂⟩ := side d hd hd1 φ w (mem small).2.1
    change nativeBoundaryHorizontal c θ w = _ at w₂
    rw [w₂] at s₁ s₂
    exact le_antisymm (not_lt.mp fun h => lt_irrefl _ (s₂.mpr h)) (s₁.mp le_rfl)
  have w' : ((0,w.2) : Plane) = w := Prod.ext w0.symm rfl
  have g0 : H (0,w.2) = (0,y) := (congrArg H w').trans w₂
  have hX : (articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (Real.artanh c) (θ+w.2))+sphereChartXAxis ≠ 0 := by
    have h := near d hd hd1 φ w (mem small).2.2
    change ‖(articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (Real.artanh c+w.1) (θ+w.2))-_‖ < 1/4 at h
    rw [w0,add_zero] at h
    intro e
    rw [eq_neg_of_add_eq_zero_left e,show -sphereChartXAxis-sphereChartXAxis = (-2:ℝ) • sphereChartXAxis by module,
      norm_smul,show ‖sphereChartXAxis‖ = 1 by simp [sphereChartXAxis]] at h
    norm_num at h
  set l := c*(4/‖(articleAnnulusHalfCenterFrame c θ 0).symm (annulusPosition c (Real.artanh c) (θ+w.2))+
    sphereChartXAxis‖^2) with el
  have l0 : l ≠ 0 := by
    have := norm_pos_iff.mpr hX
    have := hc.1
    positivity
  have D : HasDerivAt (fun s : ℝ => articleAnnulusVerticalParam c θ (Real.artanh c+s,θ+w.2)) ((l,0),0) 0 := by
    have h := articleAnnulusVerticalParam_boundary_derivative hc.1 hc.2 θ (θ+w.2) hX
    have h' : HasDerivAt (fun s : ℝ => Real.artanh c+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
    rw [show Real.artanh c = Real.artanh c+0 by rw [add_zero]] at h
    have := HasDerivAt.scomp (0:ℝ) h h'
    simpa [Function.comp_def,add_zero] using this
  have D₁ : HasDerivAt (fun s : ℝ => H (s,w.2)) (l,0) 0 :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) D
  refine ⟨w0,hX,l,l0,D₁,g0,(ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) D,?_⟩
  have c₁ : ∀ᶠ s in 𝓝 (0:ℝ), ‖H (s,w.2)‖ < 4*ρ := by
    refine D₁.continuousAt.norm.eventually_lt_const ?_
    change ‖H (0,w.2)‖ < _
    rw [g0,ny]; exact hy
  have c₂ : ∀ᶠ s in 𝓝 (0:ℝ), ‖((s,w.2) : Plane)‖ < r := by
    have : ContinuousAt (fun s : ℝ => ‖((s,w.2) : Plane)‖) 0 := by fun_prop
    refine this.eventually_lt_const ?_
    change ‖((0,w.2) : Plane)‖ < r
    rw [w']
    exact small
  filter_upwards [c₁,c₂] with s h₁ h₂
  exact ⟨h₁,fun h => (side d hd hd1 φ _ (mem h₂).2.1).1.mpr h,
    fun v v₁ v₂ => (inj d hd hd1 φ).1 (mem (by linarith)).1 (mem h₂).1 v₂⟩

/-- **The middle graph of a half centre satisfies the Neumann condition**, uniformly in the parameter. -/
theorem markedGraph_neumann : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ε →
    ∀ {P : Plane → ℝ}, markedGraph (realizationCriticalParameter d) φ.toReal ρ P → ∀ y, |y| < 4*ρ →
      fderiv ℝ P (0,y) (1,0) = 0 := by
  obtain ⟨ε,hε,curve⟩ := edge_curve
  refine ⟨ε,hε,?_⟩
  intro d hd hd1 φ ρ hρ hρε P mk y hy
  have ny : ‖((0,y) : Plane)‖ = |y| := by simp [Prod.norm_def]
  obtain ⟨w,w₁,w₂,_,w₄⟩ := mk (0,y) (by rw [ny]; exact hy.le)
  rw [ny] at w₁
  obtain ⟨_,_,l,l0,D₁,g0,D₂,ev⟩ := curve d hd hd1 φ hρ hρε y w hy w₁ w₂
  have fin := neumann_of_curve (G := P) (γ := fun s => nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal
    (s,w.2)) l0 (by change DifferentiableAt ℝ P (nativeBoundaryHorizontal _ _ (0,w.2)); rw [g0]; exact w₄.differentiableAt (by simp))
    D₁.hasDerivWithinAt ((D₂.congr_of_eventuallyEq ?_).hasDerivWithinAt)
  · change fderiv ℝ P (nativeBoundaryHorizontal _ _ (0,w.2)) _ = 0 at fin
    rwa [g0] at fin
  · filter_upwards [ev] with s ⟨h₁,_,h₃⟩
    obtain ⟨v,v₁,v₂,v₃,_⟩ := mk _ h₁.le
    change P (nativeBoundaryHorizontal _ _ (s,w.2)) = _
    rw [← v₃,h₃ v v₁ v₂]

/-- The area density of a graph with the Neumann condition along the edge is stationary in the first direction. -/
theorem density_neumann {P : Plane → ℝ} {y : ℝ} (s : ContDiffAt ℝ ∞ P (0,y))
    (n : ∀ᶠ z in 𝓝 y, fderiv ℝ P (0,z) (1,0) = 0) :
    let D := fun x : Plane => Real.sqrt (1+(fderiv ℝ P x (1,0))^2+(fderiv ℝ P x (0,1))^2)
    ContDiffAt ℝ 2 D (0,y) ∧ fderiv ℝ D (0,y) (1,0) = 0 := by
  intro D
  let p : Plane := (0,y)
  have s₁ : ContDiffAt ℝ 2 (fderiv ℝ P) p := s.fderiv_right (m := 2) (by simp)
  have s₂ : DifferentiableAt ℝ (fderiv ℝ P) p := s₁.differentiableAt (by simp)
  have a (v : Plane) : ContDiffAt ℝ 2 (fun x => fderiv ℝ P x v) p := s₁.clm_apply contDiffAt_const
  have da (v : Plane) : HasFDerivAt (fun x => fderiv ℝ P x v) ((fderiv ℝ (fderiv ℝ P) p).flip v) p := by
    have := s₂.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    refine this.congr_fderiv ?_
    ext <;> simp
  have pos : 1+(fderiv ℝ P p (1,0))^2+(fderiv ℝ P p (0,1))^2 ≠ 0 := by positivity
  have z : fderiv ℝ P p (1,0) = 0 := n.self_of_nhds
  -- the mixed derivative vanishes on the edge
  have mixed : fderiv ℝ (fderiv ℝ P) p (0,1) (1,0) = 0 := by
    have c : HasDerivAt (fun t : ℝ => ((0,t) : Plane)) (0,1) y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h := (da (1,0)).comp_hasDerivAt (f := fun t : ℝ => ((0,t) : Plane)) y c
    have h₀ : HasDerivAt (fun t : ℝ => fderiv ℝ P (0,t) (1,0)) 0 y :=
      (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq n
    exact h.unique h₀
  have sym : fderiv ℝ (fderiv ℝ P) p (1,0) (0,1) = 0 := by
    have : IsSymmSndFDerivAt ℝ P p := s.isSymmSndFDerivAt (by simp)
    rw [this.eq]; exact mixed
  refine ⟨((contDiffAt_const.add ((a (1,0)).pow 2)).add ((a (0,1)).pow 2)).sqrt pos,?_⟩
  have h := ((((hasFDerivAt_const (1:ℝ) p).add ((da (1,0)).pow 2)).add ((da (0,1)).pow 2)).sqrt pos)
  have h' : fderiv ℝ D p = _ := h.fderiv
  change fderiv ℝ D p (1,0) = 0
  rw [h']
  simp [z,sym]

end SteklovLean.Realization.Finite.StackOuter
