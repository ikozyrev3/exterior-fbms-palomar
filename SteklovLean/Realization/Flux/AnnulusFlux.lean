module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.SmoothOrientedNormal
public import SteklovLean.Realization.Flux.CoreFlux

@[expose] public section

/-!
# Minimal annuli carry the flux

* `secondTrace_comp`: the mean curvature does not change under a change of parameters;
* `minimal_pullback`: a minimal surface has no flux out of a rectangle that is mapped into its parameter domain;
* `annulus_full`, `annulus_half`: in polar coordinates, the flux through the curve `r = g(φ)` equals the flux through the cut
  `r = R`, if the surface is minimal between them; at a half centre the spherical edges are orthogonal to the surface.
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
  SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

theorem inj_of_det {A : Plane →L[ℝ] Plane} (h : planeDet A ≠ 0) : Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul] at hv
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  unfold planeDet at h
  have a : v.1*((A (1,0)).1*(A (0,1)).2-(A (1,0)).2*(A (0,1)).1) = 0 := by linear_combination (A (0,1)).2*h₁-(A (0,1)).1*h₂
  have b : v.2*((A (1,0)).1*(A (0,1)).2-(A (1,0)).2*(A (0,1)).1) = 0 := by linear_combination (A (1,0)).1*h₂-(A (1,0)).2*h₁
  exact Prod.ext ((mul_eq_zero.mp a).resolve_right h) ((mul_eq_zero.mp b).resolve_right h)

/-- **The trace of the second form in new parameters.** -/
theorem secondTrace_comp {Φ : Plane → E3} {ψ : Plane → Plane} {y : Plane} {N : E3} (hΦ : ContDiffAt ℝ 2 Φ (ψ y))
    (hψ : ContDiffAt ℝ 2 ψ y) (inj : Injective (fderiv ℝ Φ (ψ y))) (det : planeDet (fderiv ℝ ψ y) ≠ 0)
    (hN : ∀ v, ⟪N,fderiv ℝ Φ (ψ y) v⟫ = 0) : secondTrace N (Φ ∘ ψ) y = secondTrace N Φ (ψ y) := by
  have ch : fderiv ℝ (Φ ∘ ψ) y = (fderiv ℝ Φ (ψ y)).comp (fderiv ℝ ψ y) :=
    fderiv_comp y (hΦ.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
  have inj' : Injective (fderiv ℝ (Φ ∘ ψ) y) := by rw [ch]; exact inj.comp (inj_of_det det)
  obtain ⟨a,b,hab,ha,hb⟩ := exists_frame inj'
  have t₁ := trace_reparam (P := Φ ∘ ψ) (q := id) (z := y) (a := a) (b := b) (N := N) (g := 1)
    (hΦ.comp y hψ) contDiffAt_id one_ne_zero (gram_ne_zero inj') hab ha hb
    (fun v => by change ⟪N,fderiv ℝ (Φ ∘ ψ) y v⟫ = 0; rw [ch]; exact hN _)
  have t₂ := trace_reparam (P := Φ) (q := ψ) (z := y) (a := a) (b := b) (N := N) (g := 1)
    hΦ hψ one_ne_zero (gram_ne_zero inj) hab ha hb hN
  rw [one_mul] at t₁ t₂
  exact t₁.symm.trans t₂

theorem coreForm_continuousOn {K : E3 → E3} (hK : killing K) {Γ : Plane → E3} {D : Plane → Plane →L[ℝ] E3} {A : Set Plane}
    (h : ContinuousOn Γ A) (hD : ContinuousOn D A) (inj : ∀ y ∈ A, Injective (D y)) (e : Plane) :
    ContinuousOn (coreForm K Γ D e) A := by
  have d (v : Plane) : ContinuousOn (fun y => D y v) A := hD.clm_apply continuousOn_const
  have c : ContinuousOn (fun y => crossOf (D y)) A := articleAmbientCross_contDiff.continuous.comp_continuousOn ((d _).prodMk (d _))
  have u : ContinuousOn (fun y => unitCross (D y)) A :=
    (c.norm.inv₀ fun y hy => norm_ne_zero_iff.mpr (crossOf_ne_zero (inj y hy))).smul c
  exact ((killing_continuous hK).comp_continuousOn h).inner
    (articleAmbientCross_contDiff.continuous.comp_continuousOn ((d e).prodMk u))

/-- **A minimal surface has no flux out of a mapped rectangle.** The surface is of class `C²` on `W`, up to the edges. -/
theorem minimal_pullback {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {W : Set Plane} (uW : UniqueDiffOn ℝ W)
    (reg : ContDiffOn ℝ 2 Φ W) (inj : ∀ x ∈ W, Injective (fderivWithin ℝ Φ W x))
    (min0 : ∀ x ∈ interior W, secondTrace (unitCross (fderiv ℝ Φ x)) Φ x = 0) {ψ : Plane → Plane} (hψ : ContDiff ℝ 2 ψ)
    {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (mW : MapsTo ψ (Icc a₁ b₁ ×ˢ Icc a₂ b₂) W)
    (mI : MapsTo ψ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) (interior W)) (det : ∀ y ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < planeDet (fderiv ℝ ψ y)) :
    let D := fun y => (fderivWithin ℝ Φ W (ψ y)).comp (fderiv ℝ ψ y)
    rectFlux (coreForm K (Φ ∘ ψ) D (0,1)) (coreForm K (Φ ∘ ψ) D (1,0)) a₁ a₂ b₁ b₂ = 0 := by
  intro D
  have cΦ : ContinuousOn (Φ ∘ ψ) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := reg.continuousOn.comp hψ.continuous.continuousOn mW
  have cD : ContinuousOn D (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    ((reg.continuousOn_fderivWithin uW (by norm_num)).comp hψ.continuous.continuousOn mW).clm_comp
      (hψ.continuous_fderiv (by norm_num)).continuousOn
  have iD (y : Plane) (hy : y ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) : Injective (D y) := (inj _ (mW hy)).comp (inj_of_det (det y hy).ne')
  have sub : Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ ⊆ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have inner (y : Plane) (hy : y ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) : ContDiffAt ℝ 2 Φ (ψ y) ∧
      fderivWithin ℝ Φ W (ψ y) = fderiv ℝ Φ (ψ y) ∧ fderiv ℝ (Φ ∘ ψ) y = D y := by
    have nh : W ∈ 𝓝 (ψ y) := mem_interior_iff_mem_nhds.mp (mI hy)
    have c := reg.contDiffAt nh
    have e := fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := Φ) nh
    refine ⟨c,e,?_⟩
    rw [fderiv_comp y (c.differentiableAt (by norm_num)) (hψ.contDiffAt.differentiableAt (by norm_num))]
    simp only [D,e]
  refine minimal_rectangle hK ⟨h₁,h₂,fun y hy => ⟨(inner y hy).1.comp y hψ.contDiffAt,?_⟩,
    coreForm_continuousOn hK cΦ cD iD _,coreForm_continuousOn hK cΦ cD iD _,fun y hy => ?_,fun y hy => ?_⟩ fun y hy => ?_
  · rw [(inner y hy).2.2]; exact iD y (sub hy)
  · simp only [coreForm,fluxForm,(inner y hy).2.2]
  · simp only [coreForm,fluxForm,(inner y hy).2.2]
  · obtain ⟨c,e,e'⟩ := inner y hy
    have i := inj _ (mW (sub hy))
    rw [e] at i
    have d := det y (sub hy)
    have u : unitCross (fderiv ℝ (Φ ∘ ψ) y) = unitCross (fderiv ℝ Φ (ψ y)) := by
      rw [e']
      simp only [D,e]
      rw [unitCross_comp (d := 1) _ (by simp) (by simpa using d),one_smul]
    rw [u,secondTrace_comp c hψ.contDiffAt i d.ne' fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v]
    exact min0 _ (mI hy)

/-! ### Polar coordinates -/

/-- The strip between the curve `r = g(φ)` and the circle `r = R`. -/
def ringMap (g : ℝ → ℝ) (R : ℝ) (y : Plane) : Plane := ((1-y.1)*g y.2+y.1*R) • cutNormal y.2

theorem ringMap_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (R : ℝ) : ContDiff ℝ 2 (ringMap g R) := by
  unfold ringMap cutNormal
  exact (((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add (contDiff_fst.mul contDiff_const)).smul
    ((Real.contDiff_cos.comp contDiff_snd).prodMk (Real.contDiff_sin.comp contDiff_snd))

theorem ringMap_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (R : ℝ) (y : Plane) :
    fderiv ℝ (ringMap g R) y (1,0) = (R-g y.2) • cutNormal y.2 ∧
    fderiv ℝ (ringMap g R) y (0,1) = ((1-y.1)*deriv g y.2) • cutNormal y.2+
      ((1-y.1)*g y.2+y.1*R) • ((-Real.sin y.2,Real.cos y.2) : Plane) := by
  have d := ((ringMap_smooth hg R).contDiffAt.differentiableAt (by norm_num) : DifferentiableAt ℝ (ringMap g R) y).hasFDerivAt
  have l₁ : HasDerivAt (fun t : ℝ => ((t,y.2) : Plane)) (1,0) y.1 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have l₂ : HasDerivAt (fun t : ℝ => ((y.1,t) : Plane)) (0,1) y.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have dg : HasDerivAt g (deriv g y.2) y.2 := (hg.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  constructor
  · refine (HasFDerivAt.comp_hasDerivAt y.1 d l₁).unique ?_
    have h := ((((hasDerivAt_id' y.1).const_sub 1).mul_const (g y.2)).add ((hasDerivAt_id' y.1).mul_const R)).smul_const (cutNormal y.2)
    refine h.congr_deriv ?_
    congr 1
    ring
  · refine (HasFDerivAt.comp_hasDerivAt y.2 d l₂).unique ?_
    have h := ((dg.const_mul (1-y.1)).add_const (y.1*R)).smul ((Real.hasDerivAt_cos y.2).prodMk (Real.hasDerivAt_sin y.2))
    refine h.congr_deriv ?_
    rw [add_comm]
    rfl

theorem ringMap_det {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (R : ℝ) (y : Plane) :
    planeDet (fderiv ℝ (ringMap g R) y) = (R-g y.2)*((1-y.1)*g y.2+y.1*R) := by
  obtain ⟨h₁,h₂⟩ := ringMap_deriv hg R y
  unfold planeDet
  rw [h₁,h₂]
  simp only [cutNormal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (R-g y.2)*((1-y.1)*g y.2+y.1*R)*Real.sin_sq_add_cos_sq y.2

/-- The flux density along the curve `r = g(φ)` for the differential `G`. -/
def curveForm (K : E3 → E3) (Φ : Plane → E3) (G : Plane → Plane →L[ℝ] E3) (g : ℝ → ℝ) (φ : ℝ) : ℝ :=
  let x := g φ • cutNormal φ
  ⟪K (Φ x),cross (G x (deriv g φ • cutNormal φ+g φ • ((-Real.sin φ,Real.cos φ) : Plane))) (unitCross (G x))⟫

/-- The set `W` contains the closed strip between the curve and the circle, and its interior the open strip. -/
structure stripIn (W : Set Plane) (g : ℝ → ℝ) (R p : ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  low : ∀ φ ∈ Icc (-p) p, 0 < g φ ∧ g φ < R
  mem : ∀ φ ∈ Icc (-p) p, ∀ r ∈ Icc (g φ) R, r • cutNormal φ ∈ W
  inner : ∀ φ ∈ Ioo (-p) p, ∀ r ∈ Ioo (g φ) R, r • cutNormal φ ∈ interior W

/-- The flux out of the strip through its four sides vanishes, and the two curved sides are the given curves. -/
theorem strip_flux {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {W : Set Plane} (uW : UniqueDiffOn ℝ W)
    (reg : ContDiffOn ℝ 2 Φ W) (inj : ∀ x ∈ W, Injective (fderivWithin ℝ Φ W x))
    (min0 : ∀ x ∈ interior W, secondTrace (unitCross (fderiv ℝ Φ x)) Φ x = 0) {g : ℝ → ℝ} {R p : ℝ} (hp : 0 ≤ p)
    (h : stripIn W g R p) :
    let ψ := ringMap g R
    let D := fun y => (fderivWithin ℝ Φ W (ψ y)).comp (fderiv ℝ ψ y)
    rectFlux (coreForm K (Φ ∘ ψ) D (0,1)) (coreForm K (Φ ∘ ψ) D (1,0)) 0 (-p) 1 p = 0 ∧
      endFlux K (Φ ∘ ψ) D 0 1 p = (∫ φ in (-p)..p, cutDensity K Φ W R φ)-
        ∫ φ in (-p)..p, curveForm K Φ (fderivWithin ℝ Φ W) g φ := by
  intro ψ D
  have conv {t G : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hG : G < R) : (1-t)*G+t*R ∈ Icc G R := by
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hG.le),mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hG.le)]
  refine ⟨minimal_pullback hK uW reg inj min0 (ringMap_smooth h.smooth R) zero_le_one (by linarith)
    (fun y hy => h.mem _ hy.2 _ (conv hy.1 (h.low _ hy.2).2)) (fun y hy => ?_) fun y hy => ?_,?_⟩
  · have hφ : y.2 ∈ Icc (-p) p := Ioo_subset_Icc_self hy.2
    have l := (h.low _ hφ).2
    refine h.inner _ hy.2 _ ⟨?_,?_⟩ <;>
      nlinarith [mul_pos hy.1.1 (sub_pos.mpr l),mul_pos (sub_pos.mpr hy.1.2) (sub_pos.mpr l)]
  · rw [ringMap_det h.smooth]
    obtain ⟨l₁,l₂⟩ := h.low _ hy.2
    exact mul_pos (sub_pos.mpr l₂) (l₁.trans_le (conv hy.1 l₂).1)
  · have p₁ (φ : ℝ) : ψ (1,φ) = R • cutNormal φ := by simp [ψ,ringMap]
    have p₀ (φ : ℝ) : ψ (0,φ) = g φ • cutNormal φ := by simp [ψ,ringMap]
    have form (t φ : ℝ) (ht : (t,φ) ∈ Icc (0:ℝ) 1 ×ˢ Icc (-p) p) : coreForm K (Φ ∘ ψ) D (0,1) (t,φ) =
        ⟪K (Φ (ψ (t,φ))),cross (fderivWithin ℝ Φ W (ψ (t,φ)) (fderiv ℝ ψ (t,φ) (0,1)))
          (unitCross (fderivWithin ℝ Φ W (ψ (t,φ))))⟫ := by
      have d : 0 < planeDet (fderiv ℝ ψ (t,φ)) := by
        rw [ringMap_det h.smooth]
        obtain ⟨l₁,l₂⟩ := h.low _ ht.2
        exact mul_pos (sub_pos.mpr l₂) (l₁.trans_le (conv ht.1 l₂).1)
      simp only [coreForm,D]
      rw [unitCross_comp (d := 1) _ (by simp) (by simpa using d),one_smul]
      rfl
    have le : -p ≤ p := by linarith
    unfold endFlux
    congr 1
    · refine integral_congr fun φ hφ => ?_
      rw [uIcc_of_le le] at hφ
      rw [form 1 φ ⟨by simp,hφ⟩,(ringMap_deriv h.smooth R _).2,p₁]
      simp [cutDensity,cutVelocity]
    · refine integral_congr fun φ hφ => ?_
      rw [uIcc_of_le le] at hφ
      rw [form 0 φ ⟨by simp,hφ⟩,(ringMap_deriv h.smooth R _).2,p₀]
      simp [curveForm]

/-- **Full centres**: between a `2π`-periodic curve and the cut the flux is preserved. -/
theorem annulus_full {K : E3 → E3} (hK : killing K) {Φ : Plane → E3} {W : Set Plane} (uW : UniqueDiffOn ℝ W)
    (reg : ContDiffOn ℝ 2 Φ W) (inj : ∀ x ∈ W, Injective (fderivWithin ℝ Φ W x))
    (min0 : ∀ x ∈ interior W, secondTrace (unitCross (fderiv ℝ Φ x)) Φ x = 0) {g : ℝ → ℝ} {R : ℝ}
    (h : stripIn W g R Real.pi) (per : ∀ φ, g (φ+2*Real.pi) = g φ) :
    ∫ φ in (-Real.pi)..Real.pi, cutDensity K Φ W R φ = ∫ φ in (-Real.pi)..Real.pi, curveForm K Φ (fderivWithin ℝ Φ W) g φ := by
  obtain ⟨h₁,h₂⟩ := strip_flux hK uW reg inj min0 Real.pi_pos.le h
  have sh (y : Plane) : ringMap g R (y+(0,2*Real.pi)) = ringMap g R y := by
    simp only [ringMap,cutNormal,Prod.fst_add,Prod.snd_add,add_zero,per,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have q (s : ℝ) : ((s,Real.pi) : Plane) = (s,-Real.pi)+(0,2*Real.pi) := by
    simp only [Prod.mk_add_mk,add_zero]
    congr 1
    ring
  have e₁ (s : ℝ) : ringMap g R (s,Real.pi) = ringMap g R (s,-Real.pi) := by rw [q,sh]
  have e₂ (s : ℝ) : fderiv ℝ (ringMap g R) (s,Real.pi) = fderiv ℝ (ringMap g R) (s,-Real.pi) := by
    rw [q,← fderiv_comp_add_right (0,2*Real.pi)]
    congr 1
    exact funext sh
  rw [periodic_sides zero_le_one (fun s _ => by simp only [Function.comp_apply,e₁]) (fun s _ => by simp only [e₁,e₂]),h₂] at h₁
  linarith

/-- **Half centres**: the edges `φ = ±π/2` lie on the sphere, orthogonally to the surface, and `K` is tangent to the sphere. -/
theorem annulus_half {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {Φ : Plane → E3} {W : Set Plane}
    (uW : UniqueDiffOn ℝ W) (reg : ContDiffOn ℝ 2 Φ W) (inj : ∀ x ∈ W, Injective (fderivWithin ℝ Φ W x))
    (min0 : ∀ x ∈ interior W, secondTrace (unitCross (fderiv ℝ Φ x)) Φ x = 0) {g : ℝ → ℝ} {R : ℝ}
    (h : stripIn W g R (Real.pi/2))
    (edge : ∀ φ, φ = Real.pi/2 ∨ φ = -(Real.pi/2) → ∀ r ∈ Icc (g φ) R, ‖Φ (r • cutNormal φ)‖ = 1 ∧
      ⟪Φ (r • cutNormal φ),fderivWithin ℝ Φ W (r • cutNormal φ) (cutNormal φ)⟫ = 0 ∧
      ∃ v, fderivWithin ℝ Φ W (r • cutNormal φ) v = Φ (r • cutNormal φ)) :
    ∫ φ in (-(Real.pi/2))..(Real.pi/2), cutDensity K Φ W R φ =
      ∫ φ in (-(Real.pi/2))..(Real.pi/2), curveForm K Φ (fderivWithin ℝ Φ W) g φ := by
  have hp : 0 ≤ Real.pi/2 := by positivity
  obtain ⟨h₁,h₂⟩ := strip_flux hK uW reg inj min0 hp h
  rw [spherical_sides zero_le_one tan fun s hs φ hφ => ?_,h₂] at h₁
  · linarith
  have mφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by rcases hφ with rfl | rfl <;> constructor <;> linarith
  obtain ⟨l₁,l₂⟩ := h.low φ mφ
  have mr : (1-s)*g φ+s*R ∈ Icc (g φ) R := by
    constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr l₂.le),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr l₂.le)]
  obtain ⟨n,o,v,hv⟩ := edge φ hφ _ mr
  refine ⟨n,?_,?_⟩
  · change ⟪Φ (ringMap g R (s,φ)),fderivWithin ℝ Φ W (ringMap g R (s,φ)) (fderiv ℝ (ringMap g R) (s,φ) (1,0))⟫ = 0
    rw [(ringMap_deriv h.smooth R _).1,map_smul,real_inner_smul_right]
    exact mul_eq_zero_of_right _ o
  · have d : planeDet (fderiv ℝ (ringMap g R) (s,φ)) ≠ 0 := by
      rw [ringMap_det h.smooth]
      exact (mul_pos (sub_pos.mpr l₂) (l₁.trans_le mr.1)).ne'
    obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ (ringMap g R) (s,φ)).toLinearMap)).mp (inj_of_det d) v
    refine ⟨w,?_⟩
    change fderivWithin ℝ Φ W (ringMap g R (s,φ)) (fderiv ℝ (ringMap g R) (s,φ) w) = _
    rw [show fderiv ℝ (ringMap g R) (s,φ) w = v from hw]
    exact hv

end SteklovLean.Realization.Flux
