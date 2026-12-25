module

public import SteklovLean.Realization.Finite.ArticleFullGapRegular
public import SteklovLean.Realization.Finite.InitialHalfData

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The horizontal chart at a full centre and smoothness of the wide gap
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- The preimage on the annulus of a point of the tangent plane, on a disk of uniform size, with smooth
coordinates. -/
theorem full_source : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
    ∀ (p : HalfCylinder (Real.artanh c)), Real.artanh c+1 < (p.1 : ℝ) → 1 ≤ annulusRadius c p.1 →
    ∀ s : ℝ, 0 < s → s ≤ δ → ∃ q : ℂ → HalfCylinder (Real.artanh c), ∀ x : ℂ, ‖x‖ < s →
      physicalProjectedCoordinates p (q x) = (x.re,x.im) ∧
      ‖cylinderPoleCoordinates p (q x)‖ < 4*s ∧
      ContDiffAt ℝ ∞ (fun y => cylinderPoleCoordinates p (q y)) x := by
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,chart⟩ := cylinder_tangent_chart_unique
  refine ⟨min (δ₁/4) (min (δ₂/4) (1/4)),by positivity,?_⟩
  intro c hc hc1 p hu hL s hs hsδ
  simp only [le_min_iff] at hsδ
  obtain ⟨s₁,s₂,s₃⟩ := hsδ
  let L := annulusRadius c p.1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let N := physicalRadiusNormalizedCoordinates p.1
  let T : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have hsL : s/L ≤ s := div_le_self hs.le hL
  have ex (x : ℂ) (hx : ‖x‖ < s) : ∃ q : HalfCylinder (Real.artanh c),
      physicalProjectedCoordinates p q = (x.re,x.im) ∧ ‖cylinderPoleCoordinates p q‖ < 4*s := by
    have hm : L⁻¹ • T x ∈ ball (0:Plane) (4*(s/L)/4) := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL0),
        inv_mul_lt_iff₀ hL0]
      have : L*(4*(s/L)/4) = s := by field_simp
      rw [this]; exact (sup_le x).trans_lt hx
    obtain ⟨q,⟨a,_,b,_⟩,_⟩ := chart c hc hc1 p (4*(s/L)) (by positivity) (by linarith) (by linarith) _ hm
    refine ⟨q,?_,by linarith⟩
    rw [b]; exact smul_inv_smul₀ hL0.ne' (T x)
  let q : ℂ → HalfCylinder (Real.artanh c) := fun x => if hx : ‖x‖ < s then (ex x hx).choose else p
  have hq (x : ℂ) (hx : ‖x‖ < s) : physicalProjectedCoordinates p (q x) = (x.re,x.im) ∧
      ‖cylinderPoleCoordinates p (q x)‖ < 4*s := by
    have : q x = (ex x hx).choose := dif_pos hx
    rw [this]; exact (ex x hx).choose_spec
  refine ⟨q,fun x hx => ⟨(hq x hx).1,(hq x hx).2,?_⟩⟩
  have smN : ContDiff ℝ ∞ N := physicalRadiusNormalizedCoordinates_contDiff p.1
  have lip : LipschitzOnWith (1/2 : ℝ≥0) (fun w => (1:ℝ)⁻¹ • N w-w) (ball 0 δ₁) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw z hz
    rw [mem_ball_zero_iff] at hw hz
    have h := near p.1 w z hw.le hz.le
    rw [dist_eq_norm,dist_eq_norm]
    have e : (1:ℝ)⁻¹ • N w - w - ((1:ℝ)⁻¹ • N z - z) = N w - N z - (w-z) := by
      rw [inv_one,one_smul,one_smul]
      abel
    rw [e]
    refine h.trans ?_
    norm_num
    linarith [norm_nonneg (w-z)]
  have inb (y : ℂ) (hy : ‖y‖ < s) : cylinderPoleCoordinates p (q y) ∈ ball (0:Plane) δ₁ := by
    rw [mem_ball_zero_iff]; linarith [(hq y hy).2]
  have nq (y : ℂ) (hy : ‖y‖ < s) : N (cylinderPoleCoordinates p (q y)) = L⁻¹ • T y := by
    have h : L • N (cylinderPoleCoordinates p (q y)) = T y := (hq y hy).1
    rw [← h,inv_smul_smul₀ hL0.ne']
  obtain ⟨Ψ,hΨ,_,un⟩ := near_identity_inverse (H := N) one_pos lip
    (fun w _ => ((contDiffAt_const (c := (1:ℝ)⁻¹)).smul smN.contDiffAt).sub contDiffAt_id) (inb x hx)
  rw [nq x hx] at hΨ un
  have scale : ContDiff ℝ ∞ (fun y : ℂ => L⁻¹ • T y) := T.contDiff.const_smul L⁻¹
  refine (ContDiffAt.comp (g := Ψ) (f := fun y : ℂ => L⁻¹ • T y) x hΨ
    scale.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [scale.continuous.continuousAt.eventually un,
    continuous_norm.continuousAt.eventually_lt_const hx] with y y1 y2
  exact y1 _ (inb y y2) (nq y y2)

/-- The wide gap is smooth at every point whose preimage is not a pole. -/
theorem full_wide_smooth {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2) {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData (realizationCriticalParameter d) U V)
    (hp : ∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) (τ : ℝ)
    (p : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
    (q : ℂ → HalfCylinder (Real.artanh (realizationCriticalParameter d))) (B : Plane → ℝ) (x : ℂ)
    (sq : ContDiffAt ℝ ∞ (fun y => cylinderPoleCoordinates p (q y)) x)
    (hne : ∀ k, q x ≠ seamPole A k) (sB : ContDiffAt ℝ ∞ B (x.re,x.im)) :
    ContDiffAt ℝ ∞ (fun y : ℂ => fullBaseDensity B (y.re,y.im)*finiteDoublingField τ d A (q y)) x := by
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  let T : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  let Q : ℂ → Plane := fun y => cylinderPoleCoordinates p (q y)
  obtain ⟨low,pt⟩ := poleCoordinates_point p (q x)
  obtain ⟨G,hG,eG⟩ := doubling_lifts hc.1 hc.2 hcrit τ d A hp
    (t := (p.1 : ℝ) + (Q x).1) (φ := Real.Angle.toReal p.2 + (Q x).2) low
    (fun k => by rw [pt]; exact hne k) 1
  let Z : ℂ → Plane := fun y => ((p.1 : ℝ)+(Q y).1,Real.Angle.toReal p.2+(Q y).2)
  have hZ : ContDiffAt ℝ ∞ Z x :=
    (contDiffAt_const.add sq.fst).prodMk (contDiffAt_const.add sq.snd)
  have hGZ : ContDiffAt ℝ ∞ (fun y => G (Z y)) x := ContDiffAt.comp (g := G) (f := Z) x hG hZ
  have hD : ContDiffAt ℝ ∞ (fun y : ℂ => fullBaseDensity B (T y)) x :=
    ContDiffAt.comp (g := fullBaseDensity B) (f := T) x (fullBaseDensity_smooth sB) T.contDiff.contDiffAt
  refine (hD.mul hGZ).congr_of_eventuallyEq ?_
  filter_upwards [hZ.continuousAt.eventually eG] with y y1
  obtain ⟨l1,pt1⟩ := poleCoordinates_point p (q y)
  have y1' : ∀ h : Real.artanh c ≤ (p.1 : ℝ) + (Q y).1, doublingSheets τ d A 1
      (⟨(p.1 : ℝ) + (Q y).1,h⟩,((Real.Angle.toReal p.2 + (Q y).2 : ℝ) : AddCircle (2*Real.pi))) = G (Z y) := y1
  have e1 := y1' l1
  rw [pt1] at e1
  have e2 : finiteDoublingField τ d A (q y) = G (Z y) := e1
  change fullBaseDensity B (T y)*_ = _
  rw [e2]

end SteklovLean.Realization.Finite.InitialError
