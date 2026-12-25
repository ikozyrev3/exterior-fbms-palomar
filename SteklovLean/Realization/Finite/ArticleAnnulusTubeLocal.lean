module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusGraphEndFlat

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Local injectivity of the auxiliary exponential with the annulus parameter retained. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
private abbrev Box := ℝ × (ℝ × ℝ) × ℝ
variable {c t θ : ℝ}

def parameterTube (z : ℝ × (ℝ × ℝ) × ℝ) :=
  (z.1,endpoint (normalPhase z.1 z.2.1,z.2.2))

theorem tube_endpoint_germ {p N : ExteriorAmbient} (hp : 1 ≤ ‖p‖) (hn : ‖N‖ = 1) :
    ContDiffAt ℝ ∞ endpoint ((p,N),0) ∧
    (∀ᶠ q : ExteriorAmbient × ExteriorAmbient in 𝓝 (p,N), endpoint (q,0) = q.1) ∧
    HasDerivAt (fun s => endpoint ((p,N),s)) N 0 := by
  rcases le_total ‖p‖ 4 with h|h
  · obtain ⟨hc,_,hd⟩ := endpoint_germ hp h hn.le
    obtain ⟨η,hη,V,hV,hK,β,_,h0,_,he⟩ := compact_flow
    have hq : (p,N) ∈ V := hK (phase_ball (p := (p,N)) hp h hn.le
      (subset_closure (mem_ball_self (by norm_num))))
    refine ⟨hc,?_,hd⟩
    filter_upwards [hV.mem_nhds hq] with q hq
    rw [(he _ hq 0 (by simpa using half_pos hη)).1,h0 _ hq]
  have H : endpoint =ᶠ[𝓝 ((p,N),(0:ℝ))] fun z => z.1.1 + z.2 • z.1.2 := by
    have G : Continuous (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ =>
        3+2*|z.2| *‖z.1.2‖) := by fun_prop
    filter_upwards [G.continuousAt.eventually_lt
      (continuous_fst.fst.norm.continuousAt) (show 3+2*|(0:ℝ)| *‖N‖ < ‖p‖ by
        rw [abs_zero]; linarith)] with z hz
    exact (relative_flat hz).1
  refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) H,?_,?_⟩
  · filter_upwards [H.comp_tendsto (tendsto_id.prodMk_nhds
      (tendsto_const_nhds (x := (0:ℝ))))] with q hq
    simpa using hq
  have hh : HasDerivAt (fun s : ℝ => p+s • N) N 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add p
  exact hh.congr_of_eventuallyEq (H.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem tube_phase_smooth (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) × ℝ => normalPhase z.1 z.2.1) (c,(t,θ),0) := by
  let x : Box := (c,(t,θ),0)
  have hs : 1-c^2 ≠ 0 := by nlinarith
  have hp : 0 < (1+c)/(1-c) := div_pos (by linarith) (by linarith)
  have hart : ContDiffAt ℝ ∞ (fun z : Box => Real.artanh z.1) x := by
    unfold Real.artanh
    apply ContDiffAt.log
    · apply ContDiffAt.sqrt
      · apply ContDiffAt.div
        · fun_prop
        · fun_prop
        · change 1-c ≠ 0; linarith
      · exact hp.ne'
    · exact (Real.sqrt_pos.mpr hp).ne'
  have hsq : ContDiffAt ℝ ∞ (fun z : Box => Real.sqrt (1-z.1^2)) x :=
    (show ContDiffAt ℝ ∞ (fun z : Box => 1-z.1^2) x by fun_prop).sqrt hs
  change ContDiffAt ℝ ∞ _ x
  unfold normalPhase
  apply ContDiffAt.prodMk
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight,neckScale] <;>
      fun_prop (disch := assumption)
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusNormal,Real.tanh_eq_sinh_div_cosh] <;>
      fun_prop (disch := exact (Real.cosh_pos _).ne')

theorem parameterTube_local (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t) (θ : ℝ) :
    ContDiffAt ℝ ∞ parameterTube (c,(t,θ),0) ∧
      parameterTube (c,(t,θ),0) = (c,annulusPosition c t θ) ∧
      ∃ U ∈ 𝓝 (c,(t,θ),(0:ℝ)), InjOn parameterTube U := by
  let z : Box := (c,(t,θ),0)
  let T := annulusTimeVector c t θ
  let A := annulusAngleVector c t θ
  let N := annulusNormal t θ
  have hn : ‖N‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    unfold N
    nlinarith [norm_nonneg (annulusNormal t θ)]
  obtain ⟨hs,h₀,hd⟩ := tube_endpoint_germ
    (annulusPosition_norm_ge_one_of_boundary hc hc1 ht (θ := θ)) hn
  have hphase := tube_phase_smooth hc hc1 t θ
  have he : ContDiffAt ℝ ∞ endpoint (normalPhase z.1 z.2.1,z.2.2) := hs
  have hf : ContDiffAt ℝ ∞ parameterTube z := by
    have H := he.comp z (f := fun x : Box => (normalPhase x.1 x.2.1,x.2.2))
      (hphase.prodMk (by fun_prop : ContDiffAt ℝ ∞ (fun x : Box => x.2.2) z))
    exact (show ContDiffAt ℝ ∞ (fun x : Box => x.1) z by fun_prop).prodMk H
  refine ⟨hf,Prod.ext rfl h₀.self_of_nhds,?_⟩
  let D := fderiv ℝ parameterTube z
  have hD : HasFDerivAt parameterTube D z := (hf.differentiableAt (by simp)).hasFDerivAt
  have hz : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,θ),
      parameterTube (c,w,0) = (c,annulusPosition c w.1 w.2) := by
    have hh : ContinuousAt (fun w => normalPhase c w) (t,θ) :=
      hphase.continuousAt.comp (f := fun w => (c,w,(0:ℝ))) (by fun_prop)
    filter_upwards [hh.eventually h₀] with w hw
    exact Prod.ext rfl hw
  have dt : D (0,(1,0),0) = (0,T) := by
    have hp : HasDerivAt (fun s : ℝ => (c,(s,θ),(0:ℝ))) (0,(1,0),0) t :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id' t).prodMk
        (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _))
    apply (hD.comp_hasDerivAt (f := fun s => (c,(s,θ),(0:ℝ))) t hp).unique
    apply ((hasDerivAt_const t c).prodMk (annulus_time_derivative c t θ)).congr_of_eventuallyEq
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hz
  have da : D (0,(0,1),0) = (0,A) := by
    have hp : HasDerivAt (fun s : ℝ => (c,(t,s),(0:ℝ))) (0,(0,1),0) θ :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk
        (hasDerivAt_id' θ)).prodMk (hasDerivAt_const _ _))
    apply (hD.comp_hasDerivAt (f := fun s => (c,(t,s),(0:ℝ))) θ hp).unique
    apply ((hasDerivAt_const θ c).prodMk (annulus_angle_derivative c t θ)).congr_of_eventuallyEq
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz
  have dn : D (0,(0,0),1) = (0,N) := by
    have hp : HasDerivAt (fun s : ℝ => (c,(t,θ),s)) (0,(0,0),1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0))
    exact (hD.comp_hasDerivAt (f := fun s => (c,(t,θ),s)) 0 hp).unique
      ((hasDerivAt_const 0 c).prodMk hd)
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,⟨x,y⟩,v⟩ hu
    have hfst := hD.fst.unique (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)).hasFDerivAt
    have eu : u = 0 := by
      have h := DFunLike.congr_fun hfst (u,(x,y),v)
      change (D (u,(x,y),v)).1 = u at h
      rw [hu] at h
      exact h.symm
    subst u
    rw [show ((0,(x,y),v) : Box) = x • ((0,(1,0),0) : Box) + y • ((0,(0,1),0) : Box) +
      v • ((0,(0,0),1) : Box) by ext <;> simp, map_add,map_add,map_smul,map_smul,map_smul,
      dt,da,dn] at hu
    have h : x • T + y • A + v • N = 0 := congrArg Prod.snd hu
    have hn' := congrArg (inner ℝ (annulusNormal t θ)) h
    unfold T A N at hn' h
    simp only [inner_add_right,real_inner_smul_right,annulusNormal_inner_time hc hc1,
      annulusNormal_inner_angle hc hc1,annulusNormal_unit,inner_zero_right,mul_zero,
      zero_add,mul_one] at hn'
    subst v
    rw [zero_smul,add_zero] at h
    have hx := congrArg (inner ℝ (annulusTimeVector c t θ)) h
    simp only [inner_add_right,real_inner_smul_right,annulus_time_metric hc hc1,
      annulus_metric_orthogonal hc hc1,inner_zero_right,mul_zero,add_zero] at hx
    have hr := (sq_pos_of_pos (annulusRadius_pos hc hc1 t)).ne'
    have ex := (mul_eq_zero.mp hx).resolve_right hr
    subst x
    rw [zero_smul,zero_add] at h
    have hy := congrArg (inner ℝ (annulusAngleVector c t θ)) h
    rw [real_inner_smul_right,annulus_angle_metric hc hc1,inner_zero_right] at hy
    rw [(mul_eq_zero.mp hy).resolve_right hr]
    rfl
  have hsur : Function.Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [ExteriorAmbient,Module.finrank_prod])).mp hinj
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  have hL : HasFDerivAt parameterTube (L : Box →L[ℝ] ℝ × ExteriorAmbient) z := hD
  let e := hf.toOpenPartialHomeomorph parameterTube hL (by simp)
  exact ⟨e.source,e.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hL
    (by simp)),e.injOn⟩

end SteklovLean.Realization.Finite.BridgeScale
