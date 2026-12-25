module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import SteklovLean.Realization.Analytic.NeckEuclideanDifferential

@[expose] public section

/-! Actual ambient local tubular coordinates from the inverse function
theorem, using a proved invertible tangent-normal differential. The normal
is fixed at the center, so no tubular-neighborhood conclusion is assumed. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)

def catenoidTransverseFrame (a : ℝ) (p : ℝ × ℝ) : ((ℝ × ℝ) × ℝ) →L[ℝ] Ambient3 :=
  (euclideanCatenoidDifferential a p).coprod (ContinuousLinearMap.toSpanSingleton ℝ (euclideanCatenoidNormal p))

theorem catenoidTransverseFrame_eq_zero {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) (x : (ℝ × ℝ) × ℝ)
    (hx : catenoidTransverseFrame a p x=0) : x=0 := by
  have hn := congrArg (fun w : Ambient3 => ⟪euclideanCatenoidNormal p,w⟫) hx
  rw [inner_zero_right] at hn
  change ⟪euclideanCatenoidNormal p,euclideanCatenoidDifferential a p x.1+x.2 • euclideanCatenoidNormal p⟫=0 at hn
  rw [inner_add_right,inner_euclideanCatenoidNormal_differential,real_inner_smul_right,
    inner_euclideanCatenoidNormal_self] at hn
  have hz : x.2=0 := by linarith
  have hd : euclideanCatenoidDifferential a p x.1=0 := by
    change euclideanCatenoidDifferential a p x.1+x.2 • euclideanCatenoidNormal p=0 at hx
    simpa only [hz,zero_smul,add_zero] using hx
  exact Prod.ext (euclideanCatenoidDifferential_eq_zero ha p x.1 hd) hz

theorem catenoidTransverseFrame_injective {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    Function.Injective (catenoidTransverseFrame a p) := by
  intro x y h
  have hz : catenoidTransverseFrame a p (x-y)=0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (catenoidTransverseFrame_eq_zero ha p (x-y) hz)

def catenoidTransverseFrameEquiv {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    ((ℝ × ℝ) × ℝ) ≃L[ℝ] Ambient3 :=
  ((catenoidTransverseFrame a p).toLinearMap.linearEquivOfInjective
    (catenoidTransverseFrame_injective ha p)
    (by simp [Module.finrank_prod,Ambient3])).toContinuousLinearEquiv

def catenoidLocalTube (a : ℝ) (p : ℝ × ℝ) (x : (ℝ × ℝ) × ℝ) : Ambient3 :=
  euclideanCatenoid a x.1+x.2 • euclideanCatenoidNormal p

theorem contDiff_catenoidLocalTube (a : ℝ) (p : ℝ × ℝ) : ContDiff ℝ ⊤ (catenoidLocalTube a p) :=
  ((contDiff_euclideanCatenoid a).comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

theorem hasFDerivAt_catenoidLocalTube {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    HasFDerivAt (catenoidLocalTube a p) (catenoidTransverseFrameEquiv ha p).toContinuousLinearMap (p,0) := by
  have h1 := (hasStrictFDerivAt_euclideanCatenoid a p).hasFDerivAt.comp (p,0)
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have h2 := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (euclideanCatenoidNormal p)).hasFDerivAt (x := (p,(0 : ℝ)))
  apply (h1.add h2).congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  rfl

def catenoidLocalTubeChart {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) Ambient3 :=
  (contDiff_catenoidLocalTube a p).contDiffAt.toOpenPartialHomeomorph (catenoidLocalTube a p)
    (hasFDerivAt_catenoidLocalTube ha p) (by simp)


theorem catenoidLocalTubeChart_center_mem_source {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    (p,0)∈(catenoidLocalTubeChart ha p).source :=
  (contDiff_catenoidLocalTube a p).contDiffAt.mem_toOpenPartialHomeomorph_source
    (hasFDerivAt_catenoidLocalTube ha p) (by simp)

theorem catenoidLocalTubeChart_image_mem_target {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    euclideanCatenoid a p∈(catenoidLocalTubeChart ha p).target := by
  have h := (catenoidLocalTubeChart ha p).map_source (catenoidLocalTubeChart_center_mem_source ha p)
  change euclideanCatenoid a p+(0 : ℝ) • euclideanCatenoidNormal p∈_ at h
  simpa only [zero_smul,add_zero] using h

def catenoidStraighteningDomain {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {v | (v,0)∈(catenoidLocalTubeChart ha p).source}

theorem isOpen_catenoidStraighteningDomain {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    IsOpen (catenoidStraighteningDomain ha p) :=
  (catenoidLocalTubeChart ha p).open_source.preimage (continuous_id.prodMk continuous_const)

theorem mem_catenoidStraighteningDomain {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    p∈catenoidStraighteningDomain ha p := catenoidLocalTubeChart_center_mem_source ha p

theorem catenoidLocalTubeChart_straightens {a : ℝ} (ha : 0<a) (p v : ℝ × ℝ)
    (hv : v∈catenoidStraighteningDomain ha p) :
    (catenoidLocalTubeChart ha p).symm (euclideanCatenoid a v)=(v,0) := by
  have h := (catenoidLocalTubeChart ha p).left_inv hv
  change (catenoidLocalTubeChart ha p).symm (euclideanCatenoid a v+(0 : ℝ) • euclideanCatenoidNormal p)=(v,0) at h
  simpa only [zero_smul,add_zero] using h

theorem contDiffAt_catenoidLocalTubeChart_symm {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    ContDiffAt ℝ ⊤ (catenoidLocalTubeChart ha p).symm (euclideanCatenoid a p) := by
  have h := (contDiff_catenoidLocalTube a p).contDiffAt.to_localInverse
    (hasFDerivAt_catenoidLocalTube ha p) (by simp)
  simpa only [catenoidLocalTube,zero_smul,add_zero] using! h

end Steklov.Realization.Analytic.Neck
