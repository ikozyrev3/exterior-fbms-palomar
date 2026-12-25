module

public import SteklovLean.Realization.Analytic.CoordinateJacobiLocal
public import SteklovLean.Realization.Analytic.FilledCylinderHigherRadialC2
public import SteklovLean.Realization.Analytic.HalfCylinderHarmonicEquation
public import SteklovLean.Realization.Analytic.WholeCylinderFlatC2

@[expose] public section

/-! Actual pointwise Jacobi equation of the original higher filled-cylinder
field, derived from the actual flat Poisson solution and harmonic correction. -/
noncomputable section
open scoped NNReal ContDiff Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_6354ea25_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem cylinderJacobi_wholeCylinderFlatLift {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (hq : ∀ t, globalSourceMomentBounded q false 0 t=0) (t x : ℝ) :
    cylinderJacobi (wholeCylinderFlatLift q) (t,x)=
      values q (t,(x : AddCircle (2*Real.pi)))+
        2*neckPotential t*wholeCylinderFlatLift q (t,x) := by
  unfold cylinderJacobi
  change deriv (deriv (fun s => wholeCylinderFlatCircle q false s (x : AddCircle (2*Real.pi)))) t+
    deriv (deriv (fun y : ℝ => wholeCylinderFlatCircle q false t (y : AddCircle (2*Real.pi)))) x+_= _
  rw [wholeCylinderFlatCircle_second_radial hα,wholeCylinderFlatCircle_second_angular hα q t (hq t)]
  ring

theorem cylinderJacobi_filledCylinderFlatCorrectionLift
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (ht : a<t) (x : ℝ) :
    cylinderJacobi (filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f) (t,x)=
      2*neckPotential t*filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f (t,x) := by
  have h := halfCylinderHarmonicLift_pointwise_Laplace a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude hα hα1 hc hd ha hδ hδ1 f true)) ht x
  change deriv (deriv (fun s => filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f (s,x))) t+
    deriv (deriv (fun y => filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f (t,y))) x=0 at h
  unfold cylinderJacobi
  rw [h,zero_add]

theorem cylinderJacobi_filledCylinderHigherLift
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (ht : a<t) (x : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p) (t,x)=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t
        (x : AddCircle (2*Real.pi)) := by
  let Q := filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f
  let P := wholeCylinderFlatLift Q
  let C := filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f
  have hq (s : ℝ) : globalSourceMomentBounded Q false 0 s=0 :=
    filledCylinderHigherFlatGlobalSource_moment_low hα hα1 hc hd ha hδ hδ1 f false 0 (by omega) s
  have hP : ContDiffAt ℝ 2 P (t,x) := (contDiff_two_wholeCylinderFlatLift hα Q hq).contDiffAt
  have hC : ContDiffAt ℝ 2 C (t,x) :=
    ((contDiffOn_filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f).of_le
      (by norm_num : (2 : ℕ∞ω)≤∞)).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have he : (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p)=ᶠ[𝓝 (t,x)]
      (fun p => P p+C p) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioi a ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ x⟩)] with p hp
    exact filledCylinderHigherLift_flat_decomposition hα hα1 hc hd ha hδ hδ1 f
      (⟨p.1,by change a≤p.1; exact (show a<p.1 from hp.1).le⟩ : Ici a) p.2
  rw [cylinderJacobi_congr_nhds t x he,cylinderJacobi_add_of_contDiffAt t x hP hC,
    cylinderJacobi_wholeCylinderFlatLift hα Q hq t x,
    cylinderJacobi_filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f ht x]
  have hsource := filledCylinderHigherFlatGlobalSource_on_end hα hα1 hc hd ha hδ hδ1 f
    ((⟨t,ht.le⟩ : Ici a),(x : AddCircle (2*Real.pi)))
  have hsum := filledCylinderHigherLift_flat_decomposition hα hα1 hc hd ha hδ hδ1 f
    (⟨t,ht.le⟩ : Ici a) x
  have hval := filledCylinderLift_on_cylinder (c := c) (d := d) (δ := δ) hα f (⟨t,ht.le⟩ : Ici a) x
  change values Q (t,(x : AddCircle (2*Real.pi)))=_ at hsource
  change Real.exp (-δ*t)*filledCylinderLift hα c d δ f (t,x)=P (t,x)+C (t,x) at hsum
  rw [← hval] at hsource
  rw [hsource,hsum]
  ring

end Steklov.Realization.Analytic
