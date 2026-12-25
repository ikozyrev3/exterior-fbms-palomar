module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPointwise
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherRadialC2

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal ContDiff Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3bdd27d9_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem cylinderJacobi_filledCylinderFlatCorrectionLift_positive
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (ht : a<t) (x : ℝ) :
    cylinderJacobi (filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f) (t,x)=
      2*neckPotential t*filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f (t,x) := by
  have h := halfCylinderHarmonicLift_pointwise_Laplace a _ _
    ((summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f false).add
      (summable_filledCylinderFlatCorrectionAmplitude_positive hα hα1 hc hcritical ha hδ hδ1 f true)) ht x
  change deriv (deriv (fun s => filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f (s,x))) t+
    deriv (deriv (fun y => filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f (t,y))) x=0 at h
  unfold cylinderJacobi
  rw [h,zero_add]

theorem cylinderJacobi_filledCylinderHigherLift_positive
    {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (ht : a<t) (x : ℝ) :
    cylinderJacobi (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p) (t,x)=
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t
        (x : AddCircle (2*Real.pi)) := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  let P := wholeCylinderFlatLift Q
  let C := filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f
  have hq (s : ℝ) : globalSourceMomentBounded Q false 0 s=0 :=
    filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1 hc hcritical ha hδ hδ1 f false 0 (by omega) s
  have hP : ContDiffAt ℝ 2 P (t,x) := (contDiff_two_wholeCylinderFlatLift hα Q hq).contDiffAt
  have hC : ContDiffAt ℝ 2 C (t,x) :=
    ((contDiffOn_filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f).of_le
      (by norm_num : (2 : ℕ∞ω)≤∞)).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
  have he : (fun p : ℝ × ℝ => Real.exp (-δ*p.1)*filledCylinderLift hα c d δ f p)=ᶠ[𝓝 (t,x)]
      (fun p => P p+C p) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioi a ×ˢ (univ : Set ℝ) from ⟨ht,mem_univ x⟩)] with p hp
    exact filledCylinderHigherLift_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f
      (⟨p.1,by change a≤p.1; exact (show a<p.1 from hp.1).le⟩ : Ici a) p.2
  rw [cylinderJacobi_congr_nhds t x he,cylinderJacobi_add_of_contDiffAt t x hP hC,
    cylinderJacobi_wholeCylinderFlatLift hα Q hq t x,
    cylinderJacobi_filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f ht x]
  have hsource := filledCylinderHigherFlatGlobalSource_on_end_positive hα hα1 hc hcritical ha hδ hδ1 f
    ((⟨t,ht.le⟩ : Ici a),(x : AddCircle (2*Real.pi)))
  have hsum := filledCylinderHigherLift_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f
    (⟨t,ht.le⟩ : Ici a) x
  have hval := filledCylinderLift_on_cylinder (c := c) (d := d) (δ := δ) hα f (⟨t,ht.le⟩ : Ici a) x
  change values Q (t,(x : AddCircle (2*Real.pi)))=_ at hsource
  change Real.exp (-δ*t)*filledCylinderLift hα c d δ f (t,x)=P (t,x)+C (t,x) at hsum
  rw [← hval] at hsource
  rw [hsource,hsum]
  ring

end Steklov.Realization.Analytic
