module

public import SteklovLean.Realization.Analytic.FilledCylinderC2ClassicalOperator
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveCandidatePointwise
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveCandidateRobin

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2b1fb7c2_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2) (hd0 : d≠0)
    (ha : 0≤a) (hw : zeroField a=c) (hδ : 0<δ) (hδ1 : δ<1)
    (f : FilledCylinderSource a α) (E : FilledC2HolderJet a α)
    (hE : ∀ p, values (E.val 0) p=filledCylinderCandidate hα c d δ f p)

include hα hα1 hc hcritical hd0 ha hw hδ hδ1 hE

theorem filledCylinderCandidateJet_equation_positive (p : FilledCylinder a) (hp : a<p.1.val) :
    values (E.val 3) p+values (E.val 5) p+2*neckPotential p.1.val*values (E.val 0) p=
      Real.exp (-δ*p.1.val)*values f p := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  have hlocal : filledC2HolderJetLift E =ᶠ[nhds (p.1.val,x)] filledCylinderCandidateLift hα c d δ f := by
    filter_upwards [(continuous_fst.tendsto (p.1.val,x)) (lt_mem_nhds hp)] with z hz
    calc
      filledC2HolderJetLift E z=filledCylinderCandidate hα c d δ f
          (halfLineRetraction a z.1,(z.2 : AddCircle (2*Real.pi))) := hE _
      _ = filledCylinderCandidateLift hα c d δ f ((halfLineRetraction a z.1).val,z.2) :=
        (filledCylinderCandidateLift_on_cylinder hα f (halfLineRetraction a z.1) z.2).symm
      _ = filledCylinderCandidateLift hα c d δ f z := by rw [halfLineRetraction_eq hz.le]
  have h := (cylinderJacobi_congr_nhds p.1.val x hlocal).trans
    (cylinderJacobi_filledCylinderCandidateLift_positive hα hα1 hc hcritical hd0 ha hw hδ hδ1.le f hp x)
  rw [cylinderJacobi_filledC2HolderJetLift E hp x] at h
  have hr : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  simpa only [filledCylinderPhysicalSource,hr,hx] using h

theorem filledCylinderCandidateJet_robin_positive  (θ : AddCircle (2*Real.pi)) :
    values (E.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values (E.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=0 := by
  have hrad := filledC2HolderJet_radial_derivative E 0 (⟨a,(show a≤a from le_rfl)⟩ : Ici a) θ
  have hderiv : HasDerivWithinAt (filledCylinderCandidateRadialContinuation hα c d δ f θ)
      (values (E.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) (Ici a) a := by
    apply hrad.congr
    · intro s hs
      change filledCylinderCandidateRadialContinuation hα c d δ f θ s=
        values (E.val 0) (halfLineRetraction a s,θ)
      have hr : halfLineRetraction a s=(⟨s,hs⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hs)
      rw [hr,filledCylinderCandidateRadialContinuation_on_end hα f θ (⟨s,hs⟩ : Ici a)]
      exact (hE _).symm
    · change filledCylinderCandidateRadialContinuation hα c d δ f θ a=
        values (E.val 0) (halfLineRetraction a a,θ)
      have hr : halfLineRetraction a a=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq le_rfl)
      rw [hr,filledCylinderCandidateRadialContinuation_on_end hα f θ (⟨a,(show a≤a from le_rfl)⟩ : Ici a)]
      exact (hE _).symm
  have h1 := hderiv.derivWithin (uniqueDiffWithinAt_Ici a)
  have h2 := derivWithin_filledCylinderCandidate_robin_positive hα hc hcritical hd0 hw hδ hδ1 f θ
  rw [hE]
  linarith only [h1,h2]
end
end Steklov.Realization.Analytic
