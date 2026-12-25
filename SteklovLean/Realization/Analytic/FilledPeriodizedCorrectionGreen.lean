module

public import SteklovLean.Realization.Analytic.FilledGreenCandidateRepresentation
public import SteklovLean.Realization.Analytic.FilledPeriodizedCylinderForcing

@[expose] public section

/-! Instantiate the genuine compact periodized geometric forcing in the
Green representation, retaining its lambda^2/Omega conversion and the same
correction's all-point equation, Robin trace and norm estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledPeriodizedCylinderForcing_unweighted_values {d δ : ℝ} {α : ℝ≥0}
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p) (p : FilledCylinder (filledDoublingA d)) :
    Real.exp (-δ*p.1.val)*values G p=
      filledNativeToCylinderFactor d p.1.val*filledPhysicalPeriodizedForcing t0 θ0 q p := by
  rw [hG p]
  have he : Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val)=1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = (Real.exp (-δ*p.1.val)*Real.exp (δ*p.1.val))*
      (filledNativeToCylinderFactor d p.1.val*filledPhysicalPeriodizedForcing t0 θ0 q p) := by ring
    _ = _ := by rw [he,one_mul]

theorem filledPeriodizedCylinderForcing_physicalSource {d δ s : ℝ} {α : ℝ≥0}
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (q : Source ℂ α)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p) (hs : filledDoublingA d≤s)
    (φ : AddCircle (2*Real.pi)) :
    filledCylinderPhysicalSource δ G s φ=filledNativeToCylinderFactor d s*
      filledPhysicalPeriodizedForcing t0 θ0 q ((⟨s,hs⟩ : Ici (filledDoublingA d)),φ) := by
  have hr : halfLineRetraction (filledDoublingA d) s=(⟨s,hs⟩ : Ici (filledDoublingA d)) :=
    Subtype.ext (halfLineRetraction_eq hs)
  unfold filledCylinderPhysicalSource
  rw [hr]
  simpa only [Subtype.coe_mk] using
    (filledPeriodizedCylinderForcing_unweighted_values (δ := δ) t0 θ0 q G hG
      ((⟨s,hs⟩ : Ici (filledDoublingA d)),φ))

theorem filledPeriodizedCylinderForcing_physicalSource_zero_far {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p) :
    ∀ s : ℝ, t0.val+8<s → ∀ φ, filledCylinderPhysicalSource δ G s φ=0 := by
  intro s hs φ
  have ht0 : filledDoublingA d≤t0.val := t0.property
  have hsa : filledDoublingA d≤s := by linarith
  rw [filledPeriodizedCylinderForcing_physicalSource t0 θ0 q G hG hsa φ,
    filledPhysicalPeriodizedForcing_zero_far hd0 hd t0 θ0 q hq _ hs.le,mul_zero]

theorem filledDoubling_solution_eq_green_strip_integral {d δ b C : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : FilledCylinderSource (filledDoublingA d) α) (hb : filledDoublingA d≤b)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hP : ∀ p, filledDoublingA d<p.1.val →
      filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p)
    (hR : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (p : FilledCylinder (filledDoublingA d)) :
    filledWeightedEndValue δ C U p=
      ∫ x in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
        filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) p.1.val x.1 p.2 x.2*
          filledCylinderPhysicalSource δ f x.1 x.2 ∂(volume : Measure ℝ).prod volume := by
  obtain ⟨D,V,hv,hVP,hVR,hVN⟩ := exists_filledDoubling_inverse_green_representation
    hd0 hd hδ hδ1 hα hα1 f hb hsupp
  have he := filledWeightedEnd_robin_values_eq hα1.le (filledDoublingA_nonneg hd) hδ.le hδ1.le
    (C := C) (D := D) U V (filledDoublingC_lower hd) hd hd0.ne'
    (zeroField_filledDoublingA hd0.le hd) (filledDoubling_critical_relation hd)
    (by intro x hx; rw [hP x hx,hVP x hx]) (by intro θ; rw [hR θ,hVR θ])
  exact (he p).trans (hv p)


end Steklov.Realization.Analytic
