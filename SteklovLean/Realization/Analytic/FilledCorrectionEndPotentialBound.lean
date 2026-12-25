module

public import SteklovLean.Realization.Analytic.FilledGreenMassLogEstimate
public import SteklovLean.Realization.Analytic.FilledPeriodizedCorrectionGreen
public import SteklovLean.Realization.Analytic.QuotientNativePotentialBound

@[expose] public section

/-! End-mass and log-potential bounds control the same actual PDE solution
via its proved Green representation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

theorem cylinder_strip_integral_le_end {a b : ℝ}
    (F : ℝ×AddCircle (2*Real.pi) → ℝ)
    (hi : Integrable F ((volume.restrict (Ici a)).prod volume))
    (h0 : ∀ p, 0≤F p) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))), F p
      ∂(volume : Measure ℝ).prod volume)≤
      ∫ p, F p ∂(volume.restrict (Ici a)).prod volume := by
  rw [Measure.restrict_prod_eq_prod_univ] at hi ⊢
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall (fun p hp => ⟨hp.1.1,Set.mem_univ _⟩))

theorem filledDoubling_solution_mass_log_end_bound {d δ b C M P : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (G : FilledCylinderSource (filledDoublingA d) α) (hb : filledDoublingA d≤b)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ G s φ=0)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hPDE : ∀ p, filledDoublingA d<p.1.val →
      filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values G p)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (F : ℝ×AddCircle (2*Real.pi) → ℝ)
    (hF : ∀ p, filledDoublingA d≤p.1 → filledCylinderPhysicalSource δ G p.1 p.2=F p)
    (p : FilledCylinder (filledDoublingA d))
    (hiM : Integrable (fun y => |F y|)
      ((volume.restrict (Ici (filledDoublingA d))).prod volume))
    (hiP : Integrable (fun y => |Real.log (dist (p.1.val,p.2) y)| *|F y|)
      ((volume.restrict (Ici (filledDoublingA d))).prod volume))
    (hM : (∫ y, |F y| ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)≤M)
    (hPot : (∫ y, |Real.log (dist (p.1.val,p.2) y)| *|F y|
      ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)≤P) :
    |filledWeightedEndValue δ C U p|≤(filledGreenStripMassCoefficient d b*M+2*P)/(2*Real.pi) := by
  rw [filledDoubling_solution_eq_green_strip_integral hd0 hd hδ hδ1 hα hα1 G hb hsupp U hPDE hRobin p]
  apply filledDoublingGreen_strip_convolution_of_mass_log_bounds hd0 hd p.1.property hb p.2
    (fun y => filledCylinderPhysicalSource δ G y.1 y.2) (continuous_filledCylinderPhysicalSource G).measurable
  · intro y hy
    exact abs_filledCylinderPhysicalSource_le_source_norm (filledDoublingA_nonneg hd) hδ.le G hy.1.1 y.2
  · have he : (∫ y in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
        |filledCylinderPhysicalSource δ G y.1 y.2| ∂(volume : Measure ℝ).prod volume)=
        ∫ y in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
          |F y| ∂(volume : Measure ℝ).prod volume := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      intro y hy
      dsimp only
      rw [hF y hy.1.1]
    rw [he]
    exact (cylinder_strip_integral_le_end _ hiM (fun y => abs_nonneg _)).trans hM
  · have he : (∫ y in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
        |Real.log (dist (p.1.val,p.2) y)| *|filledCylinderPhysicalSource δ G y.1 y.2|
          ∂(volume : Measure ℝ).prod volume)=
        ∫ y in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
          |Real.log (dist (p.1.val,p.2) y)| *|F y| ∂(volume : Measure ℝ).prod volume := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      intro y hy
      dsimp only
      rw [hF y hy.1.1]
    rw [he]
    exact (cylinder_strip_integral_le_end _ hiP (fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hPot

theorem filledPeriodizedCorrection_near_value_bound {d δ C R Cq N M : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hint : Integrable (fun z : ℂ => |values q z|) volume)
    (hR : 0<R) (hCq : 0≤Cq) (hN : 0≤N)
    (hq : ∀ z, |values q z|≤(Cq/R)*N)
    (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hmass : (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      |values q z| ∂volume)≤M)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hPDE : ∀ p, filledDoublingA d<p.1.val →
      filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (p : FilledCylinder (filledDoublingA d)) (x : ℂ) (hx : ‖x‖≤2)
    (hX : physicalCentreCylinderProjection (filledDoublingScale d t0.val) (t0.val,θ0) x=(p.1.val,p.2)) :
    let k := filledDoublingScale d t0.val
    let B := Real.pi*Cq*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    |filledWeightedEndValue δ C U p|≤
      (filledGreenStripMassCoefficient d (t0.val+8)*((12*Real.exp 8)*M)+
        2*((12*Real.exp 8)*H))/(2*Real.pi) := by
  let F := fun y : ℝ×AddCircle (2*Real.pi) => filledNativeToCylinderFactor d y.1*
    physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) y
  obtain ⟨hiF,hF⟩ := quotient_periodized_native_mass hd0.le hd t0 θ0 q hsupp hzero hint.integrableOn
  have hmF := hF.trans (mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ)≤12*Real.exp 8))
  obtain ⟨hiK,hK⟩ := quotient_native_log_potential_bound hd0.le hd t0 θ0 q hint hR hCq hN
    hq hsupp hzero hmass x hx
  rw [hX] at hiK hK
  have hb : filledDoublingA d≤t0.val+8 := by
    have ht : filledDoublingA d≤t0.val := t0.property
    linarith
  have hsrc : ∀ y : ℝ×AddCircle (2*Real.pi), filledDoublingA d≤y.1 →
      filledCylinderPhysicalSource δ G y.1 y.2=F y := by
    intro y hy
    exact filledPeriodizedCylinderForcing_physicalSource t0 θ0 q G hG hy y.2
  have hPeq : ∀ y, filledDoublingA d<y.1.val →
      filledWeightedEndJacobi δ C U y=Real.exp (-δ*y.1.val)*values G y := by
    intro y hy
    rw [hPDE y hy,filledPeriodizedCylinderForcing_unweighted_values t0 θ0 q G hG y]
  exact filledDoubling_solution_mass_log_end_bound hd0 hd hδ hδ1 hα hα1 G hb
    (filledPeriodizedCylinderForcing_physicalSource_zero_far hd0.le hd t0 θ0 q hsupp G hG)
    U hPeq hRobin F hsrc p hiF hiK hmF hK

end Steklov.Realization.Analytic
