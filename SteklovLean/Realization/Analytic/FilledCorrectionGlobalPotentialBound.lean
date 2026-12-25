module

public import SteklovLean.Realization.Analytic.FilledCorrectionEndPotentialBound
public import SteklovLean.Realization.Analytic.PhysicalCanonicalObservationLift
public import SteklovLean.Realization.Analytic.QuotientGlobalNativePotentialBound

@[expose] public section

/-! Actual SAME solved correction at arbitrary genuine cylinder points,
with explicit logarithmic observation displacement and source mass. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

theorem filledPeriodizedCorrection_canonical_value_bound {d δ C R Cq N M : ℝ} {α : ℝ≥0}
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
    (p : FilledCylinder (filledDoublingA d)) (x : ℂ) (hx : |x.im|≤Real.pi*filledDoublingScale d t0.val)
    (hX : physicalCentreCylinderProjection (filledDoublingScale d t0.val) (t0.val,θ0) x=(p.1.val,p.2)) :
    let k := filledDoublingScale d t0.val
    let B := Real.pi*Cq*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (‖x‖+2*Real.pi*k+2))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    |filledWeightedEndValue δ C U p|≤
      (filledGreenStripMassCoefficient d (t0.val+8)*((12*Real.exp 8)*M)+
        2*((12*Real.exp 8)*H))/(2*Real.pi) := by
  let F := fun y : ℝ×AddCircle (2*Real.pi) => filledNativeToCylinderFactor d y.1*
    physicalCentreQuotientPeriodization (filledDoublingScale d t0.val) (t0.val,θ0) (values q) y
  obtain ⟨hiF,hF⟩ := quotient_periodized_native_mass hd0.le hd t0 θ0 q hsupp hzero hint.integrableOn
  have hmF := hF.trans (mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ)≤12*Real.exp 8))
  obtain ⟨hiK,hK⟩ := quotient_native_log_potential_bound_global hd0.le hd t0 θ0 q hint hR hCq hN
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


theorem filledPeriodizedCorrection_global_value_bound {d δ C R Cq N M : ℝ} {α : ℝ≥0}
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
    (p : FilledCylinder (filledDoublingA d)) :
    let k := filledDoublingScale d t0.val
    let B := Real.pi*Cq*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log ((k*(|p.1.val-t0.val|+Real.pi))+2*Real.pi*k+2))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    |filledWeightedEndValue δ C U p|≤
      (filledGreenStripMassCoefficient d (t0.val+8)*((12*Real.exp 8)*M)+
        2*((12*Real.exp 8)*H))/(2*Real.pi) := by
  have hk := filledDoublingScale_pos hd0.le hd t0.property
  obtain ⟨x,hX,hcanon,hxn⟩ := exists_physicalCentreCylinderProjection_canonical hk (t0.val,θ0) (p.1.val,p.2)
  have hb := filledPeriodizedCorrection_canonical_value_bound hd0 hd hδ hδ1 hα hα1 t0 θ0 q hint
    hR hCq hN hq hsupp hzero hmass G hG U hPDE hRobin p x hcanon hX
  have hM0 : 0≤M := (integral_nonneg (fun z => abs_nonneg (values q z))).trans hmass
  have hlog := Real.log_le_log
    (by positivity : 0<‖x‖+2*Real.pi*filledDoublingScale d t0.val+2)
    (add_le_add (add_le_add hxn (le_refl (2*Real.pi*filledDoublingScale d t0.val))) (le_refl 2))
  apply hb.trans
  gcongr


end Steklov.Realization.Analytic
