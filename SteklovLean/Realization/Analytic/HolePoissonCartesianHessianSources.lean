module

public import SteklovLean.Realization.Analytic.HolePhysicalPoissonSource
public import SteklovLean.Realization.Analytic.HolePoissonHessianFrameReading
public import SteklovLean.Realization.Analytic.RealPolarHessianRotation

@[expose] public section

/-! Genuine joint Holder fields of fixed-frame Cartesian Poisson Hessian
entries, obtained by rotating the actual polar-frame components. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f225820f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeClosedAngularSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (sine : Bool) :
    Source HoleClosedPolarAnnulus α :=
  nonexpandingSourcePullback ⟨Prod.snd,continuous_snd⟩
    (LipschitzWith.of_dist_le_mul (fun p q => by
      change dist p.2 q.2≤(1 : ℝ)*max (dist p.1 q.1) (dist p.2 q.2)
      rw [one_mul]; exact le_max_right _ _)) (realAngularModeSource sine 1 α hα1)

theorem norm_holeClosedAngularSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (sine : Bool) :
    ‖holeClosedAngularSource hα1 sine‖≤2 := by
  apply (norm_nonexpandingSourcePullback_le _ _ _).trans
  simpa only [Nat.cast_one,Real.one_rpow,mul_one] using
    norm_realAngularModeSource_le sine (by norm_num : 1≤(1 : ℕ)) α hα1

def holeClosedCartesianHessianSources {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : Fin 3 → Source HoleClosedPolarAnnulus α :=
  let H := holeClosedHessianFrameSources hα hα1 f
  let c := holeClosedAngularSource hα1.le false
  let s := holeClosedAngularSource hα1.le true
  let cc := sourceProduct c c
  let cs := sourceProduct c s
  let ss := sourceProduct s s
  ![sourceProduct cc (H 0)-(2 : ℝ) • sourceProduct cs (H 1)+sourceProduct ss (H 2),
    sourceProduct cs (H 0)+sourceProduct (cc-ss) (H 1)-sourceProduct cs (H 2),
    sourceProduct ss (H 0)+(2 : ℝ) • sourceProduct cs (H 1)+sourceProduct cc (H 2)]

theorem norm_holeClosedCartesianHessianSources_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3) :
    ‖holeClosedCartesianHessianSources hα hα1 f i‖≤65536*poissonC2HolderConstant α*‖f‖ := by
  let H := holeClosedHessianFrameSources hα hα1 f
  let c := holeClosedAngularSource hα1.le false
  let s := holeClosedAngularSource hα1.le true
  let cc := sourceProduct c c
  let cs := sourceProduct c s
  let ss := sourceProduct s s
  let B := poissonC2HolderConstant α*‖f‖
  have hB : 0≤B := (norm_nonneg (holeClosedPoissonCoordinateSource hα hα1 f 0)).trans
    (norm_holeClosedPoissonCoordinateSource_le hα hα1 f 0)
  have hH (j : Fin 3) : ‖H j‖≤640*B :=
    (norm_holeClosedHessianFrameSources_le hα hα1 f j).trans_eq (by dsimp only [B]; ring)
  have hc : ‖c‖≤2 := norm_holeClosedAngularSource_le hα1.le false
  have hs : ‖s‖≤2 := norm_holeClosedAngularSource_le hα1.le true
  have hprod (a b : Source HoleClosedPolarAnnulus α) (ha : ‖a‖≤2) (hb : ‖b‖≤2) :
      ‖sourceProduct a b‖≤8 := (norm_sourceProduct_le _ _).trans (by
    have hm := mul_le_mul ha hb (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)
    nlinarith only [hm])
  have hcc : ‖cc‖≤8 := hprod c c hc hc
  have hcs : ‖cs‖≤8 := hprod c s hc hs
  have hss : ‖ss‖≤8 := hprod s s hs hs
  have hp (q : Source HoleClosedPolarAnnulus α) (hq : ‖q‖≤8) (j : Fin 3) :
      ‖sourceProduct q (H j)‖≤10240*B := (norm_sourceProduct_le _ _).trans (by
    have hm := mul_le_mul hq (hH j) (norm_nonneg _) (by norm_num : (0 : ℝ)≤8)
    nlinarith only [hm])
  have hd : ‖sourceProduct (cc-ss) (H 1)‖≤20480*B := (norm_sourceProduct_le _ _).trans (by
    have hd : ‖cc-ss‖≤16 := (norm_sub_le _ _).trans (by linarith)
    have hm := mul_le_mul hd (hH 1) (norm_nonneg _) (by norm_num : (0 : ℝ)≤16)
    nlinarith only [hm])
  have htwo : ‖(2 : ℝ) • sourceProduct cs (H 1)‖≤20480*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    nlinarith [hp cs hcs 1]
  suffices hb : ‖holeClosedCartesianHessianSources hα hα1 f i‖≤65536*B by
    exact hb.trans_eq (by dsimp only [B]; ring)
  fin_cases i
  · exact (norm_add_le _ _).trans (by
      have h := (norm_sub_le _ _).trans (add_le_add (hp cc hcc 0) htwo)
      linarith [hp ss hss 2])
  · exact (norm_sub_le _ _).trans (by
      have h := (norm_add_le _ _).trans (add_le_add (hp cs hcs 0) hd)
      linarith [hp cs hcs 2])
  · exact (norm_add_le _ _).trans (by
      have h := (norm_add_le _ _).trans (add_le_add (hp ss hss 0) htwo)
      linarith [hp cc hcc 2])

theorem holeClosedCartesianHessianSources_actual {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (r : HoleClosedRadialInterval) (hr : 1<r.val) (x : ℝ) (i : Fin 3) :
    let H := fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint r.val x)
    values (holeClosedCartesianHessianSources hα hα1 f i) (r,(x : AddCircle (2*Real.pi)))=
      (![H (1,0) (1,0),H (1,0) (0,1),H (0,1) (0,1)] : Fin 3 → ℝ) i := by
  let H := fderiv ℝ (fderiv ℝ (holeCartesianPoissonValue 1 f.val.1)) (realPolarPoint r.val x)
  have hu := contDiffAt_holeCartesianPoissonValue (by norm_num : (0 : ℝ)<1) hr f x
  have hsym := (hu.isSymmSndFDerivAt (by norm_num)).eq (realPolarAngular 1 x) (realPolarRadial x)
  have hrot := realPolar_hessian_fixed_frame H x hsym
  have hc : values (holeClosedAngularSource hα1.le false) (r,(x : AddCircle (2*Real.pi)))=Real.cos x := by
    change circleCosine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=Real.cos x
    exact circleFirstCosine_real x
  have hs : values (holeClosedAngularSource hα1.le true) (r,(x : AddCircle (2*Real.pi)))=Real.sin x := by
    change circleSine (2*Real.pi) 1 (x : AddCircle (2*Real.pi))=Real.sin x
    exact circleFirstSine_real x
  have hF (j : Fin 3) := holeUnitPoissonHessianFrame_source_reading hα hα1 f r hr x j
  fin_cases i
  all_goals
    simp only [holeClosedCartesianHessianSources,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Matrix.head_cons,Fin.reduceFinMk]
    change _=H _ _
  · change _=H (1,0) (1,0)
    rw [hrot.1]
    change values (holeClosedAngularSource hα1.le false) _*values (holeClosedAngularSource hα1.le false) _*
      values (holeClosedHessianFrameSources hα hα1 f 0) _-2*(values (holeClosedAngularSource hα1.le false) _*
      values (holeClosedAngularSource hα1.le true) _*values (holeClosedHessianFrameSources hα hα1 f 1) _)+
      values (holeClosedAngularSource hα1.le true) _*values (holeClosedAngularSource hα1.le true) _*
      values (holeClosedHessianFrameSources hα hα1 f 2) _=_
    rw [hc,hs,hF 0,hF 1,hF 2]
    simp only [holeUnitPoissonHessianFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Fin.reduceFinMk]
    dsimp only [H]
    ring
  · change _=H (1,0) (0,1)
    rw [hrot.2.1]
    change values (holeClosedAngularSource hα1.le false) _*values (holeClosedAngularSource hα1.le true) _*
      values (holeClosedHessianFrameSources hα hα1 f 0) _+
      (values (holeClosedAngularSource hα1.le false) _*values (holeClosedAngularSource hα1.le false) _-
      values (holeClosedAngularSource hα1.le true) _*values (holeClosedAngularSource hα1.le true) _)*
      values (holeClosedHessianFrameSources hα hα1 f 1) _-
      values (holeClosedAngularSource hα1.le false) _*values (holeClosedAngularSource hα1.le true) _*
      values (holeClosedHessianFrameSources hα hα1 f 2) _=_
    rw [hc,hs,hF 0,hF 1,hF 2]
    simp only [holeUnitPoissonHessianFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Fin.reduceFinMk]
    dsimp only [H]
    ring
  · change _=H (0,1) (0,1)
    rw [hrot.2.2]
    change values (holeClosedAngularSource hα1.le true) _*values (holeClosedAngularSource hα1.le true) _*
      values (holeClosedHessianFrameSources hα hα1 f 0) _+2*(values (holeClosedAngularSource hα1.le false) _*
      values (holeClosedAngularSource hα1.le true) _*values (holeClosedHessianFrameSources hα hα1 f 1) _)+
      values (holeClosedAngularSource hα1.le false) _*values (holeClosedAngularSource hα1.le false) _*
      values (holeClosedHessianFrameSources hα hα1 f 2) _=_
    rw [hc,hs,hF 0,hF 1,hF 2]
    simp only [holeUnitPoissonHessianFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Fin.reduceFinMk]
    dsimp only [H]
    ring

def holeClosedPhysicalCartesianHessianSource {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3) :
    Source (HolePhysicalAnnulus R) α := holePhysicalSource hR (holeClosedCartesianHessianSources hα hα1 f i)

theorem holeClosedPhysicalCartesianHessianSource_scaled_norm_le {R : ℝ} (hR : 0<R) {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 3) :
    sourceScaledHolderNorm R (holeClosedPhysicalCartesianHessianSource hR hα hα1 f i)≤
      (1+Real.pi^(α : ℝ))*(65536*poissonC2HolderConstant α*‖f‖) :=
  (holePhysicalSource_scaled_norm_le hR _).trans
    (mul_le_mul_of_nonneg_left (norm_holeClosedCartesianHessianSources_le hα hα1 f i) (by positivity))


end Steklov.Realization.Analytic
