module

public import SteklovLean.Realization.Analytic.FilledCylinderGlobalExtension
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularShift
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonJointHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMeanZeroDecay

@[expose] public section

/-! Actual exponentially conjugated mean-zero Poisson continuation in the
complete joint Holder carrier. The weight is not truncated below zero. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set Neck
local instance localInstance_4f35a555_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def weightedPoissonJointConstant (α : ℝ≥0) : ℝ :=
  (Real.exp 2+12*Real.exp 1)*poissonJointHolderConstant α+2*(Real.exp 1+12)

theorem weightedPoissonJointConstant_nonneg (α : ℝ≥0) : 0≤weightedPoissonJointConstant α := by
  unfold weightedPoissonJointConstant
  positivity [poissonJointHolderConstant_nonneg α]

theorem sourceToContinuous_circlePoissonSource {α : ℝ≥0} {r : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    (q : Source (AddCircle (2*Real.pi)) α) :
    sourceToContinuousCLM α (circlePoissonSourceCLM hr0 hr1 α q)=circlePoissonFamily r (sourceToContinuousCLM α q) := by
  ext θ
  rw [circlePoissonFamily_eq hr0 hr1]
  rfl

section
variable {α : ℝ≥0} (hα1 : (α : ℝ)<1) {δ : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0)
include hmean hα1 hδ hδ1

theorem weightedPoissonRetraction_point_bound (p : GlobalAngularCylinder) :
    Real.exp (δ*p.1)*|halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p)|≤
      (Real.exp 1+12)*‖q‖ := by
  by_cases hp : p.1≤1
  · have he : Real.exp (δ*p.1)≤Real.exp 1 :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hp hδ).trans (by simpa using hδ1))
    have hb := (abs_halfCylinderPoisson_le _ (filledCylinderRetraction 0 p)).trans (norm_sourceToContinuous_le q)
    exact (mul_le_mul he hb (abs_nonneg _) (Real.exp_pos _).le).trans (by nlinarith [norm_nonneg q])
  · have hp0 : 0≤p.1 := by linarith
    have hlog : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
    have hr : Real.exp (-p.1)≤(1 : ℝ)/2 := by
      calc
        _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]; norm_num
    have hn := norm_circlePoissonSource_meanZero_small_le (Real.exp_pos (-p.1)).le hr q hmean
    have hv := (abs_values_le_norm (circlePoissonSourceCLM (Real.exp_pos (-p.1)).le (by linarith : Real.exp (-p.1)<1) α q) p.2).trans hn
    have he : Real.exp (δ*p.1)*Real.exp (-p.1)≤1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have heq : halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p)=
        values (circlePoissonSourceCLM (Real.exp_pos (-p.1)).le (by linarith : Real.exp (-p.1)<1) α q) p.2 := by
      change circlePoissonFamily (Real.exp (-max 0 p.1)) (sourceToContinuousCLM α q) p.2=_
      rw [max_eq_right hp0,circlePoissonFamily_eq (Real.exp_pos (-p.1)).le (by linarith : Real.exp (-p.1)<1)]
      rfl
    rw [heq]
    have hb := mul_le_mul_of_nonneg_left hv (Real.exp_pos (δ*p.1)).le
    have hm := mul_le_mul_of_nonneg_right he (by positivity : 0≤12*‖q‖)
    nlinarith only [hb,hm,mul_nonneg (Real.exp_pos (1 : ℝ)).le (norm_nonneg q)]

theorem weightedPoissonRetraction_local_increment (p z : GlobalAngularCylinder) (hpz : dist p z≤1) :
    Real.exp (δ*p.1)*|halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p)-
      halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 z)|≤
      ((Real.exp 2+12*Real.exp 1)*poissonJointHolderConstant α)*‖q‖*(dist p z)^(α : ℝ) := by
  have hJ := poissonJointHolderConstant_nonneg α
  have hd : |p.1-z.1|≤dist p z := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  by_cases hp : p.1≤2
  · have h := halfCylinderPoisson_source_joint_holder hα1 q (filledCylinderRetraction 0 p) (filledCylinderRetraction 0 z)
    have hdist := (filledCylinderRetraction_lipschitz 0).dist_le_mul p z
    simp only [NNReal.coe_one,one_mul] at hdist
    have h' := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist α.property) (mul_nonneg hJ (norm_nonneg q)))
    have he : Real.exp (δ*p.1)≤Real.exp 2 := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hp hδ).trans (by nlinarith))
    have hb := (mul_le_mul_of_nonneg_left h' (Real.exp_pos (δ*p.1)).le).trans
      (mul_le_mul_of_nonneg_right he (by positivity : 0≤poissonJointHolderConstant α*‖q‖*(dist p z)^(α : ℝ)))
    nlinarith only [hb,mul_nonneg (by positivity : 0≤12*Real.exp 1*poissonJointHolderConstant α)
      (mul_nonneg (norm_nonneg q) (Real.rpow_nonneg (dist_nonneg : 0≤dist p z) (α : ℝ)))]
  · let s := p.1-1
    have hs : 1<s := by dsimp [s]; linarith
    have hz : s≤z.1 := by have ht := le_abs_self (p.1-z.1); dsimp [s]; linarith
    have hr : Real.exp (-s)≤(1 : ℝ)/2 := by
      have hlog : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
      calc
        _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]; norm_num
    let Q := circlePoissonSourceCLM (Real.exp_pos (-s)).le (by linarith : Real.exp (-s)<1) α q
    let P : FilledCylinder 0 := (⟨p.1-s,by change 0≤p.1-s; dsimp [s]; linarith⟩,p.2)
    let Z : FilledCylinder 0 := (⟨z.1-s,by exact sub_nonneg.mpr hz⟩,z.2)
    have hnorm : ‖Q‖≤12*Real.exp (-s)*‖q‖ := norm_circlePoissonSource_meanZero_small_le _ hr q hmean
    have hshift (u : GlobalAngularCylinder) (hu : s≤u.1) :
        halfCylinderPoisson (sourceToContinuousCLM α Q) ((⟨u.1-s,sub_nonneg.mpr hu⟩ : Ici (0 : ℝ)),u.2)=
          halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 u) := by
      change circlePoissonFamily (Real.exp (-(u.1-s))) (sourceToContinuousCLM α Q) u.2=_
      rw [sourceToContinuous_circlePoissonSource,logarithmicPoissonFamily_semigroup _ (by linarith : 0≤u.1-s) (by linarith : 0≤s)]
      change circlePoissonFamily (Real.exp (-(u.1-s+s))) (sourceToContinuousCLM α q) u.2=
        circlePoissonFamily (Real.exp (-max 0 u.1)) (sourceToContinuousCLM α q) u.2
      rw [sub_add_cancel,max_eq_right (by linarith : 0≤u.1)]
    have hd' : dist P Z=dist p z := by
      simp only [P,Z,Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right]
    have h := halfCylinderPoisson_source_joint_holder hα1 Q P Z
    change |halfCylinderPoisson (sourceToContinuousCLM α Q) ((⟨p.1-s,_⟩ : Ici (0 : ℝ)),p.2)-
      halfCylinderPoisson (sourceToContinuousCLM α Q) ((⟨z.1-s,_⟩ : Ici (0 : ℝ)),z.2)|≤_ at h
    rw [hshift p (by dsimp [s]; linarith),hshift z hz,hd'] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hJ) (by positivity))
    have he : Real.exp (δ*p.1)*Real.exp (-s)≤Real.exp 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [s]
      nlinarith
    have hb := mul_le_mul_of_nonneg_left h' (Real.exp_pos (δ*p.1)).le
    have hm := mul_le_mul_of_nonneg_right he
      (by positivity : 0≤12*poissonJointHolderConstant α*‖q‖*(dist p z)^(α : ℝ))
    nlinarith only [hb,hm,mul_nonneg (Real.exp_pos (2 : ℝ)).le
      (mul_nonneg (mul_nonneg hJ (norm_nonneg q)) (Real.rpow_nonneg (dist_nonneg : 0≤dist p z) (α : ℝ)))]

end
end Steklov.Realization.Analytic.Holder
