module

public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen

@[expose] public section

/-! Actual whole-line flat height/first-derivative Fourier sums. The first
series is summable because the original source has genuine Holder decay. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_f8329a62_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem globalSourceMomentBounded_frequency_bound {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (sine : Bool) (n : ℕ) (hn : 0<n) :
    ‖globalSourceMomentBounded q sine (n : ℤ)‖≤‖q‖*(Real.pi/(n : ℝ))^(α : ℝ) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  rw [Real.norm_eq_abs]
  have h := source_complex_fourier_decay (2*Real.pi) q t n (by omega)
  have he : (2*Real.pi)/(2*(n : ℝ))=Real.pi/(n : ℝ) := by field_simp
  rw [he] at h
  have hm := angularMoment_fourierCoeff (2*Real.pi)
    ((values q).continuous.comp (continuous_const.prodMk continuous_id :
      Continuous (fun θ : AddCircle (2*Real.pi) => (t,θ)))) sine (n : ℤ)
  dsimp only [Function.comp_def] at hm
  have ha : |globalSourceMomentBounded q sine (n : ℤ) t|≤
      ‖fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values q (t,θ) : ℂ)) (n : ℤ)‖ := by
    change |angularMoment (2*Real.pi) (fun θ => values q (t,θ)) sine (n : ℤ)|≤_
    rw [hm]
    cases sine
    · exact Complex.abs_re_le_norm _
    · simpa only [ite_true,abs_neg] using Complex.abs_im_le_norm
        (fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values q (t,θ) : ℂ)) (n : ℤ))
  nlinarith only [ha,h,norm_nonneg (fourierCoeff (fun θ : AddCircle (2*Real.pi) => (values q (t,θ) : ℂ)) (n : ℤ))]

def wholeCylinderFlatAmplitude {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  2*(if first then wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t
    else wholeLineFlatGreen ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t)

def wholeCylinderFlatTerm {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first : Bool) (k : ℕ) (t : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => wholeCylinderFlatAmplitude q first false k t*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ+
    wholeCylinderFlatAmplitude q first true k t*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ,
    (continuous_const.mul (continuous_circleCosine _ _)).add (continuous_const.mul (continuous_circleSine _ _))⟩

def wholeCylinderFlatMajorant {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (first : Bool) (k : ℕ) : ℝ :=
  if first then (4*‖q‖*Real.pi^(α : ℝ))*(1/((k+1 : ℕ) : ℝ)^(1+(α : ℝ)))
    else 4*‖q‖*(1/((k+1 : ℕ) : ℝ)^2)

theorem summable_wholeCylinderFlatMajorant {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (first : Bool) : Summable (wholeCylinderFlatMajorant q first) := by
  cases first
  · exact ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left _
  · exact ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<1+(α : ℝ)))).mul_left _

theorem wholeCylinderFlatAmplitude_bound {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (k : ℕ) (t : ℝ) :
    |wholeCylinderFlatAmplitude q first sine k t|≤wholeCylinderFlatMajorant q first k/2 := by
  unfold wholeCylinderFlatAmplitude
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  cases first
  · have h := abs_globalMoment_wholeLineFlatGreen_le q sine ((k+1 : ℕ) : ℤ) (by positivity : 0<((k+1 : ℕ) : ℝ)) t
    unfold wholeCylinderFlatMajorant
    simp only [Bool.false_eq_true,ite_false]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)
  · have h := (abs_wholeLineFlatGreenFirst_le (by positivity : 0<((k+1 : ℕ) : ℝ))
      (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t).trans
      (div_le_div_of_nonneg_right (globalSourceMomentBounded_frequency_bound q sine (k+1) (by omega)) (by positivity))
    unfold wholeCylinderFlatMajorant
    simp only [ite_true]
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ)≤2)).trans_eq
    rw [Real.div_rpow Real.pi_pos.le (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
    field_simp
    ring

theorem norm_wholeCylinderFlatTerm_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first : Bool) (k : ℕ) (t : ℝ) : ‖wholeCylinderFlatTerm q first k t‖≤wholeCylinderFlatMajorant q first k := by
  apply (ContinuousMap.norm_le _ (by unfold wholeCylinderFlatMajorant; split <;> positivity)).mpr
  intro θ
  have hc := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (abs_nonneg (wholeCylinderFlatAmplitude q first false k t))
  have hs := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (abs_nonneg (wholeCylinderFlatAmplitude q first true k t))
  change |wholeCylinderFlatAmplitude q first false k t*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ+
    wholeCylinderFlatAmplitude q first true k t*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ|≤_
  have h := abs_add_le (wholeCylinderFlatAmplitude q first false k t*circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
    (wholeCylinderFlatAmplitude q first true k t*circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ) θ)
  rw [abs_mul,abs_mul] at h
  nlinarith only [h,hc,hs,wholeCylinderFlatAmplitude_bound q first false k t,wholeCylinderFlatAmplitude_bound q first true k t]

def wholeCylinderFlatCircle {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (first : Bool) (t : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) := ∑' k, wholeCylinderFlatTerm q first k t

theorem hasSum_wholeCylinderFlatTerm {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (first : Bool) (t : ℝ) :
    HasSum (fun k => wholeCylinderFlatTerm q first k t) (wholeCylinderFlatCircle q first t) :=
  ((summable_wholeCylinderFlatMajorant hα q first).of_norm_bounded (fun k => norm_wholeCylinderFlatTerm_le q first k t)).hasSum

theorem continuous_wholeCylinderFlatCircle {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (first : Bool) : Continuous (wholeCylinderFlatCircle q first) := by
  apply continuous_tsum _ (summable_wholeCylinderFlatMajorant hα q first) (norm_wholeCylinderFlatTerm_le q first)
  intro k
  have hc (sine : Bool) : Continuous (wholeCylinderFlatAmplitude q first sine k) := by
    unfold wholeCylinderFlatAmplitude
    apply continuous_const.mul
    cases first
    · exact continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_wholeLineFlatGreen (by positivity) _ t).continuousAt)
    · exact continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_wholeLineFlatGreenFirst (by positivity) _ t).continuousAt)
  let cosMap : C(AddCircle (2*Real.pi),ℝ) := ⟨circleCosine (2*Real.pi) ((k+1 : ℕ) : ℤ),continuous_circleCosine _ _⟩
  let sinMap : C(AddCircle (2*Real.pi),ℝ) := ⟨circleSine (2*Real.pi) ((k+1 : ℕ) : ℤ),continuous_circleSine _ _⟩
  change Continuous (fun t => wholeCylinderFlatAmplitude q first false k t • cosMap+
    wholeCylinderFlatAmplitude q first true k t • sinMap)
  exact ((hc false).smul continuous_const).add ((hc true).smul continuous_const)

end Steklov.Realization.Analytic
