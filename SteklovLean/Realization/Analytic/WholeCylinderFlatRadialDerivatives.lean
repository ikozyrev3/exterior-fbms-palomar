module

public import SteklovLean.Realization.Analytic.NeckCircleDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricPoissonDefect
public import SteklovLean.Realization.Analytic.WholeCylinderFlatSeries

@[expose] public section

/-! Genuine Banach-valued first and second radial derivatives of the flat
particular circle sum, reconstructed from actual normalized Fourier moments. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_4bc4085c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderFlatTerm_moment {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (k j : ℕ) (t : ℝ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (wholeCylinderFlatTerm q first j t)=
      if j=k then wholeCylinderFlatAmplitude q first sine k t/2 else 0 := by
  change angularMoment (2*Real.pi) (realCirclePair (2*Real.pi) (j+1)
    (wholeCylinderFlatAmplitude q first false j t) (wholeCylinderFlatAmplitude q first true j t)) sine ((k+1 : ℕ) : ℤ)=_
  rw [realCirclePair_moment _ _ _ (by omega) (by omega)]
  by_cases he : j=k
  · subst j
    cases sine <;> simp
  · have hne : k+1≠j+1 := by omega
    simp only [hne,he,ite_false]

theorem wholeCylinderFlatTerm_moment_zero {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (k : ℕ) (t : ℝ) :
    continuousAngularMomentCLM sine 0 (wholeCylinderFlatTerm q first k t)=0 := by
  change angularMoment (2*Real.pi) (wholeCylinderFlatTerm q first k t) sine 0=0
  have hc := (wholeCylinderFlatTerm q first k t).continuous
  have hm := angularMoment_fourierCoeff (2*Real.pi) hc sine 0
  have hf := fourierCoeff_real_mode_pair (2*Real.pi) ((k+1 : ℕ) : ℤ) 0
    (wholeCylinderFlatAmplitude q first false k t) (wholeCylinderFlatAmplitude q first true k t)
  have hn : (0 : ℤ)≠((k+1 : ℕ) : ℤ) := by omega
  have hn' : (0 : ℤ)≠ -((k+1 : ℕ) : ℤ) := by omega
  simp only [hn,hn',ite_false,mul_zero,add_zero] at hf
  change fourierCoeff (fun θ => ((wholeCylinderFlatTerm q first k t) θ : ℂ)) 0=0 at hf
  rw [hf] at hm
  cases sine <;> simpa only [ite_true,Bool.false_eq_true,ite_false,Complex.zero_re,Complex.zero_im,neg_zero] using hm

theorem wholeCylinderFlatCircle_moment {α : ℝ≥0} (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (k : ℕ) (t : ℝ) :
    continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (wholeCylinderFlatCircle q first t)=
      if first then wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t
        else wholeLineFlatGreen ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) t := by
  have hs := (continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ)).hasSum (hasSum_wholeCylinderFlatTerm hα q first t)
  simp only [wholeCylinderFlatTerm_moment] at hs
  have he := hs.tsum_eq.symm
  simp only [tsum_ite_eq,wholeCylinderFlatAmplitude] at he
  exact he.trans (by ring)

theorem wholeCylinderFlatCircle_moment_zero {α : ℝ≥0} (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α)
    (first sine : Bool) (t : ℝ) :
    continuousAngularMomentCLM sine 0 (wholeCylinderFlatCircle q first t)=0 := by
  have hs := (continuousAngularMomentCLM sine 0).hasSum (hasSum_wholeCylinderFlatTerm hα q first t)
  have hz : HasSum (fun _ : ℕ => (0 : ℝ))
      (continuousAngularMomentCLM sine 0 (wholeCylinderFlatCircle q first t)) := by
    simpa only [wholeCylinderFlatTerm_moment_zero] using hs
  exact hz.unique hasSum_zero

theorem hasDerivAt_wholeCylinderFlatCircle {α : ℝ≥0} (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) (t : ℝ) :
    HasDerivAt (wholeCylinderFlatCircle q false) (wholeCylinderFlatCircle q true t) t := by
  apply hasDerivAt_circleMap_of_momentDerivatives (a := t-1) (b := t+1) (by constructor <;> linarith)
    _ _ (continuous_wholeCylinderFlatCircle hα q true)
  intro x _ sine n
  cases n with
  | zero =>
    norm_num only [Nat.cast_zero]
    have he : (fun y => continuousAngularMomentCLM sine 0 (wholeCylinderFlatCircle q false y))=fun _ => 0 :=
      funext (wholeCylinderFlatCircle_moment_zero hα q false sine)
    rw [he,wholeCylinderFlatCircle_moment_zero hα q true sine x]
    exact hasDerivAt_const x 0
  | succ k =>
    have he : (fun y => continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (wholeCylinderFlatCircle q false y))=
        wholeLineFlatGreen ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) := by
      funext y
      exact wholeCylinderFlatCircle_moment hα q false sine k y
    rw [he,wholeCylinderFlatCircle_moment hα q true sine k x]
    exact hasDerivAt_wholeLineFlatGreen (by positivity) _ x

theorem continuous_globalSymmetricPoissonDefect_circle {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) : Continuous (globalSymmetricPoissonDefect q) := by
  let F : C(GlobalAngularCylinder,ℝ) := ⟨fun p => globalSymmetricPoissonDefect q p.1 p.2,
    continuous_globalSymmetricPoissonDefect hα q⟩
  exact F.curry.continuous

theorem hasDerivAt_wholeCylinderFlatCircleFirst {α : ℝ≥0} (hα : 0<(α : ℝ)) (q : Source GlobalAngularCylinder α) (t : ℝ) :
    HasDerivAt (wholeCylinderFlatCircle q true) (globalSymmetricPoissonDefect q t) t := by
  apply hasDerivAt_circleMap_of_momentDerivatives (a := t-1) (b := t+1) (by constructor <;> linarith)
    _ _ (continuous_globalSymmetricPoissonDefect_circle hα q)
  intro x _ sine n
  cases n with
  | zero =>
    norm_num only [Nat.cast_zero]
    have he : (fun y => continuousAngularMomentCLM sine 0 (wholeCylinderFlatCircle q true y))=fun _ => 0 :=
      funext (wholeCylinderFlatCircle_moment_zero hα q true sine)
    rw [he,globalSymmetricPoissonDefect_zero_mode hα q x sine]
    exact hasDerivAt_const x 0
  | succ k =>
    have he : (fun y => continuousAngularMomentCLM sine ((k+1 : ℕ) : ℤ) (wholeCylinderFlatCircle q true y))=
        wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) := by
      funext y
      exact wholeCylinderFlatCircle_moment hα q true sine k y
    rw [he,globalSymmetricPoissonDefect_moment_eq_second_deriv hα q x sine (by omega : 0<k+1)]
    have hd : deriv (wholeLineFlatGreen ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)))=
        wholeLineFlatGreenFirst ((k+1 : ℕ) : ℝ) (globalSourceMomentBounded q sine ((k+1 : ℕ) : ℤ)) :=
      funext (fun y => (hasDerivAt_wholeLineFlatGreen (by positivity) _ y).deriv)
    rw [← hd]
    exact ((contDiff_two_wholeLineFlatGreen (by positivity) _).differentiable_deriv_two x).hasDerivAt

theorem wholeCylinderFlatCircle_second_radial {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    deriv (deriv (fun x => wholeCylinderFlatCircle q false x θ)) t=globalSymmetricPoissonDefect q t θ := by
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have h0 (x : ℝ) := L.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_wholeCylinderFlatCircle hα q x)
  have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_wholeCylinderFlatCircleFirst hα q t)
  have he : deriv (fun x => wholeCylinderFlatCircle q false x θ)=fun x => wholeCylinderFlatCircle q true x θ :=
    funext (fun x => (h0 x).deriv)
  rw [he]
  exact h1.deriv


end Steklov.Realization.Analytic
