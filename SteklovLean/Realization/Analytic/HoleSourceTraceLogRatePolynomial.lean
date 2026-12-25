module

public import SteklovLean.Realization.Analytic.HoleSourcePatchLogRate

@[expose] public section

/-! Polynomial dependence of the explicit one-cut logarithmic trace coefficient
on the inverse neck parameter. This converts the small-radius logarithmic
rate into the article's `Ostar(R)` bookkeeping under the positive coupling. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
open scoped Topology

def holeSourceGreenMassPolynomialConstant (L : ℝ) : ℝ :=
  35+|L|+2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
    Real.log (Real.exp 1+Real.pi)+Real.log 2+1)

def holeSourceGreenLogPolynomialConstant (L : ℝ) : ℝ :=
  holeSourceGreenMassPolynomialConstant L+34+2*Real.log 2+
    (12*Real.pi+2)*(3*Real.exp L)

def holeResidualCorrectionRatePolynomialConstant (α : ℝ≥0) (L : ℝ) : ℝ :=
  (12*Real.exp 8/(2*Real.pi))*
    (24*(Real.pi*holeResidualSharpCompactConstant α)+
      7*(Real.pi*holeResidualSharpCompactConstant α+
        8*Real.pi*holeGlobalMetricResidualConstant α)+
      7*(4*Real.pi*holeGlobalMetricResidualConstant α/Real.log 2))*
    (holeSourceGreenLogPolynomialConstant L+1)


theorem holeSourceGreenMassPolynomialConstant_nonneg (L : ℝ) :
    0≤holeSourceGreenMassPolynomialConstant L := by
  unfold holeSourceGreenMassPolynomialConstant
  have hs : 0≤∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2 := tsum_nonneg (fun _ => by positivity)
  have h1 : 0≤Real.log (Real.exp 1+Real.pi) := Real.log_nonneg
    (by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos])
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

theorem holeSourceGreenLogPolynomialConstant_nonneg (L : ℝ) :
    0≤holeSourceGreenLogPolynomialConstant L := by
  unfold holeSourceGreenLogPolynomialConstant
  have h := holeSourceGreenMassPolynomialConstant_nonneg L
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

theorem holeResidualCorrectionRatePolynomialConstant_nonneg {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (L : ℝ) :
    0≤holeResidualCorrectionRatePolynomialConstant α L := by
  unfold holeResidualCorrectionRatePolynomialConstant
  have hS : 0≤holeResidualSharpCompactConstant α := by
    exact holeResidualSharpCompactConstant_nonneg (by positivity)
  have hG : 0≤holeGlobalMetricResidualConstant α := by
    exact holeGlobalMetricResidualConstant_nonneg (by positivity)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hc := holeSourceGreenLogPolynomialConstant_nonneg L
  positivity


theorem holeResidualCorrectionLogRateConstant_le_inverse_neck_pow
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {d L t : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht0 : filledDoublingA d≤t)
    (ht : t≤filledDoublingT d+L) :
    holeResidualCorrectionLogRateConstant α d t 1 ≤
      holeResidualCorrectionRatePolynomialConstant α L*(1/|d|)^10 := by
  let X : ℝ := 1/|d|
  let k : ℝ := filledDoublingScale d t
  let A : ℝ := Real.pi*holeResidualSharpCompactConstant α*1
  let W : ℝ := 4*Real.pi*holeGlobalMetricResidualConstant α*1
  let m₀ : ℝ := A+2*W
  let m₁ : ℝ := W/Real.log 2
  let Q : ℝ := 12*Real.exp 8/(2*Real.pi)
  let G : ℝ := filledGreenStripMassCoefficient d (t+8)+6+
    6*Real.log (4+2*Real.pi*k)+2*(|Real.log k|+Real.log 2)
  have hXpos : 0<X := one_div_pos.mpr hd0.abs_pos
  have hXone : 1≤X := by
    dsimp [X]
    simpa [one_div] using hd0.one_le_inv' hd
  have hXpow : 1≤X^10 := one_le_pow₀ hXone
  have hlogX0 : 0≤Real.log X := Real.log_nonneg hXone
  have hlogX : Real.log X≤X := (Real.log_le_sub_one_of_pos hXpos).trans (by linarith)
  have hlogXeq : Real.log X=Real.log (1/d) := log_one_div_abs d
  have htshift : t+8-filledDoublingA d≤10*X+|L|+8 := by
    unfold filledDoublingT at ht
    rw [hlogXeq] at hlogX
    linarith [hlogX,le_abs_self L]
  have hkpos : 0<k := by
    dsimp [k]
    exact filledDoublingScale_pos hd0.le hd ht0
  have hklo : (1/2 : ℝ)≤k := by
    dsimp [k]
    exact (filledDoublingC_lower hd).trans
      (filledDoublingScale_lower hd0.le hd ht0)
  have hkinv : k⁻¹≤2 := by
    dsimp [k]
    exact filledDoublingScale_inverse_bound hd0.le hd ht0
  have hkupper : k≤(3*Real.exp L)*X^10 := by
    dsimp [k, X]
    exact (filledDoublingScale_truncated_bound hd0 hd ht0 ht).2
  have hlogk_upper : Real.log k≤k :=
    (Real.log_le_sub_one_of_pos hkpos).trans (by linarith)
  have hlogkinv_upper : -Real.log k≤1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hkpos)
    rw [Real.log_inv] at h
    have h' : -Real.log k≤k⁻¹-1 := by simpa using h
    linarith
  have hlogk_abs : |Real.log k|≤k+1 := by
    rw [abs_le]
    constructor <;> nlinarith [hlogk_upper,hlogkinv_upper,hkpos.le]
  have harg : 1≤4+2*Real.pi*k := by nlinarith [Real.pi_pos, hkpos.le]
  have hlogarg_nonneg : 0≤Real.log (4+2*Real.pi*k) := Real.log_nonneg harg
  have hlogarg_upper : Real.log (4+2*Real.pi*k)≤4+2*Real.pi*k :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hMass : filledGreenStripMassCoefficient d (t+8) ≤
      holeSourceGreenMassPolynomialConstant L*X := by
    have hsum : 0≤∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2 := tsum_nonneg (fun _ => by positivity)
    have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogbase : 0≤Real.log (Real.exp 1+Real.pi) := Real.log_nonneg
      (by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos])
    let B : ℝ := 23+|L|+2*((∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2)+
      Real.log (Real.exp 1+Real.pi)+Real.log 2+1)
    have hB : 0≤B := by
      dsimp [B]
      nlinarith [hsum,hlog2,hlogbase,abs_nonneg L]
    have hBmul : B≤B*(1/|d|) := by
      calc
        B=B*1 := by ring
        _≤B*X := mul_le_mul_of_nonneg_left hXone hB
        _=B*(1/|d|) := by dsimp [X]
    have htshift' : t+8-filledDoublingA d≤10*(1/|d|)+|L|+8 := by simpa [X] using htshift
    have hMass' : 15+2*(1/|d|)+(t+8-filledDoublingA d)+
        2*(∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2+Real.log (Real.exp 1+Real.pi)+Real.log 2+1) ≤
        (35+|L|+2*(∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2+Real.log (Real.exp 1+Real.pi)+Real.log 2+1))*(1/|d|) := by
      calc
        _ ≤ 15+2*(1/|d|)+(10*(1/|d|)+|L|+8)+
            2*(∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2+Real.log (Real.exp 1+Real.pi)+Real.log 2+1) := by
          have h := add_le_add_left htshift' (15+2*(1/|d|))
          have h' := add_le_add_right h
            (2*(∑' n : ℕ, 14/((n+2 : ℕ) : ℝ)^2+Real.log (Real.exp 1+Real.pi)+Real.log 2+1))
          simpa [add_assoc,add_left_comm,add_comm] using h'
        _ = B+12*(1/|d|) := by dsimp [B]; ring
        _ ≤ B*(1/|d|)+12*(1/|d|) := by linarith [hBmul]
        _ = _ := by dsimp [B]; ring
    simpa [filledGreenStripMassCoefficient,holeSourceGreenMassPolynomialConstant,
      one_div,div_eq_mul_inv,X] using hMass'
  have hGnonneg : 0≤G := by
    dsimp [G]
    have hmass := filledGreenStripMassCoefficient_nonneg hd0 (by linarith : filledDoublingA d≤t+8)
    positivity
  have hGbound : G≤holeSourceGreenLogPolynomialConstant L*X^10 := by
    have hmass0 := hMass.trans (mul_le_mul_of_nonneg_left
      (show X≤X^10 by
        have hX9 : 1≤X^9 := one_le_pow₀ hXone
        calc
          X=X*1 := by ring
          _≤X*X^9 := mul_le_mul_of_nonneg_left hX9 hXpos.le
          _=X^10 := by ring)
      (holeSourceGreenMassPolynomialConstant_nonneg L))
    have hconst : 0≤holeSourceGreenLogPolynomialConstant L :=
      holeSourceGreenLogPolynomialConstant_nonneg L
    have hconstmul := mul_le_mul_of_nonneg_left hXpow hconst
    have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have hterm : 6*Real.log (4+2*Real.pi*k)+2*(|Real.log k|+Real.log 2) ≤
        (24+(12*Real.pi+2)*(3*Real.exp L)+2+2*Real.log 2)*X^10 := by
      have hlogarg := mul_le_mul_of_nonneg_left hlogarg_upper (by norm_num : (0:ℝ)≤6)
      have hlogk := mul_le_mul_of_nonneg_left hlogk_abs (by norm_num : (0:ℝ)≤2)
      have hkpow := mul_le_mul_of_nonneg_left hkupper (by positivity : (0:ℝ)≤12*Real.pi+2)
      have hconstle := mul_le_mul_of_nonneg_left hXpow (by positivity : (0:ℝ)≤2+2*Real.log 2)
      dsimp [X] at hconstle
      nlinarith [hXpow,hlogarg,hlogk,hkpow,hconstle, hlog2]
    unfold G holeSourceGreenLogPolynomialConstant
    dsimp [X] at hmass0 hconstmul
    nlinarith [hmass0,hconstmul,hterm,hlog2]
  have hA : 0≤A := by dsimp [A]; positivity [holeResidualSharpCompactConstant_nonneg hα]
  have hW : 0≤W := by dsimp [W]; positivity [holeGlobalMetricResidualConstant_nonneg hα]
  have hm₀ : 0≤m₀ := by dsimp [m₀]; positivity
  have hm₁ : 0≤m₁ := by
    dsimp [m₁]
    exact div_nonneg hW (Real.log_pos (by norm_num)).le
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hrate : holeResidualCorrectionLogRateConstant α d t 1 ≤
      Q*(24*A+G*(m₀+m₁)+6*m₀+6*m₁) := by
    have hp₁ : 0≤Q*(18*A+G*m₀) := by positivity
    have hp₂ : 0≤Q*(6*A+G*m₁+6*m₀) := by positivity
    have hp₃ : 0≤Q*6*m₁ := by positivity
    change |Q*(18*A+G*m₀)|+|Q*(6*A+G*m₁+6*m₀)|+|Q*6*m₁| ≤ _
    rw [abs_of_nonneg hp₁,abs_of_nonneg hp₂,abs_of_nonneg hp₃]
    have heq : Q*(18*A+G*m₀)+Q*(6*A+G*m₁+6*m₀)+Q*6*m₁ =
        Q*(24*A+G*(m₀+m₁)+6*m₀+6*m₁) := by ring
    exact heq.le
  have hGplus : G+1≤(holeSourceGreenLogPolynomialConstant L+1)*X^10 := by
    have hc : 0≤holeSourceGreenLogPolynomialConstant L :=
      holeSourceGreenLogPolynomialConstant_nonneg L
    calc
      G+1≤holeSourceGreenLogPolynomialConstant L*X^10+1 := by
        simpa [add_comm] using add_le_add_right hGbound 1
      _≤holeSourceGreenLogPolynomialConstant L*X^10+X^10 := by
        have h := add_le_add_left hXpow
          (holeSourceGreenLogPolynomialConstant L*X^10)
        simpa [add_comm] using h
      _=(holeSourceGreenLogPolynomialConstant L+1)*X^10 := by ring
  have hRpoly : Q*(24*A+7*m₀+7*m₁)*(holeSourceGreenLogPolynomialConstant L+1) =
      holeResidualCorrectionRatePolynomialConstant α L := by
    unfold holeResidualCorrectionRatePolynomialConstant
    dsimp only [A,W,m₀,m₁,Q]
    ring_nf
  have hbase : 0≤Q*(24*A+7*m₀+7*m₁) := by positivity
  calc
    holeResidualCorrectionLogRateConstant α d t 1
        ≤ Q*(24*A+G*(m₀+m₁)+6*m₀+6*m₁) := hrate
    _ ≤ Q*(24*A+7*m₀+7*m₁)*(G+1) := by
      have hinner : 24*A+G*(m₀+m₁)+6*m₀+6*m₁ ≤
          (24*A+7*m₀+7*m₁)*(G+1) := by
        have h1 := mul_nonneg hGnonneg hA
        have h2 := mul_nonneg hGnonneg hm₀
        have h3 := mul_nonneg hGnonneg hm₁
        nlinarith
      calc
        _ = Q*(24*A+G*(m₀+m₁)+6*m₀+6*m₁) := by ring
        _ ≤ Q*((24*A+7*m₀+7*m₁)*(G+1)) := mul_le_mul_of_nonneg_left hinner hQ
        _ = _ := by ring
    _ ≤ Q*(24*A+7*m₀+7*m₁)*((holeSourceGreenLogPolynomialConstant L+1)*X^10) :=
      mul_le_mul_of_nonneg_left hGplus hbase
    _ = holeResidualCorrectionRatePolynomialConstant α L*X^10 := by
      rw [← hRpoly]
      ring
    _ = holeResidualCorrectionRatePolynomialConstant α L*(1/|d|)^10 := by dsimp [X]

/-- The source-patch coefficient has an explicit inverse-neck polynomial
bound. This is the coefficient that occurs in the actual native source patch
estimate, before multiplying by its cut-radius logarithmic factor. -/
theorem holeSourcePatchLogRateConstant_le_inverse_neck_pow
    {α : ℝ≥0} (hα : 0<(α : ℝ)) {δ L d t : ℝ}
    (hδ : 0<δ) (hδ1 : δ<1) (hd0 : FilledPole d) (hd : d≤1/2)
    (ht0 : filledDoublingA d≤t) (ht : t≤filledDoublingT d+L) :
    holeSourcePatchLogRateConstant α δ L d t 1 ≤
      (25*holeResidualCorrectionRatePolynomialConstant α L+
        65*filledCorrectionPolynomialConstant α δ L*
          holeResidualSharpCompactConstant α)*(1/|d|)^41 := by
  have hres := holeResidualCorrectionLogRateConstant_le_inverse_neck_pow
    hα hd0 hd ht0 ht
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hF := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have h10 : (1/|d|)^10≤(1/|d|)^41 := by
    have hX : 1≤1/|d| := by
      simpa [one_div] using hd0.one_le_inv' hd
    have hpow : 1≤(1/|d|)^31 := one_le_pow₀ hX
    calc
      (1/|d|)^10=(1/|d|)^10*1 := by ring
      _≤(1/|d|)^10*(1/|d|)^31 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _=(1/|d|)^41 := by rw [← pow_add]
  unfold holeSourcePatchLogRateConstant
  have h1 := mul_le_mul_of_nonneg_left hres (by norm_num : (0:ℝ)≤25)
  have h2 : |65*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)*
      holeResidualSharpCompactConstant α| =
      (65*filledCorrectionPolynomialConstant α δ L*
        holeResidualSharpCompactConstant α)*(1/|d|)^41 := by
    rw [abs_of_nonneg]
    · ring
    · positivity
  have h3 : 25*holeResidualCorrectionRatePolynomialConstant α L*(1/|d|)^10 ≤
      25*holeResidualCorrectionRatePolynomialConstant α L*(1/|d|)^41 :=
    mul_le_mul_of_nonneg_left h10
      (by positivity [holeResidualCorrectionRatePolynomialConstant_nonneg hα L])
  simp only [mul_one]
  rw [h2]
  nlinarith [h1,h3]


end Steklov.Realization.Analytic
