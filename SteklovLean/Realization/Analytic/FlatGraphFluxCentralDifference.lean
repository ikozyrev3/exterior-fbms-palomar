module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! A pointwise full-centre calculation for the graph flux current in (8.1).
The scalar inputs are the squared graph-gradient size and its projections
against the Killing field and cut normal. The base gradient is zero and the
vertical Killing component vanishes, as at a full centre. -/
noncomputable section
namespace Steklov.Realization.Analytic

/-- The full-centre graph-current density paired with the cut normal. -/
def fullCentreGraphFluxDensity (r kn pk pn : ℝ) : ℝ :=
  Real.sqrt (1+r)*kn - pk*pn/Real.sqrt (1+r)

/-- The central difference of the two opposite graph currents about the flat
base current. Since the graph current is even in its gradient, this is twice
the current increment for either sign. -/
def fullCentreGraphFluxCentralDifference (r kn pk pn : ℝ) : ℝ :=
  2*(fullCentreGraphFluxDensity r kn pk pn-kn)

/-- The quadratic flux term in the article's full-centre expansion. -/
def fullCentreGraphFluxQuadraticTerm (r kn pk pn : ℝ) : ℝ :=
  r*kn-2*pk*pn

theorem fullCentreGraphFluxCentralDifference_sub_quadratic_eq
    (r kn pk pn : ℝ) :
    fullCentreGraphFluxCentralDifference r kn pk pn-
      fullCentreGraphFluxQuadraticTerm r kn pk pn =
        (2*(Real.sqrt (1+r)-1)-r)*kn+
          2*(pk*pn)*(1-(Real.sqrt (1+r))⁻¹) := by
  unfold fullCentreGraphFluxCentralDifference fullCentreGraphFluxQuadraticTerm
    fullCentreGraphFluxDensity
  ring

theorem fullCentreGraphFluxCentralDifference_error_le
    {r kn pk pn : ℝ} (hr : 0≤r)
    (hkn : |kn|≤1) (hpk : |pk|≤Real.sqrt r) (hpn : |pn|≤Real.sqrt r) :
    |fullCentreGraphFluxCentralDifference r kn pk pn-
      fullCentreGraphFluxQuadraticTerm r kn pk pn| ≤ 2*r^2 := by
  let w := Real.sqrt (1+r)
  have hw2 : w^2=1+r := by
    dsimp [w]
    rw [Real.sq_sqrt]
    positivity
  have hw1 : 1≤w := by
    have hle := Real.sqrt_le_sqrt (show 1≤1+r by linarith)
    simpa [w] using hle
  have hwpos : 0<w := lt_of_lt_of_le zero_lt_one hw1
  have hwm0 : 0≤w-1 := by linarith
  have hprod : (w-1)*(w+1)=r := by nlinarith [hw2]
  have htwo : 2≤w+1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left htwo hwm0
  have hwmle : w-1≤r/2 := by nlinarith [hprod, hmul]
  have hcoeff : 2*(w-1)-r=-(w-1)^2 := by nlinarith [hprod]
  have hcoeff_bound : |2*(w-1)-r|≤r^2/4 := by
    rw [hcoeff, abs_neg, abs_of_nonneg (sq_nonneg (w-1))]
    have hhalf : 0≤r/2 := by positivity
    have hmul' := mul_nonneg (sub_nonneg.mpr hwmle) (add_nonneg hwm0 hhalf)
    nlinarith [hmul']
  have hinv_nonneg : 0≤w⁻¹ := inv_nonneg.mpr hwpos.le
  have hinv_le_one : w⁻¹≤1 := by
    calc
      w⁻¹ = w⁻¹*1 := by ring
      _ ≤ w⁻¹*w := mul_le_mul_of_nonneg_left hw1 hinv_nonneg
      _ = 1 := by field_simp [ne_of_gt hwpos]
  have hsmall_nonneg : 0≤1-w⁻¹ := by linarith
  have hfactor : 1-w⁻¹=(w-1)*w⁻¹ := by
    field_simp [ne_of_gt hwpos]
  have hsmall_le : 1-w⁻¹≤r/2 := by
    calc
      1-w⁻¹ = (w-1)*w⁻¹ := hfactor
      _ ≤ (w-1)*1 := mul_le_mul_of_nonneg_left hinv_le_one hwm0
      _ = w-1 := by ring
      _ ≤ r/2 := hwmle
  have hsmall_abs : |1-w⁻¹|≤r/2 := by
    rw [abs_of_nonneg hsmall_nonneg]
    exact hsmall_le
  have hpair : |pk*pn|≤r := by
    calc
      |pk*pn| = |pk| * |pn| := abs_mul _ _
      _ ≤ Real.sqrt r * Real.sqrt r := mul_le_mul hpk hpn (abs_nonneg pn) (Real.sqrt_nonneg r)
      _ = r := by calc
        Real.sqrt r * Real.sqrt r = (Real.sqrt r)^2 := by ring
        _ = r := Real.sq_sqrt hr
  have hfirst : |(2*(w-1)-r)*kn|≤r^2/4 := by
    calc
      |(2*(w-1)-r)*kn| = |2*(w-1)-r| * |kn| := abs_mul _ _
      _ ≤ (r^2/4)*|kn| := mul_le_mul_of_nonneg_right hcoeff_bound (abs_nonneg kn)
      _ ≤ (r^2/4)*1 := mul_le_mul_of_nonneg_left hkn (by positivity)
      _=r^2/4 := by ring
  have hsecond : |2*(pk*pn)*(1-w⁻¹)|≤r^2 := by
    have hprod' : |pk*pn| * |1-w⁻¹| ≤ r*(r/2) :=
      mul_le_mul hpair hsmall_abs (abs_nonneg (1-w⁻¹)) (by positivity)
    calc
      |2*(pk*pn)*(1-w⁻¹)| = 2*(|pk*pn| * |1-w⁻¹|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
        ring
      _≤2*(r*(r/2)) := mul_le_mul_of_nonneg_left hprod' (by norm_num)
      _=r^2 := by ring
  rw [fullCentreGraphFluxCentralDifference_sub_quadratic_eq]
  calc
    |(2*(Real.sqrt (1+r)-1)-r)*kn+
        2*(pk*pn)*(1-(Real.sqrt (1+r))⁻¹)|
        ≤ |(2*(w-1)-r)*kn|+|2*(pk*pn)*(1-w⁻¹)| := by
          exact abs_add_le _ _
    _≤r^2/4+r^2 := add_le_add hfirst hsecond
    _≤2*r^2 := by nlinarith [sq_nonneg r]

/-- The projection hypotheses in the scalar estimate follow from unit cut
normal and unit horizontal Killing vectors in any real inner-product space. -/
theorem fullCentreGraphFluxCentralDifference_error_of_unit_vectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p k n : E) (hk : ‖k‖≤1) (hn : ‖n‖≤1) :
    abs (fullCentreGraphFluxCentralDifference (‖p‖^2)
        (inner ℝ k n) (inner ℝ p k) (inner ℝ p n) -
      fullCentreGraphFluxQuadraticTerm (‖p‖^2)
        (inner ℝ k n) (inner ℝ p k) (inner ℝ p n)) ≤ 2*(‖p‖^2)^2 := by
  have hr : 0≤‖p‖^2 := sq_nonneg ‖p‖
  have hkn : |inner ℝ k n|≤1 := by
    calc
      |inner ℝ k n|≤‖k‖*‖n‖ := abs_real_inner_le_norm k n
      _≤1*1 := mul_le_mul hk hn (norm_nonneg n) (by norm_num)
      _=1 := by norm_num
  have hp_norm : Real.sqrt (‖p‖^2)=‖p‖ := by
    exact Real.sqrt_sq (norm_nonneg p)
  have hpk : |inner ℝ p k|≤Real.sqrt (‖p‖^2) := by
    calc
      |inner ℝ p k|≤‖p‖*‖k‖ := abs_real_inner_le_norm p k
      _≤‖p‖*1 := mul_le_mul_of_nonneg_left hk (norm_nonneg p)
      _=‖p‖ := by ring
      _=Real.sqrt (‖p‖^2) := hp_norm.symm
  have hpn : |inner ℝ p n|≤Real.sqrt (‖p‖^2) := by
    calc
      |inner ℝ p n|≤‖p‖*‖n‖ := abs_real_inner_le_norm p n
      _≤‖p‖*1 := mul_le_mul_of_nonneg_left hn (norm_nonneg p)
      _=‖p‖ := by ring
      _=Real.sqrt (‖p‖^2) := hp_norm.symm
  exact fullCentreGraphFluxCentralDifference_error_le hr hkn hpk hpn


end Steklov.Realization.Analytic
