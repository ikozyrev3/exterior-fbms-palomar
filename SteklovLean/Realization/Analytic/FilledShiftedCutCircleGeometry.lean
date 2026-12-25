module

public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! Exact circle inclusion after translating a boundary-centre chart.
The physical coordinate scale k stays fixed; it is not recomputed at
the translated centre. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7f09e994_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filled_shifted_cut_circle_strict_interior (d : ℝ) {k R ℓ : ℝ}
    (hk : 0<k) (hR : 0≤R) (hℓ : R/k<ℓ) (θ0 : ℝ) (θ : AddCircle (2*Real.pi)) :
    filledDoublingA d<(filledDoublingCentreCover k (filledDoublingA d+ℓ,θ0)
      (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1 := by
  have hc : -1≤circleCosine (2*Real.pi) 1 θ := (abs_le.mp (abs_circleCosine_le_one (2*Real.pi) 1 θ)).1
  have he : -(R/k)≤R*circleCosine (2*Real.pi) 1 θ/k := by
    calc
      _ = (R/k)*(-1) := by ring
      _ ≤ (R/k)*circleCosine (2*Real.pi) 1 θ := mul_le_mul_of_nonneg_left hc (div_nonneg hR hk.le)
      _ = _ := by ring
  change filledDoublingA d<filledDoublingA d+ℓ+R*1*circleCosine (2*Real.pi) 1 θ/k
  rw [mul_one]
  linarith only [he,hℓ]


/-- A full receiver circle stays strictly inside the physical end whenever
its centre is farther from the boundary than its physical radius. -/
theorem filled_receiving_circle_strict_interior_of_centre_gap (d : ℝ)
    {k S t : ℝ} (hk : 0<k) (hS : 0≤S) (hgap : S/k<t-filledDoublingA d)
    (θ0 : ℝ) (θ : AddCircle (2*Real.pi)) :
    filledDoublingA d <
      (filledPhysicalRadialCurve k (t,θ0) θ S).1 := by
  have hcos : -1≤circleCosine (2*Real.pi) 1 θ :=
    (abs_le.mp (abs_circleCosine_le_one (2*Real.pi) 1 θ)).1
  have hrad : -S≤S*circleCosine (2*Real.pi) 1 θ := by
    calc
      -S=S*(-1) := by ring
      _≤S*circleCosine (2*Real.pi) 1 θ := mul_le_mul_of_nonneg_left hcos hS
  have hrad' : -(S/k)≤(S*circleCosine (2*Real.pi) 1 θ)/k := by
    calc
      -(S/k)=(-S)/k := by ring
      _≤(S*circleCosine (2*Real.pi) 1 θ)/k := div_le_div_of_nonneg_right hrad hk.le
  change filledDoublingA d<t+(S*1*circleCosine (2*Real.pi) 1 θ)/k
  rw [mul_one]
  linarith


/-- The article's doubling full centres have height `T+x_i`, with
`T=A(d)+10 log(1/|d|)`. A unit local neighbourhood `x_i≥-1` keeps them at
least four longitudinal units above the boundary, uniformly for `d≤1/2`. -/
theorem filled_doubling_full_centre_height_lower_of_local_shift
    {d x : ℝ} (hd0 : FilledPole d) (hd : d≤1/2) (hx : -1≤x) :
    4≤filledDoublingT d+x-filledDoublingA d := by
  have hrecip : 2≤1/|d| := by
    rw [le_div_iff₀ hd0.abs_pos]
    linarith [hd0.abs_le_half hd]
  have hlog : Real.log 2≤Real.log (1/d) :=
    (Real.log_le_log (by norm_num) hrecip).trans_eq (log_one_div_abs d)
  have hlogHalf : (1/2 : ℝ)≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1/2 : ℝ)) (by norm_num)
    have hinv : Real.log (1/2 : ℝ)=-Real.log 2 := by
      rw [show (1/2 : ℝ)=(2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hinv] at h
    linarith
  dsimp [filledDoublingT]
  nlinarith


theorem filled_shift_three_cut_circle_strict_interior (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hklo : 1/2≤k) (hR : 0≤R) (hR1 : R≤1)
    (θ0 : ℝ) (θ : AddCircle (2*Real.pi)) :
    filledDoublingA d<(filledDoublingCentreCover k (filledDoublingA d+3,θ0)
      (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1 := by
  have he : R/k≤2 := (div_le_iff₀ hk).mpr (by linarith)
  exact filled_shifted_cut_circle_strict_interior d hk hR (by linarith : R/k<3) θ0 θ


end Steklov.Realization.Analytic
