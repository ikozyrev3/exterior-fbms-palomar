module

public import SteklovLean.Realization.Finite.ArticleFullBridgeRadialProjection
public import SteklovLean.Realization.Finite.ArticlePregluingHalfBridgeRadialMonotonicity
public import SteklovLean.Realization.Finite.BridgeForceEdge

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1800000

def rawPoint (half : Bool) (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :=
  if half then articleHalfBridgeRaw a k B σ φ else articleFullBridgeMap a k B (σ,φ)

def rawRadius (half : Bool) (a k σ φ : ℝ) :=
  if half then articleHalfBridgeRawHorizontalRadius a k σ φ
  else articleFullBridgeRadialCoefficient a k σ φ

theorem raw_horizontal (half : Bool) (a k : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    let X := rawPoint half a k B σ φ
    X 0 = rawRadius half a k σ φ * Real.cos φ ∧
    X 1 = rawRadius half a k σ φ * Real.sin φ := by
  cases half
  · simpa [rawPoint,rawRadius] using articleFullBridgeMap_horizontal_coordinates a k σ B φ
  · simp only [rawPoint,rawRadius,ite_true,articleHalfBridgeRaw_coord0,
      articleHalfBridgeRaw_coord1,articleHalfBridgeRawHorizontalRadius]
    constructor <;> ring

theorem raw_radius_error (half : Bool) (a k σ φ : ℝ)
    (hφ : half = true → |φ| ≤ Real.pi/2) :
    |rawRadius half a k σ φ - a*Real.cosh σ| ≤ a^2*(10+|k|/4) := by
  cases half
  · simp only [rawRadius,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_mul,abs_of_pos (Real.cosh_pos σ),
      abs_of_nonneg (sq_nonneg a),abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    apply (div_le_self (by positivity) (Real.one_le_cosh σ)).trans
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one σ).le).trans
    nlinarith [sq_nonneg a]
  · exact articleHalfBridgeRawHorizontalRadius_tail_deviation_abs_le a k σ φ (hφ rfl)

theorem forced_horizontal (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ)
    (B : ℝ → ℝ → ℝ) (σ φ : ℝ) :
    let X := rawPoint half a k B σ φ + forceVector χ a b c σ φ
    let r := rawRadius half a k σ φ - forceHeight χ a b c σ φ / Real.cosh σ
    X 0 = r*Real.cos φ ∧ X 1 = r*Real.sin φ := by
  obtain ⟨h0,h1⟩ := raw_horizontal half a k B σ φ
  simp only [PiLp.add_apply,h0,h1,forceVector,PiLp.smul_apply,smul_eq_mul,
    articleBridgeNormal_coord0,articleBridgeNormal_coord1,Real.Angle.cos_coe,Real.Angle.sin_coe]
  constructor <;> ring


end SteklovLean.Realization.Finite.BridgeScale


