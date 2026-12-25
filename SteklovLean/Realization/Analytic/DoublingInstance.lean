module

public import SteklovLean.Realization.Analytic.GenusZeroInstance
public import SteklovLean.Realization.Finite.DoublingResidualNormalization
public import SteklovLean.Realization.Finite.NativeResidualFamily

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The doubling with `γ, b ≥ 1`, without interfaces.** The balanced data of thm:finitedoubling, which are constructed in the modules `Realization.Finite`, instantiate the interfaces of
lem:sheet, prop:matrixdouble and thm:reference. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
open SteklovLean.Realization.Finite (FiniteDoublingCoordinates doublingVarsigma doublingOffset doublingAngle doublingBoundaryAngle
  doublingFullWeight doublingBoundaryWeight finiteDoublingWaistScale regularPolygonDoublingCoordinates regularPolygonPhase
  realizationCriticalParameter polygonDoublingInputChart polygonDoublingForceVariation doublingSourceGamma)
local instance localInstance_9ed31fd4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {γ b : ℕ}

/-- The index `i < n` as a residue. -/
def residue (n : ℕ) (i : Fin n) : ZMod n := (i.val : ZMod n)

theorem residue_val {n : ℕ} (i : Fin n) : (residue n i).val = i.val := ZMod.val_natCast_of_lt i.isLt

theorem phase_residue {n : ℕ} [NeZero n] (i : Fin n) : ((regularPolygonPhase n (residue n i) : ℝ) : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle n i := by
  unfold regularPolygonPhase
  rw [residue_val]
  rfl

theorem sourceGamma_eq (γ b : ℕ) : doublingSourceGamma γ b = doublingModelGamma γ b := by
  unfold doublingSourceGamma doublingModelGamma
  rw [criticalParameter_zero_eq]

/-- What is used of a path of finite doubling data: convergence to the regular configuration, and the rates of the offsets and of the waist. -/
structure IsDoublingPath [NeZero γ] [NeZero b] (D : ℝ) (y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)) : Prop where
  pos : 0 < D
  lim : Tendsto y (𝓝[>] 0) (𝓝 (regularPolygonDoublingCoordinates γ b))
  waist : ∀ᶠ d : ℝ in 𝓝[>] 0, |Real.log (finiteDoublingWaistScale (doublingVarsigma (y d)) d) + doublingSourceGamma γ b / d| ≤ D * Real.log (1 / d)
  offset : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i, |doublingOffset (y d) i| ≤ D * (d * Real.log (1 / d))


section
variable [NeZero γ] [NeZero b] {D : ℝ} {y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)}

/-- The offset of the path, replaced by zero where it is not small against the height. This does not happen for small `d`
(`eventually_pathShift`). -/
def pathShift (y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)) (d : ℝ) (i : Fin γ) : ℝ :=
  if |doublingOffset (y d) (residue γ i)| < 10 * Real.log (1 / d) then doublingOffset (y d) (residue γ i) else 0

omit [NeZero γ] [NeZero b] in
theorem abs_pathShift_le (d : ℝ) (i : Fin γ) : |pathShift y d i| ≤ |doublingOffset (y d) (residue γ i)| := by
  unfold pathShift
  split_ifs
  · exact le_rfl
  · simp


/-- The heights and the waist of thm:finitedoubling. -/
def pathOffsets (h : IsDoublingPath D y) : ExactDoublingCentreOffsets (Fin γ) where
  shift := pathShift y
  waistScale := fun d => finiteDoublingWaistScale (doublingVarsigma (y d)) d
  coupling := doublingModelGamma γ b
  coupling_pos := doublingModelGamma_pos (NeZero.one_le) (NeZero.one_le)
  C := D
  C_pos := h.pos
  shift_bound := h.offset.mono fun d hd i => (abs_pathShift_le d i).trans (hd _)
  waistScale_pos := .of_forall fun _ => SteklovLean.Realization.Finite.finiteDoublingWaistScale_pos _ _
  waistScale_log_bound := by
    rw [← sourceGamma_eq]
    exact h.waist

theorem pathOffsets_height (h : IsDoublingPath D y) (d : ℝ) (hd0 : 0 < d) (hd : d ≤ 1 / 2) (i : Fin γ) :
    filledDoublingA d < articleDoublingFullCentreHeight (pathOffsets h) d i := by
  have hl : 0 < Real.log (1 / d) := Real.log_pos ((one_lt_div hd0).mpr (by linarith))
  have h1 : -(10 * Real.log (1 / d)) < pathShift y d i := by
    unfold pathShift
    split_ifs with hc
    · exact (abs_lt.mp hc).1
    · linarith
  change filledDoublingA d < filledDoublingA d + 10 * Real.log (1 / d) + pathShift y d i
  linarith

/-- The angles of the full centres. -/
def pathFullAngles (h : IsDoublingPath D y) : ExactDoublingFullCentreAngles γ where
  gamma_pos := NeZero.pos γ
  angle := fun d i => ((doublingAngle (y d) (residue γ i) : ℝ) : AddCircle (2 * Real.pi))
  angle_tendsto := fun i => by
    rw [← phase_residue]
    have hc : Continuous fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => ((doublingAngle z (residue γ i) : ℝ) : AddCircle (2 * Real.pi)) := by
      unfold doublingAngle
      exact (AddCircle.continuous_mk' _).comp (by fun_prop)
    exact (hc.tendsto _).comp h.lim

/-- The angles of the half centres. -/
def pathHalfAngles (h : IsDoublingPath D y) : ExactDoublingHalfCentreAngles b where
  b_pos := NeZero.pos b
  angle := fun d i => ((doublingBoundaryAngle (y d) (residue b i) : ℝ) : AddCircle (2 * Real.pi))
  angle_tendsto := fun i => by
    rw [← phase_residue]
    have hc : Continuous fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => ((doublingBoundaryAngle z (residue b i) : ℝ) : AddCircle (2 * Real.pi)) := by
      unfold doublingBoundaryAngle
      exact (AddCircle.continuous_mk' _).comp (by fun_prop)
    exact (hc.tendsto _).comp h.lim

/-- The waists `τ ω_i` and `τ κ_j`. -/
def pathWaists (h : IsDoublingPath D y) : ExactDoublingBridgeWaists (Fin γ ⊕ Fin b) where
  kind := Sum.elim (fun _ => .full) fun _ => .half
  ratio := fun d => Sum.elim (fun i => doublingFullWeight (y d) (residue γ i)) fun j => doublingBoundaryWeight (y d) (residue b j)
  ratio_tendsto := by
    rintro (i | j)
    · have hc : Continuous fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => doublingFullWeight z (residue γ i) := by
        unfold doublingFullWeight
        fun_prop
      exact (hc.tendsto _).comp h.lim
    · have hc : Continuous fun z : FiniteDoublingCoordinates (ZMod γ) (ZMod b) => doublingBoundaryWeight z (residue b j) := by
        unfold doublingBoundaryWeight
        fun_prop
      have he : exactDoublingWaistRatioLimit .half = realizationCriticalParameter 0 := by
        unfold exactDoublingWaistRatioLimit realizationCriticalParameter
        rw [sub_zero]
      change Tendsto _ _ (𝓝 (exactDoublingWaistRatioLimit .half))
      rw [he]
      exact (hc.tendsto _).comp h.lim

/-- The pole fields of the full centres. -/
def pathFullPoles (h : IsDoublingPath D y) : ExactDoublingFullPoleFieldFamily γ := fullPoleFieldFamily (pathOffsets h) (pathFullAngles h) (pathOffsets_height h)

/-- The poles of the half centres. -/
def pathHalfPoles (h : IsDoublingPath D y) : ExactDoublingHalfBoundaryPoleRegularMatrix b := halfPolesOfAngles (pathHalfAngles h)

variable {α : ℝ≥0}


end


end Steklov.Realization.Analytic
