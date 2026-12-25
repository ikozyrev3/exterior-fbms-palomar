module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.HuberOssermanBridge

@[expose] public section

/-! Explicit topological compactification coordinate for the WHOLE article
source, retaining its original boundary. This is a homeomorphism to a closed
disk minus its centre; conformal and genus identifications are separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Manifold
open scoped Manifold Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open HuberOssermanBridge

abbrev ClosedPunctureDisk (T : ℝ) := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ Real.exp (-T)}

def closedCylinderPuncture (T : ℝ) (p : HalfCylinder T) : ClosedPunctureDisk T :=
  ⟨cylinderPunctureCoordCircle p.1 p.2, cylinderPunctureCoordCircle_ne_zero p.1 p.2, by
    rw [norm_cylinderPunctureCoordCircle]
    exact Real.exp_le_exp.mpr (neg_le_neg p.1.2)⟩

def closedCylinderPunctureInv (T : ℝ) (z : ClosedPunctureDisk T) : HalfCylinder T :=
  (⟨-Real.log ‖(z : ℂ)‖, by
    have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2.1
    have hl := (Real.log_le_iff_le_exp hn).mpr z.2.2
    change T ≤ -Real.log ‖(z : ℂ)‖
    linarith⟩, (-Complex.arg (z : ℂ) : AddCircle (2 * Real.pi)))

theorem closedCylinderPuncture_injective (T : ℝ) : Function.Injective (closedCylinderPuncture T) := by
  intro p q hpq
  have heq : cylinderPunctureCoordCircle (p.1 : ℝ) p.2 =
      cylinderPunctureCoordCircle (q.1 : ℝ) q.2 := congrArg Subtype.val hpq
  have he : ((p.1 : ℝ), p.2) = ((q.1 : ℝ), q.2) :=
    injective_cylinderPunctureCoordCircleUncurried heq
  have h1 : p.1 = q.1 := Subtype.ext
    (congrArg (fun r : ℝ × AddCircle (2 * Real.pi) => r.1) he)
  have h2 : p.2 = q.2 := congrArg (fun r : ℝ × AddCircle (2 * Real.pi) => r.2) he
  exact Prod.ext h1 h2

theorem closedCylinderPunctureInv_right (T : ℝ) (z : ClosedPunctureDisk T) :
    closedCylinderPuncture T (closedCylinderPunctureInv T z) = z := by
  apply Subtype.ext
  change cylinderPunctureCoordCircle (-Real.log ‖(z : ℂ)‖)
    ((-Complex.arg (z : ℂ) : ℝ) : AddCircle (2 * Real.pi)) = (z : ℂ)
  rw [cylinderPunctureCoordCircle_coe]
  exact cylinderPunctureCoord_eq_of_nonzero z.2.1

theorem closedCylinderPuncture_continuous (T : ℝ) : Continuous (closedCylinderPuncture T) := by
  apply Continuous.subtype_mk
  have hb : Continuous (fun p : HalfCylinder T => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact continuous_cylinderPunctureCoordCircleUncurried.comp hb


end SteklovLean.Realization.Finite


