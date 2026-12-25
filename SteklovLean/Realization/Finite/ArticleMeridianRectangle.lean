module

public import SteklovLean.Realization.Finite.ArticleMeridianBand
public import SteklovLean.Realization.Finite.ArticleShiftedSectors

@[expose] public section

/-! Compatible real lifts along the four sides of each boundary cycle. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open ForceBallField
open scoped unitInterval

variable {b : ℕ} [NeZero b] {U : Type} [Fintype U] {c τ d r κ : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)}
variable (a : collarAtlas A τ d r) (w : HalfCylinder (Real.artanh c) → ℝ)

def halfLift (i : Fin 2) (j : ZMod b) (φ : ↥coreAngles) :=
  w (halfSource a i j φ) - rimPhase j (halfSource a i j φ)

def rectangleLift (j : ZMod b) (p : coreRectangle) :=
  (1 - p.1.val) * halfLift a w 0 j p.2 + p.1.val * halfLift a w 1 j p.2

def rectangleAngle (j : ZMod b) (p : coreRectangle) : Real.Angle :=
  (rectangleLift a w j p : Real.Angle) - (regularPolygonPhase b j : Real.Angle)

def gapLift (j : ZMod b) (x : ℝ) :=
  w (boundaryCylinderPoint c (polygonRay j x)) - x

theorem rectangleLift_continuous (hp : smallRimPhase A τ) (ht : 0 < τ)
    (hn : 1/4 ≤ neckScale c) (hs : fullShellControl A τ d κ) (k : U)
    (hw : ContinuousOn w {q | (q.1 : ℝ) < (A.fullPole k).val.1}) (j : ZMod b) :
    Continuous (rectangleLift a w j) := by
  have h (i) : Continuous (halfLift a w i j) :=
    (hw.comp_continuous (halfSource_continuous a ht i j)
      (halfSource_below a ht hn hs k i j)).sub (hp.continuous a ht hn i j)
  exact ((continuous_const.sub continuous_fst.subtype_val).mul ((h 0).comp continuous_snd)).add
    (continuous_fst.subtype_val.mul ((h 1).comp continuous_snd))

omit [Fintype U] in
theorem gapLift_continuous (k : U)
    (hw : ContinuousOn w {q | (q.1 : ℝ) < (A.fullPole k).val.1}) (j : ZMod b) :
    Continuous (gapLift w j) := by
  have h : Continuous (fun x => boundaryCylinderPoint c (polygonRay j x)) :=
    continuous_const.prodMk (by unfold polygonRay; fun_prop)
  exact (hw.comp_continuous h (fun _ => (A.fullPole k).property)).sub continuous_id

theorem rectangleLift_end (i : Fin 2) (j : ZMod b) (φ : ↥coreAngles) :
    rectangleLift a w j ((if i = 0 then 0 else 1),φ) = halfLift a w i j φ := by
  fin_cases i <;> simp [rectangleLift]

theorem rectangleAngle_end (i : Fin 2) (j : ZMod b) (φ : ↥coreAngles) :
    rectangleAngle a w j ((if i = 0 then 0 else 1),φ) =
      (w (halfSource a i j φ) : Real.Angle) - nativeAngle (halfSource a i j φ) := by
  rw [rectangleAngle,rectangleLift_end,halfLift,Real.Angle.coe_sub,rimPhase,Real.Angle.coe_toReal]
  abel

theorem gapLift_angle (j : ZMod b) (x : ℝ) :
    (gapLift w j x : Real.Angle) - (regularPolygonPhase b j : Real.Angle) =
      (w (boundaryCylinderPoint c (polygonRay j x)) : Real.Angle) - polygonRay j x := by
  have e : polygonRay j x = (regularPolygonPhase b j : Real.Angle) + (x : Real.Angle) := by
    unfold polygonRay
    rw [← regularPolygonPhase_coe]
    rfl
  rw [gapLift,Real.Angle.coe_sub,e]
  abel

theorem rectangleAngle_next (j : ZMod b) (p : coreRectangle) :
    ((rectangleLift a w (j+1) p - polygonStep b : ℝ) : Real.Angle) -
      (regularPolygonPhase b j : Real.Angle) = rectangleAngle a w (j+1) p := by
  have e : (regularPolygonPhase b (j+1) : Real.Angle) =
      (regularPolygonPhase b j : Real.Angle) + (polygonStep b : Real.Angle) := by
    change (regularPolygonPhase b (j+1) : AddCircle (2*Real.pi)) =
      (regularPolygonPhase b j : AddCircle (2*Real.pi)) + _
    rw [regularPolygonPhase_coe,regularPolygonPhase_coe,map_add,polygon_step_one]
    rfl
  rw [rectangleAngle,e,Real.Angle.coe_sub]
  abel

theorem shiftedCuts.phase_bounds {s t : ZMod b → ℝ} (h : shiftedCuts s t) (j : ZMod b) :
    |s j| < Real.pi ∧ |t j| < Real.pi := by
  have h₀ : polygonStep b ≤ 2 * Real.pi := div_le_self Real.two_pi_pos.le
    (by exact_mod_cast (NeZero.one_le : 1 ≤ b))
  obtain ⟨u,v,z⟩ := h j
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem gapLift_corners {s t : ZMod b → ℝ} (hs : shiftedCuts s t) (i : Fin 2)
    (j : ZMod b)
    (h₁ : halfSource a i j (sideAngle true) = boundaryCylinderPoint c (polygonRay j (t j)))
    (h₂ : halfSource a i (j+1) (sideAngle false) =
      boundaryCylinderPoint c (polygonRay j (polygonStep b + s (j+1)))) :
    gapLift w j (t j) = halfLift a w i j (sideAngle true) ∧
    gapLift w j (polygonStep b + s (j+1)) =
      halfLift a w i (j+1) (sideAngle false) - polygonStep b := by
  constructor
  · rw [halfLift,h₁,rimPhase_ray _ (hs.phase_bounds j).2,gapLift]
  rw [halfLift,h₂,gapLift,← polygonRay_next,rimPhase_ray _ (hs.phase_bounds (j+1)).1]
  ring

end SteklovLean.Realization.Finite.BridgeScale
