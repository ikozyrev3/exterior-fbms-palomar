module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.ArticleCollarCoverage
public import SteklovLean.Realization.Finite.ArticleRimHeight

@[expose] public section

/-! **lem:continuity: the sheets in the chart of a boundary mark.** The point of height `h` over the base point `(artanh c + w₁, θ + w₂)`, read in the half space chart at the mark `θ`, is a function
`rimChart` of `θ`, `w` and `h`. It has six derivatives for small `w`, `h`, uniformly in the angle and in `d`, and its horizontal part is a small perturbation of `c w`. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph (normalPhase endpoint)
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The point in the half space chart of the mark; the argument is `(mark, (w, h))`. -/
def rimChart (z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ) : ExteriorAmbient :=
  sphereChartInverse (articleAnnulusInverseFrameLinear z.1.1.1 z.1.1.2 0 (endpoint (collarPhase z, z.2.2)))

/-- The horizontal coordinates and the height in the chart. -/
def rimPlane (c θ : ℝ) (b : (ℝ × ℝ) × ℝ) : ℝ × ℝ := ((rimChart (edgeMark c θ, b)).ofLp 0, (rimChart (edgeMark c θ, b)).ofLp 1)

def rimVert (c θ : ℝ) (b : (ℝ × ℝ) × ℝ) : ℝ := (rimChart (edgeMark c θ, b)).ofLp 2

theorem rimPlane_eq (c θ : ℝ) (b : (ℝ × ℝ) × ℝ) : rimPlane c θ b = (collarChart (edgeMark c θ, b)).1 := rfl

theorem rimChart_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) : ContDiffAt ℝ ∞ rimChart (edgeMark c θ, 0) := by
  let x := (edgeMark c θ, (0 : (ℝ × ℝ) × ℝ))
  let A := fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => endpoint (collarPhase z, z.2.2)
  have hx : collarPhase x = normalPhase c (Real.artanh c, θ) := by simp [collarPhase, x, edgeMark]
  have hA : ContDiffAt ℝ ∞ A x := by
    have he : ContDiffAt ℝ ∞ endpoint (collarPhase x, x.2.2) := by
      rw [hx]; exact (boundary_endpoint hc hc1 θ).1
    exact he.comp x ((collarPhase_smooth hc hc1 θ).prodMk (by fun_prop : ContDiffAt ℝ ∞ (fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => z.2.2) x))
  have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hc hc1).comp x (show ContDiffAt ℝ ∞ (fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => z.1.1.1) x by fun_prop)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp x ((show ContDiffAt ℝ ∞ (fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => -z.1.1.2) x by fun_prop).prodMk hA)
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp x ((hm.prodMk (show ContDiffAt ℝ ∞ (fun _ : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => (0 : ℝ)) x by fun_prop)).prodMk hR)
  let W := fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => articleAnnulusInverseFrameLinear z.1.1.1 z.1.1.2 0 (A z)
  have hW : ContDiffAt ℝ ∞ W x := by
    simp only [W, articleAnnulusInverseFrameLinear_apply, articleAnnulusHalfCenterFrame_inverse_apply]
    exact hQ
  have he : W x = sphereChartXAxis := by
    unfold W A
    rw [hx]
    change articleAnnulusInverseFrameLinear c θ 0 (endpoint (_, 0)) = _
    rw [(boundary_endpoint hc hc1 θ).2.1, articleAnnulusInverseFrameLinear_apply]
    exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  have ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := fun e => by
    have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
    norm_num [sphereChartXAxis] at h
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (W x) := by
    rw [he]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ ne).of_le (by simp)
  exact hi.comp x hW

/-- The chart depends on the mark modulo `2 π`. -/
theorem rimChart_shift (z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ) {s : ℝ} (hs : (s : Real.Angle) = 0) : rimChart (((z.1.1.1, z.1.1.2 + s), (z.1.2.1, z.1.2.2 + s)), z.2) = rimChart z := by
  have e1 : ((z.1.1.2 + s : ℝ) : Real.Angle) = z.1.1.2 := by rw [Real.Angle.coe_add, hs, add_zero]
  have e2 (x : ℝ) : Real.cos (x + s) = Real.cos x ∧ Real.sin (x + s) = Real.sin x := by
    have : ((x + s : ℝ) : Real.Angle) = x := by rw [Real.Angle.coe_add, hs, add_zero]
    exact ⟨by rw [← Real.Angle.cos_coe, this, Real.Angle.cos_coe], by rw [← Real.Angle.sin_coe, this, Real.Angle.sin_coe]⟩
  have e3 : collarPhase (((z.1.1.1, z.1.1.2 + s), (z.1.2.1, z.1.2.2 + s)), z.2) = collarPhase z := by
    unfold collarPhase normalPhase annulusPosition annulusNormal annulusCoordinates
    simp only [Prod.fst_add, Prod.snd_add, add_right_comm _ s, (e2 _).1, (e2 _).2]
  unfold rimChart articleAnnulusInverseFrameLinear
  rw [e3]
  simp only [e1]

theorem edgeMark_shift (c θ : ℝ) {θ' : ℝ} (h : (θ : Real.Angle) = θ') (b : (ℝ × ℝ) × ℝ) : rimChart (edgeMark c θ, b) = rimChart (edgeMark c θ', b) := by
  have := rimChart_shift (edgeMark c θ', b) (s := θ - θ') (by rw [Real.Angle.coe_sub, h, sub_self])
  rw [← this]
  simp only [edgeMark, add_sub_cancel]

/-- **Uniform size of the chart**: near the mark `rimChart` has six derivatives and the horizontal part is close to `c w`. -/
theorem exists_rimChart_size : ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 / 2 → let c := realizationCriticalParameter d
    ∀ θ : ℝ, (∀ b : (ℝ × ℝ) × ℝ, ‖b‖ < ε → ContDiffAt ℝ 6 rimChart (edgeMark c θ, b)) ∧ rimPlane c θ 0 = 0 ∧
      ∀ b b' : (ℝ × ℝ) × ℝ, ‖b‖ < ε → ‖b'‖ < ε → ‖rimPlane c θ b' - rimPlane c θ b - c • (b'.1 - b.1)‖ ≤ 1 / 20 * ‖b' - b‖ := by
  obtain ⟨ε₁, h₁, lin⟩ := uniform_collarChart_error (m := 1 / 10) (by norm_num) (by norm_num)
  let K := (fun z : (ℝ × ℝ) × ℝ × ℝ => (z, (0 : (ℝ × ℝ) × ℝ))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  let O := {z | ContDiffAt ℝ 6 rimChart z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z (hz : ContDiffAt ℝ 6 rimChart z) => hz.eventually (by simp)
  have sub : K ⊆ O := by
    rintro _ ⟨⟨⟨c, a⟩, q⟩, hz, rfl⟩
    obtain ⟨hc, hc1, hq, -⟩ := criticalBoundaryMarks_valid hz
    dsimp at hq
    subst q
    have h : ContDiffAt ℝ 6 rimChart (edgeMark c a, 0) := (rimChart_smooth hc hc1 a).of_le (by simp)
    exact h
  obtain ⟨ε₂, h₂, thick⟩ := hK.exists_thickening_subset_open hO sub
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, ?_⟩
  intro d hd hd1 c θ
  have hc2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hcsq : c ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
  have hchi : c ≤ 3 / 4 := by nlinarith
  let a := Real.Angle.toReal (θ : Real.Angle)
  have ea : ((a : ℝ) : Real.Angle) = θ := Real.Angle.coe_toReal _
  have hz : edgeMark c a ∈ criticalBoundaryMarks := ⟨(c, a), ⟨⟨hc2, hchi⟩, abs_le.mp (Real.Angle.abs_toReal_le_pi (θ : Real.Angle))⟩, rfl⟩
  have pl (b : (ℝ × ℝ) × ℝ) : rimPlane c θ b = (collarChart (edgeMark c a, b)).1 := by
    rw [← rimPlane_eq]
    unfold rimPlane
    rw [edgeMark_shift c θ ea.symm]
  refine ⟨fun b hb => ?_, ?_, fun b b' hb hb' => ?_⟩
  · have h : ContDiffAt ℝ 6 rimChart (edgeMark c a, b) := thick (mem_thickening_iff.mpr ⟨(edgeMark c a, 0), ⟨_, hz, rfl⟩, by
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt h₂ (hb.trans_le (min_le_right _ _))⟩)
    let s := a - θ
    have hs : ((s : ℝ) : Real.Angle) = 0 := by rw [Real.Angle.coe_sub, ea, sub_self]
    have e : rimChart = fun z => rimChart (((z.1.1.1, z.1.1.2 + s), (z.1.2.1, z.1.2.2 + s)), z.2) := funext fun z => (rimChart_shift z hs).symm
    rw [e]
    refine ContDiffAt.comp (g := rimChart) (f := fun z : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ => (((z.1.1.1, z.1.1.2 + s), (z.1.2.1, z.1.2.2 + s)), z.2)) (edgeMark c θ, b) ?_ (by fun_prop)
    have : ((((edgeMark c θ).1.1, (edgeMark c θ).1.2 + s), ((edgeMark c θ).2.1, (edgeMark c θ).2.2 + s)), b) = (edgeMark c a, b) := by simp only [edgeMark, s, add_sub_cancel]
    change ContDiffAt ℝ 6 rimChart ((((edgeMark c θ).1.1, (edgeMark c θ).1.2 + s), ((edgeMark c θ).2.1, (edgeMark c θ).2.2 + s)), b)
    rw [this]
    exact h
  · rw [pl]
    exact collarChart_zero (by linarith) (by linarith) a
  · rw [pl, pl]
    have := lin hd hd1 (θ : Real.Angle) b b' (hb.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_left _ _))
    norm_num at this ⊢
    exact this

/-- **The sheet in the chart of the mark.** -/
theorem rim_components {c : ℝ} {θ : ℝ} {a : Real.Angle} (h : a = θ) (q : HalfCylinder (Real.artanh c)) (f : HalfCylinder (Real.artanh c) → ℝ) :
    collarCoord c a (outerSheet c f q) = rimPlane c θ (collarLift a q, f q) ∧ rimHeight c a (outerSheet c f q) = rimVert c θ (collarLift a q, f q) := by
  have e (b : (ℝ × ℝ) × ℝ) : rimChart (edgeMark c θ, b) = rimChart (edgeMark c a.toReal, b) := edgeMark_shift c θ (by rw [← h, Real.Angle.coe_toReal]) b
  let u := a.toReal + Real.Angle.toReal (q.2 - (show AddCircle (2 * Real.pi) from a))
  have hu : (u : AddCircle (2 * Real.pi)) = q.2 := by
    unfold u
    rw [AddCircle.coe_add, show (a.toReal : AddCircle (2 * Real.pi)) = a from Real.Angle.coe_toReal _,
      show ((Real.Angle.toReal (q.2 - (show AddCircle (2 * Real.pi) from a))) : AddCircle (2 * Real.pi)) = q.2 - (show AddCircle (2 * Real.pi) from a) from Real.Angle.coe_toReal _, add_sub_cancel]
  have ph : (annulusCylinderPosition c q, articleAnnulusCylinderNormal c q) = collarPhase (edgeMark c a.toReal, (collarLift a q, f q)) := by
    change (_, _) = normalPhase c (Real.artanh c + ((q.1 : ℝ) - Real.artanh c), u)
    rw [add_sub_cancel]
    have eq : q = (q.1, (u : AddCircle (2 * Real.pi))) := Prod.ext rfl hu.symm
    conv_lhs => rw [eq, annulusCylinderPosition_coe, articleAnnulusCylinderNormal_coe]
    rfl
  have key : sphereChartInverse (rimFrame c a (outerSheet c f q)) = rimChart (edgeMark c θ, (collarLift a q, f q)) := by
    rw [e]
    change sphereChartInverse (rimFrame c a (endpoint ((annulusCylinderPosition c q, articleAnnulusCylinderNormal c q), f q))) = _
    rw [ph]
    rfl
  constructor
  · unfold collarCoord
    rw [key]
    rfl
  · unfold rimHeight
    rw [key]
    rfl


end Steklov.Realization.Analytic
