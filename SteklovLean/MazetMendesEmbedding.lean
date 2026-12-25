module

public import SteklovLean.MazetMendesProperness

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold
open scoped Manifold
namespace SteklovLean.MazetMendesEmbedding
open MazetMendesProfiles MazetMendesParametrization MazetMendesHalfCylinder
open MazetMendesExteriorLocus
open FraserSargentProperEmbedding (HalfCylinder)
local instance localInstance_665996b0_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem squaredRadius_strictMonoOn {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    StrictMonoOn (fun t ↦ radius α t ^ 2 + height α t ^ 2) (Ici 0) := by
  intro s hs t ht hst
  have hr := radius_strictMonoOn hα hα1 hs ht hst
  have hz := height_monotone hα hα1 hst.le
  have hrs := radius_pos hα hα1 hs
  have hrt := radius_pos hα hα1 ht
  have hzs := height_nonneg hα hα1 hs
  have hzt := height_nonneg hα hα1 ht
  exact add_lt_add_of_lt_of_le ((sq_lt_sq₀ hrs.le hrt.le).mpr hr)
    ((sq_le_sq₀ hzs hzt).mpr hz)

theorem exteriorPosition_norm_sq (α : ℝ) (q : HalfCylinder 0) :
    ‖exteriorPosition α q‖ ^ 2 = radius α q.1 ^ 2 + height α q.1 ^ 2 := by
  rw [MazetMendesBoundaryGeometry.position_extChartCentre, position_norm_sq]

theorem injective {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    Function.Injective (exteriorPosition α) := by
  intro q r hqr
  have hn := congrArg (fun v : Ambient ↦ ‖v‖ ^ 2) hqr
  rw [exteriorPosition_norm_sq, exteriorPosition_norm_sq] at hn
  have ht : (q.1 : ℝ) = (r.1 : ℝ) :=
    (squaredRadius_strictMonoOn hα hα1).injOn q.1.property r.1.property hn
  have hre := congrArg (fun v : Ambient ↦ v 0) hqr
  have him := congrArg (fun v : Ambient ↦ v 1) hqr
  change radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).re =
    radius α r.1 * (AddCircle.homeomorphCircle' r.2 : ℂ).re at hre
  change radius α q.1 * (AddCircle.homeomorphCircle' q.2 : ℂ).im =
    radius α r.1 * (AddCircle.homeomorphCircle' r.2 : ℂ).im at him
  rw [ht] at hre him
  have hrad : radius α r.1 ≠ 0 := (radius_pos hα hα1 r.1.property).ne'
  have hc : (AddCircle.homeomorphCircle' q.2 : ℂ) =
      (AddCircle.homeomorphCircle' r.2 : ℂ) :=
    Complex.ext (mul_left_cancel₀ hrad hre) (mul_left_cancel₀ hrad him)
  have ha : q.2 = r.2 := AddCircle.homeomorphCircle'.injective (Subtype.ext hc)
  exact Prod.ext (Subtype.ext ht) ha

theorem isClosedEmbedding {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    IsClosedEmbedding (exteriorPosition α) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_position α)
    (injective hα hα1) (MazetMendesProperness.isProperMap hα hα1).isClosedMap


end SteklovLean.MazetMendesEmbedding


