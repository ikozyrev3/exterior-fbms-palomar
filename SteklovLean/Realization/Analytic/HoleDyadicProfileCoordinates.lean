module

public import SteklovLean.Realization.Analytic.Holder.CircleHolder
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates

@[expose] public section

/-! Physical centre coordinate pullbacks on the full quotient-circle dyadic annulus. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_bba8381a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicFirstCoordinate : C(HoleDyadicCylinder,ℝ) :=
  ⟨fun p => p.1.val*circleCosine (2*Real.pi) 1 p.2,
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_circleCosine (2*Real.pi) 1).comp continuous_snd)⟩

theorem holeDyadicFirstCoordinate_lipschitz (p q : HoleDyadicCylinder) :
    |holeDyadicFirstCoordinate p-holeDyadicFirstCoordinate q|≤3*dist p q := by
  have hx : |p.1.val-q.1.val|≤dist p q := le_max_left _ _
  have hθ : dist p.2 q.2≤dist p q := le_max_right _ _
  have hc := unitCircleCosine_dist_bound p.2 q.2
  have hb := abs_circleCosine_le_one (2*Real.pi) 1 p.2
  have he : holeDyadicFirstCoordinate p-holeDyadicFirstCoordinate q=
      (p.1.val-q.1.val)*circleCosine (2*Real.pi) 1 p.2+
        q.1.val*(circleCosine (2*Real.pi) 1 p.2-circleCosine (2*Real.pi) 1 q.2) := by
    change _=_
    dsimp [holeDyadicFirstCoordinate]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [q.1.property.1] : 0≤q.1.val)]
  have h1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (p.1.val-q.1.val))
  have h2 := mul_le_mul_of_nonneg_left hc (show 0≤q.1.val by linarith [q.1.property.1])
  have h3 := mul_le_mul_of_nonneg_right q.1.property.2 (dist_nonneg : 0≤dist p.2 q.2)
  nlinarith only [hx,hθ,h1,h2,h3]

def holeDyadicProfileMap (t κ : ℝ) : C(HoleDyadicCylinder,ℝ) :=
  ⟨fun p => t+κ*holeDyadicFirstCoordinate p,continuous_const.add (continuous_const.mul holeDyadicFirstCoordinate.continuous)⟩

theorem holeDyadicProfileMap_lipschitz {κ : ℝ} (hκ : 0≤κ) (t : ℝ) (p q : HoleDyadicCylinder) :
    |holeDyadicProfileMap t κ p-holeDyadicProfileMap t κ q|≤(3*κ)*dist p q := by
  change |(t+κ*holeDyadicFirstCoordinate p)-(t+κ*holeDyadicFirstCoordinate q)|≤_
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hκ]
  have h := mul_le_mul_of_nonneg_left (holeDyadicFirstCoordinate_lipschitz p q) hκ
  nlinarith only [h]

def holeDyadicProfileSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : C(ℝ,ℝ))
    {κ M L : ℝ} (hκ : 0≤κ) (hM : ∀ t, |F t|≤M) (hL : 0≤L)
    (hlip : ∀ x y, |F x-F y|≤L*|x-y|) (t : ℝ) : Source HoleDyadicCylinder α :=
  boundedLipschitzHolderSource hα1 (F.comp (holeDyadicProfileMap t κ)) M (3*κ*L)
    (fun p => hM _) (by positivity) (fun p q => by
      have h := mul_le_mul_of_nonneg_left (holeDyadicProfileMap_lipschitz hκ t p q) hL
      exact (hlip _ _).trans (by nlinarith only [h]))

theorem norm_holeDyadicProfileSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (F : C(ℝ,ℝ))
    {κ M L : ℝ} (hκ : 0≤κ) (hM0 : 0≤M) (hM : ∀ t, |F t|≤M) (hL : 0≤L)
    (hlip : ∀ x y, |F x-F y|≤L*|x-y|) (t : ℝ) :
    ‖holeDyadicProfileSource hα1 F hκ hM hL hlip t‖≤max (2*M) (3*κ*L) :=
  norm_boundedLipschitzHolderSource_le hα1 _ _ _ hM0 _ (by positivity) _

end Steklov.Realization.Analytic
