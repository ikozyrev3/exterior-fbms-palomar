module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift

@[expose] public section

/-! Bounded actual coordinate derivatives on a closed half-cylinder imply
joint Lipschitz and complete same-exponent Holder bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_4fb75c23_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circle_lipschitz_of_derivative_bound (F G : AddCircle (2*Real.pi)→ℝ) {L : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => F (y : AddCircle (2*Real.pi))) (G (x : AddCircle (2*Real.pi))) x)
    (hb : ∀ θ, |G θ|≤L) (θ φ : AddCircle (2*Real.pi)) : |F θ-F φ|≤L*dist θ φ := by
  obtain ⟨h,he,hdist⟩ := exists_circle_difference_lift θ φ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hD (t : ℝ) : HasDerivAt (fun y : ℝ => F ((x-y : ℝ) : AddCircle (2*Real.pi)))
      (-G ((x-t : ℝ) : AddCircle (2*Real.pi))) t := by
    convert! (hd (x-t)).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)) using 1
    simp
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t∈(univ : Set ℝ)) => (hD t).hasDerivWithinAt)
    (fun t (_ : t∈(univ : Set ℝ)) => by simpa only [Real.norm_eq_abs,abs_neg] using hb ((x-t : ℝ) : AddCircle (2*Real.pi)))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
  have he' : ((x-h : ℝ) : AddCircle (2*Real.pi))=φ := by rw [AddCircle.coe_sub]; exact he
  simpa only [he',sub_zero,Real.norm_eq_abs,hdist,abs_sub_comm] using! hm

section
variable {a : ℝ} (F : FilledCylinder a→ℝ) (R A : FilledCylinder a→ℝ) {LR LA : ℝ}
    (hR : 0≤LR) (hA : 0≤LA)
    (hr : ∀ t (ht : a≤t) θ, HasDerivWithinAt
      (fun s => F (halfLineRetraction a s,θ)) (R ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t)
    (ha : ∀ t (ht : a≤t) (x : ℝ), HasDerivAt
      (fun y : ℝ => F ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (A ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x)
    (hbR : ∀ p, |R p|≤LR) (hbA : ∀ p, |A p|≤LA)
include R A hR hA hr ha hbR hbA

theorem closedCylinder_coordinate_derivative_lipschitz (p z : FilledCylinder a) :
    |F p-F z|≤(LR+LA)*dist p z := by
  have hrad := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => F (halfLineRetraction a s,p.2))
    (f' := fun s => R (halfLineRetraction a s,p.2)) (C := LR)
    (by
      intro t ht
      have he : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
      rw [he]
      exact hr t ht p.2)
    (fun t (_ht : t∈Ici a) => by simpa only [Real.norm_eq_abs] using! hbR (halfLineRetraction a t,p.2))
    (convex_Ici a) z.1.property p.1.property
  have hp : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  have hz : halfLineRetraction a z.1.val=z.1 := Subtype.ext (halfLineRetraction_eq z.1.property)
  simp only [hp,hz,Real.norm_eq_abs] at hrad
  have hang := circle_lipschitz_of_derivative_bound (fun θ => F (z.1,θ)) (fun θ => A (z.1,θ))
    (ha z.1.val z.1.property) (fun θ => hbA (z.1,θ)) p.2 z.2
  have hdR : |p.1.val-z.1.val|≤dist p z := by rw [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hdA : dist p.2 z.2≤dist p z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hrad' := hrad.trans (mul_le_mul_of_nonneg_left hdR hR)
  have hang' := hang.trans (mul_le_mul_of_nonneg_left hdA hA)
  exact (abs_sub_le (F p) (F (z.1,p.2)) (F z)).trans (by nlinarith only [hrad',hang'])

def closedCylinderDerivativeContinuous : C(FilledCylinder a,ℝ) :=
  ⟨F,(show LipschitzWith (⟨LR+LA,add_nonneg hR hA⟩ : ℝ≥0) F from
    LipschitzWith.of_dist_le_mul (fun p z => by
      simpa only [Real.dist_eq,NNReal.coe_mk] using!
        closedCylinder_coordinate_derivative_lipschitz F R A hR hA hr ha hbR hbA p z)).continuous⟩

def closedCylinderDerivativeHolderSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (M : ℝ)
    (hb : ∀ p, |F p|≤M) : Source (FilledCylinder a) α :=
  boundedLipschitzHolderSource hα1 (closedCylinderDerivativeContinuous (F := F) (R := R) (A := A) (hR := hR) (hA := hA) (hr := hr) (ha := ha) (hbR := hbR) (hbA := hbA))
    M (LR+LA) hb (add_nonneg hR hA)
    (closedCylinder_coordinate_derivative_lipschitz F R A hR hA hr ha hbR hbA)


theorem norm_closedCylinderDerivativeHolderSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    {M : ℝ} (hM : 0≤M) (hb : ∀ p, |F p|≤M) :
    ‖closedCylinderDerivativeHolderSource (F := F) (R := R) (A := A) (hR := hR) (hA := hA) (hr := hr) (ha := ha) (hbR := hbR) (hbA := hbA) hα1 M hb‖≤max (2*M) (LR+LA) :=
  norm_boundedLipschitzHolderSource_le hα1 _ M (LR+LA) hM hb (add_nonneg hR hA)
    (closedCylinder_coordinate_derivative_lipschitz F R A hR hA hr ha hbR hbA)
end
end Steklov.Realization.Analytic.Holder
