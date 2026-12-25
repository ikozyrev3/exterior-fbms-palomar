module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.CircleMomentRadialDerivative
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Radial Fourier differentiation for arbitrary continuous classical fields
on the closed end; no global bound on derivative fields is imposed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

section
variable {a : ℝ} (q r : C(FilledCylinder a,ℝ))

def filledClassicalRadialPairExtension : C(ℝ × AddCircle (2*Real.pi),ℝ) :=
  ⟨fun p => q (halfLineRetraction a p.1,p.2)+
      min (p.1-a) 0*r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),p.2),
    ((q.continuous.comp (((halfLineRetraction a).continuous.comp continuous_fst).prodMk continuous_snd)).add
      (((continuous_fst.sub continuous_const).min continuous_const).mul
        (r.continuous.comp ((continuous_const : Continuous (fun _ : ℝ × AddCircle (2*Real.pi) => (⟨a,(show a≤a from le_rfl)⟩ : Ici a))).prodMk continuous_snd))))⟩

def filledClassicalRadialConstantExtension : C(ℝ × AddCircle (2*Real.pi),ℝ) :=
  ⟨fun p => r (halfLineRetraction a p.1,p.2),
    r.continuous.comp (((halfLineRetraction a).continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem filledClassicalRadialPairExtension_right {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    filledClassicalRadialPairExtension q r (t,θ)=q (halfLineRetraction a t,θ) := by
  change q _+min (t-a) 0*_= _
  rw [min_eq_right (by linarith : 0≤t-a)]
  ring

theorem filledClassicalRadialPairExtension_left {t : ℝ} (ht : t≤a) (θ : AddCircle (2*Real.pi)) :
    filledClassicalRadialPairExtension q r (t,θ)=q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)+
      (t-a)*r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ) := by
  have he : halfLineRetraction a t=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) :=
    Subtype.ext (max_eq_left ht)
  change q (halfLineRetraction a t,θ)+min (t-a) 0*_= _
  rw [he,min_eq_left (by linarith : t-a≤0)]

theorem hasDerivAt_filledClassicalRadialPairExtension
    (hqr : ∀ (s : ℝ) (hs : a≤s) (θ : AddCircle (2*Real.pi)),
      HasDerivWithinAt (fun x => q (halfLineRetraction a x,θ)) (r ((⟨s,hs⟩ : Ici a),θ)) (Ici a) s)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    HasDerivAt (fun s => filledClassicalRadialPairExtension q r (s,θ))
      (filledClassicalRadialConstantExtension r (t,θ)) t := by
  have hd (s : ℝ) (hs : a≤s) := hqr s hs θ
  have hp (s : ℝ) : HasDerivAt
      (fun x : ℝ => q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)+(x-a)*r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ))
      (r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) s := by
    simpa only [zero_add,one_mul] using!
      (hasDerivAt_const s (q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ))).add
        (((hasDerivAt_id s).sub_const a).mul_const (r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)))
  rcases lt_trichotomy t a with ht|heq|ht
  · have he : halfLineRetraction a t=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) := Subtype.ext (max_eq_left ht.le)
    change HasDerivAt _ (r (halfLineRetraction a t,θ)) t
    rw [he]
    apply (hp t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact filledClassicalRadialPairExtension_left q r hs.le θ
  · subst t
    have right : HasDerivWithinAt (fun s => filledClassicalRadialPairExtension q r (s,θ))
        (r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) (Ici a) a := by
      apply (hd a le_rfl).congr
      · intro s hs; exact filledClassicalRadialPairExtension_right q r hs θ
      · exact filledClassicalRadialPairExtension_right q r le_rfl θ
    have left : HasDerivWithinAt (fun s => filledClassicalRadialPairExtension q r (s,θ))
        (r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) (Iic a) a := by
      apply (hp a).hasDerivWithinAt.congr
      · intro s hs; exact filledClassicalRadialPairExtension_left q r hs θ
      · exact filledClassicalRadialPairExtension_left q r le_rfl θ
    have hu := right.union left
    rw [Ici_union_Iic,hasDerivWithinAt_univ] at hu
    simpa only [filledClassicalRadialConstantExtension,ContinuousMap.coe_mk,
      show halfLineRetraction a a=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) from Subtype.ext (halfLineRetraction_eq le_rfl)] using! hu
  · have he : halfLineRetraction a t=(⟨t,ht.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht.le)
    change HasDerivAt _ (r (halfLineRetraction a t,θ)) t
    rw [he]
    apply ((hd t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact filledClassicalRadialPairExtension_right q r hs.le θ

def filledClassicalSlice (t : Ici a) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => q (t,θ),q.continuous.comp (continuous_const.prodMk continuous_id)⟩

def filledClassicalRadialMoment (sine : Bool) (n : ℤ) (t : ℝ) : ℝ :=
  angularMoment (2*Real.pi) (filledClassicalSlice q (halfLineRetraction a t)) sine n

theorem hasDerivWithinAt_filledClassicalRadialMoment
    (hqr : ∀ (s : ℝ) (hs : a≤s) (θ : AddCircle (2*Real.pi)),
      HasDerivWithinAt (fun x => q (halfLineRetraction a x,θ)) (r ((⟨s,hs⟩ : Ici a),θ)) (Ici a) s)
    (sine : Bool) (n : ℤ) (t : ℝ) (ht : a≤t) :
    HasDerivWithinAt (filledClassicalRadialMoment q sine n)
      (filledClassicalRadialMoment r sine n t) (Ici a) t := by
  have hd := (hasDerivAt_radialAngularMoment (filledClassicalRadialPairExtension q r)
    (filledClassicalRadialConstantExtension r) (hasDerivAt_filledClassicalRadialPairExtension q r hqr) sine n t).hasDerivWithinAt (s := Ici a)
  apply hd.congr
  · intro s hs
    apply congrArg (fun z => angularMoment (2*Real.pi) z sine n)
    ext θ
    exact (filledClassicalRadialPairExtension_right q r hs θ).symm
  · apply congrArg (fun z => angularMoment (2*Real.pi) z sine n)
    ext θ
    exact (filledClassicalRadialPairExtension_right q r ht θ).symm
end
end Steklov.Realization.Analytic
