module

public import SteklovLean.Realization.Analytic.FilledCylinderHolderCompatibility
public import SteklovLean.Realization.Analytic.Holder.CircleMomentRadialDerivative
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Actual radial Fourier differentiation on the closed end. The affine
left extension is constructed from the boundary trace of the derivative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

section
variable {a : ℝ} {α : ℝ≥0} (q r : FilledCylinderSource a α)

def filledRadialPairExtension : C(ℝ × AddCircle (2*Real.pi),ℝ) :=
  ⟨fun p => values q (halfLineRetraction a p.1,p.2)+
      min (p.1-a) 0*values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),p.2),
    (((values q).continuous.comp (((halfLineRetraction a).continuous.comp continuous_fst).prodMk continuous_snd)).add
      (((continuous_fst.sub continuous_const).min continuous_const).mul
        ((values r).continuous.comp ((continuous_const : Continuous (fun _ : ℝ × AddCircle (2*Real.pi) => (⟨a,(show a≤a from le_rfl)⟩ : Ici a))).prodMk continuous_snd))))⟩

def filledRadialConstantExtension : C(ℝ × AddCircle (2*Real.pi),ℝ) :=
  ⟨fun p => values r (halfLineRetraction a p.1,p.2),
    (values r).continuous.comp (((halfLineRetraction a).continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem filledRadialPairExtension_right {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    filledRadialPairExtension q r (t,θ)=values q (halfLineRetraction a t,θ) := by
  change values q _+min (t-a) 0*_= _
  rw [min_eq_right (by linarith : 0≤t-a)]
  ring

theorem filledRadialPairExtension_left {t : ℝ} (ht : t≤a) (θ : AddCircle (2*Real.pi)) :
    filledRadialPairExtension q r (t,θ)=values q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)+
      (t-a)*values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ) := by
  have he : halfLineRetraction a t=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) :=
    Subtype.ext (max_eq_left ht)
  change values q (halfLineRetraction a t,θ)+min (t-a) 0*_= _
  rw [he,min_eq_left (by linarith : t-a≤0)]

theorem hasDerivAt_filledRadialPairExtension
    (hqr : (q,r)∈filledRadialCompatibleSubmodule a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) :
    HasDerivAt (fun s => filledRadialPairExtension q r (s,θ))
      (filledRadialConstantExtension r (t,θ)) t := by
  have hd (s : ℝ) (hs : a≤s) := filledRadialCompatible_hasDerivWithinAt q r hqr ⟨s,hs⟩ θ
  have hp (s : ℝ) : HasDerivAt
      (fun x : ℝ => values q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)+(x-a)*values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ))
      (values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) s := by
    simpa only [zero_add,one_mul] using!
      (hasDerivAt_const s (values q ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ))).add
        (((hasDerivAt_id s).sub_const a).mul_const (values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)))
  rcases lt_trichotomy t a with ht|heq|ht
  · have he : halfLineRetraction a t=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) := Subtype.ext (max_eq_left ht.le)
    change HasDerivAt _ (values r (halfLineRetraction a t,θ)) t
    rw [he]
    apply (hp t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact filledRadialPairExtension_left q r hs.le θ
  · subst t
    have right : HasDerivWithinAt (fun s => filledRadialPairExtension q r (s,θ))
        (values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) (Ici a) a := by
      apply (hd a le_rfl).congr
      · intro s hs; exact filledRadialPairExtension_right q r hs θ
      · exact filledRadialPairExtension_right q r le_rfl θ
    have left : HasDerivWithinAt (fun s => filledRadialPairExtension q r (s,θ))
        (values r ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)) (Iic a) a := by
      apply (hp a).hasDerivWithinAt.congr
      · intro s hs; exact filledRadialPairExtension_left q r hs θ
      · exact filledRadialPairExtension_left q r le_rfl θ
    have hu := right.union left
    rw [Ici_union_Iic,hasDerivWithinAt_univ] at hu
    simpa only [filledRadialConstantExtension,ContinuousMap.coe_mk,
      show halfLineRetraction a a=(⟨a,(show a≤a from le_rfl)⟩ : Ici a) from Subtype.ext (halfLineRetraction_eq le_rfl)] using! hu
  · have he : halfLineRetraction a t=(⟨t,ht.le⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht.le)
    change HasDerivAt _ (values r (halfLineRetraction a t,θ)) t
    rw [he]
    apply ((hd t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact filledRadialPairExtension_right q r hs.le θ

def filledSourceRadialMoment (sine : Bool) (n : ℤ) (t : ℝ) : ℝ :=
  angularMoment (2*Real.pi) (filledSourceAngularSliceCLM α (halfLineRetraction a t) q) sine n

theorem hasDerivWithinAt_filledSourceRadialMoment
    (hqr : (q,r)∈filledRadialCompatibleSubmodule a α)
    (sine : Bool) (n : ℤ) (t : ℝ) (ht : a≤t) :
    HasDerivWithinAt (filledSourceRadialMoment q sine n)
      (filledSourceRadialMoment r sine n t) (Ici a) t := by
  have hd := (hasDerivAt_radialAngularMoment (filledRadialPairExtension q r)
    (filledRadialConstantExtension r) (hasDerivAt_filledRadialPairExtension q r hqr) sine n t).hasDerivWithinAt (s := Ici a)
  apply hd.congr
  · intro s hs
    apply congrArg (fun z => angularMoment (2*Real.pi) z sine n)
    ext θ
    exact (filledRadialPairExtension_right q r hs θ).symm
  · apply congrArg (fun z => angularMoment (2*Real.pi) z sine n)
    ext θ
    exact (filledRadialPairExtension_right q r ht θ).symm
end
end Steklov.Realization.Analytic
