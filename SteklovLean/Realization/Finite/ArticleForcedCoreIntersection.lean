module

public import SteklovLean.Realization.Finite.ArticleForcedCoreRectangle

@[expose] public section

/-! Exact intersections of the charted half-core and the two collars.
The angular parameter is retained, including at the two corners. -/
noncomputable section
open Set Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ) (hsmall : 4*ρ < 1)

include hc he hs hn hm ha hk hb hr hsmall in
theorem core_collar_radius (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ)
    (H : sphereChart (articlePregluingVerticalGraphPoint f x) ∈ forcedPatch χ a k c ρ B) :
    ∃ φ : coreAngles, x = ray φ ρ := by
  obtain ⟨s,φ,hφ,hr',E⟩ := H
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hd := (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1
  let r := forcedFactor χ a k c s φ
  have hp : 0 < r := by
    unfold r
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have hden : 0 < sphereChartDenom (forcedHalf χ a k c B s φ) := by
    unfold sphereChartDenom
    rw [forced_first]
    have H := mul_le_of_le_one_left hp.le (Real.cos_le_one φ)
    unfold r at H
    linarith [sq_nonneg ‖forcedHalf χ a k c B s φ‖]
  have hden' : 0 < sphereChartDenom (articlePregluingVerticalGraphPoint f x) := by
    have h := hx.2.2
    unfold articlePregluingRadiusSq at h
    have h1 : x.1 < 1 := by nlinarith [sq_nonneg x.2]
    unfold sphereChartDenom
    rw [articlePregluingVerticalGraphPoint_coord0]
    linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint f x‖]
  have e := congrArg sphereChartInverse E
  rw [sphereChartInverse_leftInverse_of_denom_pos _ hden,
    sphereChartInverse_leftInverse_of_denom_pos _ hden'] at e
  have hy : forcedHalf χ a k c B s φ 1 = r * Real.sin φ :=
    (forced_horizontal true χ a k 0 c B s φ).2
  have ex : x = ray φ r := by
    apply Prod.ext
    · rw [← articlePregluingVerticalGraphPoint_coord0 f x,← e,forced_first,mul_comm]
      rfl
    · rw [← articlePregluingVerticalGraphPoint_coord1 f x,← e,hy]
      rfl
  have h := hx.2.1
  rw [ex,ray_square] at h
  have er : r = ρ := by nlinarith [show r ≤ ρ from hr']
  exact ⟨⟨φ,abs_le.mp hφ⟩,er ▸ ex⟩

include hc he hs hn hm ha hk hb hr hsmall in
theorem core_collar_inter (u : Icc (0:ℝ) 1) (d : ℝ)
    (hend : (u.val = 0 ∧ d = -1) ∨ (u.val = 1 ∧ d = 1))
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :
    forcedPatch χ a k c ρ B ∩ collarImage ρ (interpolant χ a k c ρ B gap outer d) =
      range (fun φ : coreAngles => rectangleMap χ a k c ρ B (u,φ)) := by
  ext X
  constructor
  · rintro ⟨H,x,hx,rfl⟩
    obtain ⟨φ,rfl⟩ := core_collar_radius hc he hs hn hm ha hk hb hr B hsmall _ hx H
    exact ⟨φ,(rectangle_seam hc he hs hn hm ha hk hb hr B φ u d hend gap outer).2⟩
  · rintro ⟨φ,rfl⟩
    obtain ⟨hx,e⟩ := rectangle_seam hc he hs hn hm ha hk hb hr B φ u d hend gap outer
    refine ⟨?_,_,hx,e.symm⟩
    rw [← coreMap_range]
    exact ⟨straighten hc he hs hn hm ha hk hb hr (u,φ),rfl⟩

theorem ray_surjective (hρ : 0 < ρ) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    ∃ r ∈ Icc ρ (4*ρ), ∃ φ : coreAngles, ray φ r = x := by
  let r := Real.sqrt (articlePregluingRadiusSq x)
  have hr : r^2 = x.1^2 + x.2^2 := Real.sq_sqrt ((sq_nonneg ρ).trans hx.2.1)
  have hp : ρ ≤ r := by
    have h := hx.2.1
    unfold articlePregluingRadiusSq at h
    nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hpos := hρ.trans_le hp
  have hu : r ≤ 4*ρ := by
    have h := hx.2.2
    unfold articlePregluingRadiusSq at h
    nlinarith
  let φ := Real.arcsin (x.2/r)
  have hy : r * Real.sin φ = x.2 := by
    unfold φ
    rw [Real.sin_arcsin ((le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg x.1]))
      ((div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg x.1])),mul_div_cancel₀ _ hpos.ne']
  refine ⟨r,⟨hp,hu⟩,⟨φ,Real.arcsin_mem_Icc _⟩,Prod.ext ?_ hy⟩
  have hh := ray_square φ r
  simp only [articlePregluingRadiusSq,ray,hy] at hh
  change r * Real.cos φ = x.1
  nlinarith [hx.1,mul_nonneg hpos.le (show 0 ≤ Real.cos φ from Real.cos_arcsin_nonneg _)]

def radialPoint (ρ : ℝ) (rev : Bool) (p : coreRectangle) :=
  ray p.2 (ρ + 3*ρ*(if rev then 1-p.1.val else p.1.val))

theorem radial_window (hρ : 0 < ρ) (rev : Bool) (p : coreRectangle) :
    ρ + 3*ρ*(if rev then 1-p.1.val else p.1.val) ∈ Icc ρ (4*ρ) := by
  have ht : (if rev then 1-p.1.val else p.1.val) ∈ Icc (0:ℝ) 1 := by
    split
    · constructor <;> linarith [p.1.property.1,p.1.property.2]
    · exact p.1.property
  constructor <;> nlinarith [ht.1,ht.2]

theorem radial_mem (hρ : 0 < ρ) (rev : Bool) (p : coreRectangle) :
    radialPoint ρ rev p ∈ halfCollar ρ := by
  have h := radial_window hρ rev p
  unfold radialPoint
  refine ⟨mul_nonneg (hρ.le.trans h.1) (Real.cos_nonneg_of_mem_Icc p.2.property),?_⟩
  rw [ray_square]
  constructor <;> nlinarith [h.1,h.2]

theorem radial_range (hρ : 0 < ρ) (rev : Bool) :
    range (radialPoint ρ rev) = halfCollar ρ := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact radial_mem hρ rev p
  intro hx
  obtain ⟨r,hr,φ,rfl⟩ := ray_surjective hρ hx
  let t := (r-ρ)/(3*ρ)
  have ht : t ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hr.1) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 3*ρ)).mpr (by linarith [hr.2])⟩
  have H : ρ + 3*ρ*t = r := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity : 3*ρ ≠ 0)]
    ring
  cases rev
  · exact ⟨(⟨t,ht⟩,φ),congrArg (ray φ) H⟩
  · have h : 1-t ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    exact ⟨(⟨1-t,h⟩,φ),by simp [radialPoint,H]⟩

theorem radial_injective (hρ : 0 < ρ) (rev : Bool) :
    Function.Injective (radialPoint ρ rev) := by
  rintro ⟨u,φ⟩ ⟨v,ψ⟩ H
  have hu := hρ.trans_le (radial_window hρ rev (u,φ)).1
  have hv := hρ.trans_le (radial_window hρ rev (v,ψ)).1
  unfold radialPoint at H
  have e := congrArg articlePregluingHalfAngle H
  rw [ray_half_angle hu (abs_le.mpr φ.property),ray_half_angle hv (abs_le.mpr ψ.property)] at e
  have he : φ = ψ := Subtype.ext e
  have h := congrArg articlePregluingRadiusSq H
  rw [ray_square,ray_square] at h
  apply Prod.ext _ he
  apply Subtype.ext
  have hh : ρ + 3*ρ*(if rev then 1-u.val else u.val) =
      ρ + 3*ρ*(if rev then 1-v.val else v.val) := by nlinarith
  have E := mul_left_cancel₀ (by positivity : 3*ρ ≠ 0) (add_left_cancel hh)
  cases rev <;> simpa using E

def collarRectangle (ρ : ℝ) (rev : Bool) (f : ℝ × ℝ → ℝ) (p : coreRectangle) :=
  sphereChart (articlePregluingVerticalGraphPoint f (radialPoint ρ rev p))

theorem collarRectangle_geometry (hρ : 0 < ρ) (rev : Bool) (f : ℝ × ℝ → ℝ)
    (hf : IsClosedEmbedding (collarMap ρ f)) :
    IsClosedEmbedding (collarRectangle ρ rev f) ∧
    range (collarRectangle ρ rev f) = collarImage ρ f := by
  let g : coreRectangle → halfCollar ρ := fun p => ⟨_,radial_mem hρ rev p⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    change Continuous (fun p => radialPoint ρ rev p)
    cases rev <;> simp only [radialPoint,ray,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hi : Function.Injective g := fun _ _ e => radial_injective hρ rev (congrArg Subtype.val e)
  refine ⟨?_,?_⟩
  · change IsClosedEmbedding (collarMap ρ f ∘ g)
    exact hf.comp (hg.isClosedEmbedding hi)
  unfold collarImage
  rw [← radial_range hρ rev,← range_comp]
  rfl

end SteklovLean.Realization.Finite.BridgeScale
