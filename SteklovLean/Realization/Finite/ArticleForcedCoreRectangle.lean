module

public import SteklovLean.Realization.Finite.ArticleForcedCollarEmbedding
public import SteklovLean.Realization.Finite.ArticleForcedCoreEmbedding

@[expose] public section

/-! Straighten the moving radial cuts of the forced half-core. -/
noncomputable section
open Set Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

abbrev coreAngles := Icc (-(Real.pi/2)) (Real.pi/2)
abbrev coreRectangle := Icc (0:ℝ) 1 × coreAngles

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)

def cut (χ : ℝ → ℝ) (a k c ρ d : ℝ) (φ : coreAngles) :=
  tailParam χ a k c d ρ φ

def longitudinal (χ : ℝ → ℝ) (a k c ρ : ℝ) (p : coreRectangle) :=
  cut χ a k c ρ (-1) p.2 +
    p.1.val * (cut χ a k c ρ 1 p.2 - cut χ a k c ρ (-1) p.2)

include hc he hs hn hm ha hk hb hr

theorem core_interval (φ : coreAngles) :
    cut χ a k c ρ (-1) φ < cut χ a k c ρ 1 φ ∧
    ∀ s, forcedFactor χ a k c s φ ≤ ρ ↔
      s ∈ Icc (cut χ a k c ρ (-1) φ) (cut χ a k c ρ 1 φ) := by
  have hφ : |φ.val| ≤ Real.pi/2 := abs_le.mpr φ.property
  obtain ⟨l,r,hl,hu,H,E⟩ := forced_window hc he hs hn hm ha hk hb hr hφ
  have L : l = cut χ a k c ρ (-1) φ :=
    (tailParam_spec hc he hs hn hm ha hk hb hr (by norm_num : |(-1:ℝ)| = 1) hφ).2.2
      l (by linarith) ((E l).mpr (.inl rfl))
  have U : r = cut χ a k c ρ 1 φ :=
    (tailParam_spec hc he hs hn hm ha hk hb hr abs_one hφ).2.2
      r (by linarith) ((E r).mpr (.inr rfl))
  rw [← L,← U]
  exact ⟨by linarith,H⟩

theorem long_mem (p : coreRectangle) :
    forcedFactor χ a k c (longitudinal χ a k c ρ p) p.2 ≤ ρ := by
  obtain ⟨h,H⟩ := core_interval hc he hs hn hm ha hk hb hr p.2
  apply (H _).mpr
  unfold longitudinal
  constructor <;> nlinarith [p.1.property.1,p.1.property.2]

def straighten (p : coreRectangle) : coreDomain χ a k c ρ :=
  ⟨(longitudinal χ a k c ρ p,p.2.val), abs_le.mpr p.2.property,
    long_mem hc he hs hn hm ha hk hb hr p⟩

theorem straighten_bijective :
    Function.Bijective (straighten hc he hs hn hm ha hk hb hr) := by
  constructor
  · rintro ⟨u,φ⟩ ⟨v,ψ⟩ H
    have E : φ = ψ := Subtype.ext (congrArg (fun p : coreDomain χ a k c ρ => p.val.2) H)
    subst ψ
    have e := congrArg (fun p : coreDomain χ a k c ρ => p.val.1) H
    change longitudinal χ a k c ρ (u,φ) = longitudinal χ a k c ρ (v,φ) at e
    simp only [longitudinal,add_right_inj] at e
    have hp := (core_interval hc he hs hn hm ha hk hb hr φ).1
    exact Prod.ext (Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hp).ne' e)) rfl
  · rintro ⟨⟨s,θ⟩,hθ,h⟩
    let φ : coreAngles := ⟨θ,abs_le.mp hθ⟩
    obtain ⟨hp,H⟩ := core_interval hc he hs hn hm ha hk hb hr φ
    obtain ⟨hl,hu⟩ := (H s).mp h
    let l := cut χ a k c ρ (-1) φ
    let r := cut χ a k c ρ 1 φ
    have hd : 0 < r-l := sub_pos.mpr hp
    have ht : (s-l)/(r-l) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_iff₀ hd).mpr (by
        rw [one_mul]; exact sub_le_sub_right hu _)⟩
    refine ⟨(⟨_,ht⟩,φ),Subtype.ext (Prod.ext ?_ rfl)⟩
    change l + (s-l)/(r-l)*(r-l) = s
    rw [div_mul_cancel₀ _ hd.ne']
    ring

theorem straighten_embedding :
    IsClosedEmbedding (straighten hc he hs hn hm ha hk hb hr) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have H (d : ℝ) (hd : |d| = 1) : Continuous (cut χ a k c ρ d) :=
    tailParam_joint hc he hs hn hm ha hk hb hr hd (fun _ => ρ) Subtype.val
      continuous_const continuous_subtype_val (fun _ => ⟨le_rfl,by linarith⟩)
      (fun φ => abs_le.mpr φ.property)
  have hcont : Continuous (straighten hc he hs hn hm ha hk hb hr) := by
    apply Continuous.subtype_mk
    exact ((H (-1) (by norm_num) |>.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (((H 1 abs_one).sub (H (-1) (by norm_num))).comp continuous_snd))).prodMk
          (continuous_subtype_val.comp continuous_snd)
  exact hcont.isClosedEmbedding (straighten_bijective hc he hs hn hm ha hk hb hr).1

omit hc he hs hn hm ha hk hb hr
variable (B : ℝ → ℝ → ℝ)

def rectangleMap (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) (p : coreRectangle) :=
  sphereChart (forcedHalf χ a k c B (longitudinal χ a k c ρ p) p.2)

include hc he hs hn hm ha hk hb hr in
theorem rectangle_geometry (h : IsClosedEmbedding (coreMap χ a k c ρ B)) :
    IsClosedEmbedding (rectangleMap χ a k c ρ B) ∧
    range (rectangleMap χ a k c ρ B) = forcedPatch χ a k c ρ B ∧
    ∀ b, rectangleMap χ a k c ρ B '' {p | p.2.val = edgeAngle b} =
      forcedSide χ a k c ρ B b := by
  have surj := (straighten_bijective hc he hs hn hm ha hk hb hr).2
  refine ⟨?_,?_,?_⟩
  · change IsClosedEmbedding (coreMap χ a k c ρ B ∘ straighten hc he hs hn hm ha hk hb hr)
    exact h.comp (straighten_embedding hc he hs hn hm ha hk hb hr)
  · change range (coreMap χ a k c ρ B ∘ straighten hc he hs hn hm ha hk hb hr) = _
    rw [range_comp,surj.range_eq,image_univ,coreMap_range]
  intro b
  ext X
  constructor
  · rintro ⟨p,hp,rfl⟩
    change p.2.val = edgeAngle b at hp
    unfold forcedSide
    rw [← hp]
    exact ⟨_,long_mem hc he hs hn hm ha hk hb hr p,rfl⟩
  · rintro ⟨s,hs',rfl⟩
    have hφ : |edgeAngle b| ≤ Real.pi/2 := by
      cases b <;> simp [edgeAngle,neg_div,abs_of_pos (by positivity : 0 < Real.pi / 2)]
    obtain ⟨p,hp⟩ := surj ⟨(s,edgeAngle b),hφ,hs'⟩
    refine ⟨p,?_,?_⟩
    · change (straighten hc he hs hn hm ha hk hb hr p).val.2 = edgeAngle b
      rw [hp]
    · change coreMap χ a k c ρ B (straighten hc he hs hn hm ha hk hb hr p) = _
      rw [hp]
      rfl

theorem ray_half_angle (hρ : 0 < ρ) {φ : ℝ} (hφ : |φ| ≤ Real.pi/2) :
    articlePregluingHalfAngle (ray φ ρ) = φ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hφ
  rcases hl.eq_or_lt with e | l
  · subst φ
    simp [articlePregluingHalfAngle,ray,hρ,not_lt.mpr hρ.le]
  rcases hu.eq_or_lt with e | u
  · subst φ
    simp [articlePregluingHalfAngle,ray,hρ]
  have hp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨l,u⟩
  rw [articlePregluingHalfAngle_eq_arctan_of_firstCoord_pos (x := ray φ ρ) (mul_pos hρ hp)]
  change Real.arctan (ρ * Real.sin φ / (ρ * Real.cos φ)) = φ
  rw [mul_div_mul_left _ _ hρ.ne',← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith) u

theorem ray_square (φ r : ℝ) : articlePregluingRadiusSq (ray φ r) = r^2 := by
  simp only [articlePregluingRadiusSq,ray,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

include hc he hs hn hm ha hk hb hr in
theorem rectangle_seam (φ : coreAngles) (u : Icc (0:ℝ) 1) (d : ℝ)
    (hend : (u.val = 0 ∧ d = -1) ∨ (u.val = 1 ∧ d = 1))
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :
    ray φ ρ ∈ halfCollar ρ ∧
    rectangleMap χ a k c ρ B (u,φ) = sphereChart (articlePregluingVerticalGraphPoint
      (interpolant χ a k c ρ B gap outer d) (ray φ ρ)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hφ := abs_le.mpr φ.property
  have hd : |d| = 1 := by rcases hend with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hp : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc φ.property
  refine ⟨⟨mul_nonneg hρ.le hp,by rw [ray_square]; exact ⟨le_rfl,by nlinarith⟩⟩,?_⟩
  let s := tailParam χ a k c d ρ φ
  have hs' : longitudinal χ a k c ρ (u,φ) = s := by
    rcases hend with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> simp [longitudinal,e,s,cut]
  have H : forcedFactor χ a k c s φ = ρ :=
    (tailParam_spec hc he hs hn hm ha hk hb hr hd hφ).2.1
  have hy : forcedHalf χ a k c B s φ 1 = forcedFactor χ a k c s φ * Real.sin φ :=
    (forced_horizontal true χ a k 0 c B s φ).2
  unfold rectangleMap
  rw [hs']
  apply congrArg sphereChart
  ext i
  fin_cases i
  · simp [ray,forced_first,H,mul_comm]
  · simp [ray,hy,H]
  · symm
    refine (articlePregluingVerticalGraphPoint_coord2 _ (ray φ ρ)).trans ?_
    unfold interpolant
    rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _
        (by rw [ray_square]; nlinarith),
      articlePregluingInnerInterpolation_eq_tail hρ _ _ _ (ray_square _ _).le]
    simp only [tailHeight,ray_half_angle hρ hφ,ray_square,Real.sqrt_sq hρ.le]
    rfl


end SteklovLean.Realization.Finite.BridgeScale
