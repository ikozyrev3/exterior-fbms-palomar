module

public import SteklovLean.Realization.Finite.ArticleForcedExtendedRectangle
public import SteklovLean.Realization.Finite.ArticleForcedFullCylinder
public import SteklovLean.Realization.Finite.ArticleForcedFullEmbedding

@[expose] public section

/-! Closed annular collars in the Euclidean frame of a full bridge. -/
noncomputable section
open Set Topology Filter
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

attribute [local fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin

def fullAngle (x : ℝ × ℝ) : Real.Angle := Complex.arg ⟨x.1,x.2⟩
def fullAnnulus (ρ : ℝ) :=
  {x : ℝ × ℝ | articlePregluingRadiusSq x ∈ Icc (ρ^2) ((4*ρ)^2)}

theorem fullAngle_ray {r : ℝ} (hr : 0 < r) (φ : Real.Angle) :
    fullAngle (fullRay r φ) = φ := by
  have H : (⟨r*φ.cos,r*φ.sin⟩ : ℂ) = r * ((φ.cos : ℂ) + φ.sin * Complex.I) := by
    apply Complex.ext <;> simp
  unfold fullAngle fullRay
  rw [H]
  exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr φ

theorem fullRay_angle (x : ℝ × ℝ) :
    fullRay (Real.sqrt (articlePregluingRadiusSq x)) (fullAngle x) = x := by
  let z : ℂ := ⟨x.1,x.2⟩
  have H : articlePregluingRadiusSq x = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,z,sq]
  rw [H,Real.sqrt_sq (norm_nonneg _)]
  apply Prod.ext <;> simp [fullRay,fullAngle,z]

def annularRadius (ρ : ℝ) (rev : Bool) (u : Icc (0:ℝ) 1) :=
  ρ + 3*ρ*(if rev then 1-u.val else u.val)

def annularPlane (ρ : ℝ) (rev : Bool) (p : fullCylinder) :=
  fullRay (annularRadius ρ rev p.1) p.2

variable {ρ : ℝ} (hρ : 0 < ρ)
include hρ in
theorem annularRadius_bounds (rev : Bool) (u : Icc (0:ℝ) 1) :
    annularRadius ρ rev u ∈ Icc ρ (4*ρ) := by
  unfold annularRadius
  split <;> constructor <;> nlinarith [u.property.1,u.property.2]

include hρ in
theorem annularPlane_injective (rev : Bool) : Function.Injective (annularPlane ρ rev) := by
  rintro ⟨u,φ⟩ ⟨v,ψ⟩ e
  have hu := hρ.trans_le (annularRadius_bounds hρ rev u).1
  have hv := hρ.trans_le (annularRadius_bounds hρ rev v).1
  change fullRay (annularRadius ρ rev u) φ = fullRay (annularRadius ρ rev v) ψ at e
  have h := congrArg articlePregluingRadiusSq e
  rw [fullRay_square,fullRay_square] at h
  have E : annularRadius ρ rev u = annularRadius ρ rev v := by nlinarith
  have A := congrArg fullAngle e
  rw [fullAngle_ray hu,fullAngle_ray hv] at A
  apply Prod.ext _ A
  have eq := mul_left_cancel₀ (by positivity : 3*ρ ≠ 0) (add_left_cancel E)
  apply Subtype.ext
  cases rev <;> simpa using eq

include hρ in
theorem annularPlane_range (rev : Bool) : range (annularPlane ρ rev) = fullAnnulus ρ := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have H := annularRadius_bounds hρ rev p.1
    change articlePregluingRadiusSq (fullRay (annularRadius ρ rev p.1) p.2) ∈ Icc (ρ^2) ((4*ρ)^2)
    rw [fullRay_square]
    constructor <;> nlinarith [H.1,H.2]
  intro hx
  change articlePregluingRadiusSq x ∈ Icc (ρ^2) ((4*ρ)^2) at hx
  let r := Real.sqrt (articlePregluingRadiusSq x)
  have hl : ρ ≤ r := (Real.le_sqrt hρ.le ((sq_nonneg _).trans hx.1)).mpr hx.1
  have hu : r ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩
  let t := (r-ρ)/(3*ρ)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 3*ρ)).mpr (by linarith)⟩
  have E : ρ + 3*ρ*t = r := by
    unfold t
    rw [mul_div_cancel₀ _ (by positivity : 3*ρ ≠ 0)]
    ring
  have H : fullRay r (fullAngle x) = x := fullRay_angle x
  cases rev
  · exact ⟨(⟨t,ht⟩,fullAngle x),by simp [annularPlane,annularRadius,E,H]⟩
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    exact ⟨(⟨1-t,ht'⟩,fullAngle x),by simp [annularPlane,annularRadius,E,H]⟩

def fullTailHeight (χ : ℝ → ℝ) (a k b c d : ℝ) (B : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :=
  fullPoint χ a k b c B (fullCut χ a k b c d (Real.sqrt (articlePregluingRadiusSq x))
    (fullAngle x),fullAngle x) 2

def fullInterpolant (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (d : ℝ) :=
  articlePregluingThreeStageInterpolation ρ (fullTailHeight χ a k b c d B)
    (articlePregluingPlateauGraph d (Function.uncurry B) gap) (outer d)

def annularMap (ρ : ℝ) (rev : Bool) (f : ℝ × ℝ → ℝ) (p : fullCylinder) :=
  articlePregluingVerticalGraphPoint f (annularPlane ρ rev p)

theorem annularMap_range (hρ : 0 < ρ) (rev : Bool) (f : ℝ × ℝ → ℝ) :
    range (annularMap ρ rev f) = articlePregluingVerticalGraphPoint f '' fullAnnulus ρ := by
  rw [← annularPlane_range hρ rev,← range_comp]
  rfl

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hd : |d| = 1)
    (B : ℝ → ℝ → ℝ) (hB : Continuous (Function.uncurry B))
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)

theorem fullTail_ray (χ : ℝ → ℝ) (a k b c d : ℝ) {r : ℝ} (hp : 0 < r) (φ : Real.Angle) :
    fullTailHeight χ a k b c d B (fullRay r φ) =
      fullPoint χ a k b c B (fullCut χ a k b c d r φ,φ) 2 := by
  simp only [fullTailHeight,fullRay_square,Real.sqrt_sq hp.le,fullAngle_ray hp]

include hc he hs hn hm ha hk hb hr hd hB in
theorem fullInterpolant_embedding (rev : Bool)
    (hg : ContinuousOn gap (fullAnnulus ρ)) (ho : ContinuousOn (outer d) (fullAnnulus ρ)) :
    IsClosedEmbedding (annularMap ρ rev (fullInterpolant χ a k b c ρ B gap outer d)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  let r := fun p : fullCylinder => annularRadius ρ rev p.1
  let X := annularPlane ρ rev
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hrr : Continuous r := by
    cases rev <;> simp only [r,annularRadius,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hX : Continuous X := by
    change Continuous (fun p : fullCylinder => fullRay (r p) p.2)
    unfold fullRay
    fun_prop
  have hmem (p) : X p ∈ fullAnnulus ρ := by
    rw [← annularPlane_range hp rev]
    exact mem_range_self p
  let s := fun p : fullCylinder => fullCut χ a k b c d (r p) p.2
  have hS : Continuous s := fullCut_joint hc he hs hn hm ha hk hb hr hd r Prod.snd hrr
    continuous_snd (fun p => annularRadius_bounds hp rev p.1)
  have ht : Continuous (fun p => fullTailHeight χ a k b c d B (X p)) := by
    have E (p : fullCylinder) :
        fullTailHeight χ a k b c d B (X p) = a*s p +
        Function.uncurry B (fullRay (a*Real.cosh (s p)) p.2) +
          (a*Real.cosh (s p) - r p)*Real.sinh (s p) := by
      have hwin := annularRadius_bounds hp rev p.1
      have e := (fullCut_spec hc he hs hn hm ha hk hb (hr.trans hwin.1) hd p.2).2.1
      have H := full_vertical χ a k b c (s p) p.2.toReal B
      rw [← fullRadius_coe] at H
      simp only [fullLift,Real.Angle.coe_toReal,ray,← Real.Angle.cos_coe p.2.toReal,
        ← Real.Angle.sin_coe p.2.toReal] at H
      change fullRadius χ a k b c (s p,p.2) = r p at e
      rw [e] at H
      exact (fullTail_ray B χ a k b c d (hp.trans_le hwin.1) p.2).trans H
    simp_rw [E]
    unfold fullRay
    fun_prop
  have hw (u v : ℝ) : Continuous (fun p => articlePregluingRadialWeight u v (X p)) :=
    articlePregluingRadialWeight_contDiff.continuous.comp hX
  have hpl : Continuous (fun p => articlePregluingPlateauGraph d (Function.uncurry B) gap (X p)) :=
    (hB.comp hX).add (continuous_const.mul (hg.comp_continuous hX hmem))
  let F := fullInterpolant χ a k b c ρ B gap outer d
  have hF : Continuous (fun p => F (X p)) :=
    ((hw ρ (2*ρ)).mul ht).add ((continuous_const.sub (hw ρ (2*ρ))).mul
      (((hw (3*ρ) (4*ρ)).mul hpl).add ((continuous_const.sub (hw (3*ρ) (4*ρ))).mul
        (ho.comp_continuous hX hmem))))
  have hc' : Continuous (annularMap ρ rev F) := by
    change Continuous (fun p => articlePregluingVerticalGraphPoint F (X p))
    unfold articlePregluingVerticalGraphPoint
    exact ((hX.fst.smul continuous_const).add (hX.snd.smul continuous_const)).add
      (hF.smul continuous_const)
  apply hc'.isClosedEmbedding
  intro p q e
  apply annularPlane_injective hp rev
  simpa only [annularMap,articlePregluingVerticalGraphProjection_point] using
    congrArg articlePregluingVerticalGraphProjection e

include hc he hs hn hm ha hk hb hr hd in
theorem fullInner_seam (φ : Real.Angle) :
    articlePregluingVerticalGraphPoint (fullInterpolant χ a k b c ρ B gap outer d) (fullRay ρ φ) =
      fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hxy := fullCut_projection hc he hs hn hm ha hk hb hr hd B φ
  have hz : fullInterpolant χ a k b c ρ B gap outer d (fullRay ρ φ) =
      fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ) 2 := by
    unfold fullInterpolant
    rw [articlePregluingThreeStageInterpolation_eq_inner hp _ _ _ _ (by rw [fullRay_square]; nlinarith),
      articlePregluingInnerInterpolation_eq_tail hp _ _ _ (fullRay_square _ _).le]
    exact fullTail_ray B χ a k b c d hp φ
  ext i
  fin_cases i
  · exact (articlePregluingVerticalGraphPoint_coord0 _ _).trans (congrArg Prod.fst hxy.symm)
  · exact (articlePregluingVerticalGraphPoint_coord1 _ _).trans (congrArg Prod.snd hxy.symm)
  · exact (articlePregluingVerticalGraphPoint_coord2 _ _).trans hz

include hc he hs hn hm ha hk hb hr hd in
theorem fullCore_inter_annulus (rev : Bool) :
    range (fullCoreMap χ a k b c ρ B) ∩
      range (annularMap ρ rev (fullInterpolant χ a k b c ρ B gap outer d)) =
      range (fun φ => fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ)) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  rw [annularMap_range hp]
  ext X
  constructor
  · rintro ⟨⟨p,ep⟩,x,hx,rfl⟩
    have H := congrArg articlePregluingVerticalGraphProjection ep
    rw [fullCoreMap,full_projection,articlePregluingVerticalGraphProjection_point] at H
    subst x
    have h := hx.1
    rw [fullRay_square] at h
    have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
    have hrp := (full_domain_bounds hc he hs hn hm ha hk hb hsize (R := 5/2*ρ) rfl p.property).1
    have hle : fullRadius χ a k b c p.val ≤ ρ := p.property
    have E : fullRadius χ a k b c p.val = ρ := by nlinarith
    rw [E]
    exact ⟨_,(fullInner_seam hc he hs hn hm ha hk hb hr hd B gap outer p.val.2).symm⟩
  · rintro ⟨φ,rfl⟩
    refine ⟨⟨⟨_,(fullCut_spec hc he hs hn hm ha hk hb hr hd φ).2.1.le⟩,rfl⟩,
      fullRay ρ φ,?_,fullInner_seam hc he hs hn hm ha hk hb hr hd B gap outer φ⟩
    change articlePregluingRadiusSq (fullRay ρ φ) ∈ Icc (ρ^2) ((4*ρ)^2)
    rw [fullRay_square]
    exact ⟨le_rfl,by nlinarith⟩

variable {R α : ℝ}
    (hgraph : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0)
    (hmatch : R = 5/2*ρ)
    (hka : a * |k| ≤ 1/8) (hβ : (|b|+|c|)*R ≤ a/64)

include hc he hs hn hm ha hk hb hr hgraph hM hz hmatch hka hβ in
theorem fullInterpolant_order (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ)
    (hg : 0 < gap x)
    (ho : (3*ρ)^2 ≤ articlePregluingRadiusSq x → outer (-1) x < outer 1 x) :
    fullInterpolant χ a k b c ρ B gap outer (-1) x <
      fullInterpolant χ a k b c ρ B gap outer 1 x := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hplate : articlePregluingPlateauGraph (-1) (Function.uncurry B) gap x <
      articlePregluingPlateauGraph 1 (Function.uncurry B) gap x := by
    unfold articlePregluingPlateauGraph
    linarith
  have hout : articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph (-1) (Function.uncurry B) gap) (outer (-1)) x <
      articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph 1 (Function.uncurry B) gap) (outer 1) x := by
    rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h | h
    · rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h,
        articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h]
      exact hplate
    · exact blend_order hplate (ho h)
  unfold fullInterpolant
  rcases le_total ((2*ρ)^2) (articlePregluingRadiusSq x) with h | h
  · rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h,
      articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h]
    exact hout
  · have hr' : Real.sqrt (articlePregluingRadiusSq x) ∈ Icc ρ (2*ρ) :=
      ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans hx.1)).mpr hx.1,
        (Real.sqrt_le_iff).mpr ⟨by positivity,h⟩⟩
    apply blend_order _ hout
    let φ := fullAngle x
    let r := Real.sqrt (articlePregluingRadiusSq x)
    let s := fullCut χ a k b c (-1) r φ
    let t := fullCut χ a k b c 1 r φ
    have hl := hr.trans hr'.1
    have hst : s < t := (full_interval hc he hs hn hm ha hk hb hl φ).1
    have es : fullRadius χ a k b c (s,φ) = r :=
      (fullCut_spec hc he hs hn hm ha hk hb hl (d := -1) (by norm_num) φ).2.1
    have et : fullRadius χ a k b c (t,φ) = r :=
      (fullCut_spec hc he hs hn hm ha hk hb hl abs_one φ).2.1
    have hw (u : ℝ) (eu : fullRadius χ a k b c (u,φ) = r) : a*Real.cosh u < R := by
      have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
      have hu : r ≤ 2*ρ := hr'.2
      linarith [(abs_le.mp (full_radius_error hc he hs hn hm ha hk hb u φ)).1]
    have e : forcedRadius false χ a k b c φ.toReal t = forcedRadius false χ a k b c φ.toReal s := by
      rw [← fullRadius_coe,← fullRadius_coe,Real.Angle.coe_toReal,es,et]
    have H := full_height_order hc he hs hn hm ha hk hb B hgraph hM hz hka hβ hst
      (hw s es) (hw t et) e
    simp only [fullLift,Real.Angle.coe_toReal] at H
    exact H

def fullExtendedMap (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :=
  let f := fullInterpolant χ a k b c ρ B gap outer
  appendRect (appendRect (annularMap ρ true (f (-1))) (fullCylinderMap χ a k b c ρ B))
    (annularMap ρ false (f 1))

def fullExtendedPatch (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :=
  let f := fullInterpolant χ a k b c ρ B gap outer
  range (fullCoreMap χ a k b c ρ B) ∪
    articlePregluingVerticalGraphPoint (f 1) '' fullAnnulus ρ ∪
    articlePregluingVerticalGraphPoint (f (-1)) '' fullAnnulus ρ

include hc he hs hn hm ha hk hb hr hgraph hM hz hmatch hka hβ hB in
theorem fullExtended_geometry (hg : ContinuousOn gap (fullAnnulus ρ))
    (ho : ∀ d : ℝ, |d| = 1 → ContinuousOn (outer d) (fullAnnulus ρ))
    (hpG : ∀ x ∈ fullAnnulus ρ, 0 < gap x)
    (hpO : ∀ x ∈ fullAnnulus ρ, (3*ρ)^2 ≤ articlePregluingRadiusSq x →
      outer (-1) x < outer 1 x) :
    IsClosedEmbedding (fullExtendedMap χ a k b c ρ B gap outer) ∧
    range (fullExtendedMap χ a k b c ρ B gap outer) =
      fullExtendedPatch χ a k b c ρ B gap outer := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  let f := fullInterpolant χ a k b c ρ B gap outer
  let F := annularMap ρ true (f (-1))
  let G := fullCylinderMap χ a k b c ρ B
  let H := annularMap ρ false (f 1)
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hd : |(-1:ℝ)| = 1 := by norm_num
  have hf := fullInterpolant_embedding hc he hs hn hm ha hk hb hr hd B hB gap outer
    true hg (ho _ hd)
  have hh := fullInterpolant_embedding hc he hs hn hm ha hk hb hr abs_one B hB gap outer
    false hg (ho _ abs_one)
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  obtain ⟨hG,eg⟩ := fullCylinder_geometry hc he hs hn hm ha hk hb hr B
    (fullCore_embedding hc he hs hn hm ha hk hb B hgraph hM hz hsize hmatch hka hβ)
  have el : startEdge G = fun φ => fullPoint χ a k b c B (fullCut χ a k b c (-1) ρ φ,φ) :=
    funext fun φ => fullCylinder_end B χ a k b c ρ (-1) ⟨0,by simp⟩ φ (.inl ⟨rfl,rfl⟩)
  have eu : endEdge G = fun φ => fullPoint χ a k b c B (fullCut χ a k b c 1 ρ φ,φ) :=
    funext fun φ => fullCylinder_end B χ a k b c ρ 1 ⟨1,by simp⟩ φ (.inr ⟨rfl,rfl⟩)
  have hl : endEdge F = startEdge G := by
    rw [el]
    funext φ
    simpa [endEdge,F,f,annularMap,annularPlane,annularRadius] using
      fullInner_seam hc he hs hn hm ha hk hb hr hd B gap outer φ
  have hu : endEdge G = startEdge H := by
    rw [eu]
    funext φ
    simpa [startEdge,H,f,annularMap,annularPlane,annularRadius] using
      (fullInner_seam hc he hs hn hm ha hk hb hr abs_one B gap outer φ).symm
  have hi : range G ∩ range F = range (startEdge G) := by
    rw [el]
    unfold G
    rw [eg]
    exact fullCore_inter_annulus hc he hs hn hm ha hk hb hr hd B gap outer true
  have hj : range G ∩ range H = range (endEdge G) := by
    rw [eu]
    unfold G
    rw [eg]
    exact fullCore_inter_annulus hc he hs hn hm ha hk hb hr abs_one B gap outer false
  have sep : Disjoint (range F) (range H) := by
    unfold F H
    rw [annularMap_range hp,annularMap_range hp]
    apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨z,_,E⟩
    have e := congrArg articlePregluingVerticalGraphProjection E
    simp only [articlePregluingVerticalGraphProjection_point] at e
    subst z
    have h := congrArg (fun p : ExteriorAmbient => p 2) E
    simp only [articlePregluingVerticalGraphPoint_coord2] at h
    exact (fullInterpolant_order hc he hs hn hm ha hk hb hr B gap outer hgraph hM hz
      hmatch hka hβ x hx (hpG x hx) (hpO x hx)).ne h.symm
  obtain ⟨h,eq⟩ := triple_geometry F G H hf hG hh hl hu hi hj sep
  unfold F G H at eq
  rw [eg,annularMap_range hp,annularMap_range hp] at eq
  exact ⟨h,eq⟩

theorem fullExtended_ends (χ : ℝ → ℝ) (a k b c : ℝ) (hp : 0 < ρ) :
    startEdge (fullExtendedMap χ a k b c ρ B gap outer) =
      (fun φ => articlePregluingVerticalGraphPoint (outer (-1)) (fullRay (4*ρ) φ)) ∧
    endEdge (fullExtendedMap χ a k b c ρ B gap outer) =
      (fun φ => articlePregluingVerticalGraphPoint (outer 1) (fullRay (4*ρ) φ)) := by
  have value (d : ℝ) (φ : Real.Angle) :
      articlePregluingVerticalGraphPoint (fullInterpolant χ a k b c ρ B gap outer d)
        (fullRay (4*ρ) φ) = articlePregluingVerticalGraphPoint (outer d) (fullRay (4*ρ) φ) := by
    unfold articlePregluingVerticalGraphPoint fullInterpolant
    rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _
      (by rw [fullRay_square]; nlinarith),
      articlePregluingOuterInterpolation_eq_outer hp _ _ _ (fullRay_square _ _).ge]
  unfold fullExtendedMap
  dsimp only
  rw [(append_edges _ _).1,(append_edges _ _).1,(append_edges _ _).2]
  constructor <;> funext φ
  · change articlePregluingVerticalGraphPoint _ (fullRay (ρ+3*ρ*(1-0)) φ) = _
    rw [show ρ+3*ρ*(1-0) = 4*ρ by ring]
    exact value (-1) φ
  · change articlePregluingVerticalGraphPoint _ (fullRay (ρ+3*ρ*1) φ) = _
    rw [show ρ+3*ρ*1 = 4*ρ by ring]
    exact value 1 φ

theorem eventually_full_extended (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a b c α : ℝ) (B : ℝ → ℝ → ℝ),
    0 < a → a ≤ K*t → |b|+|c| ≤ K*a →
    ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) →
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    ∀ (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ),
    Continuous (Function.uncurry B) →
    ContinuousOn gap (fullAnnulus ρ) →
    (∀ d : ℝ, |d| = 1 → ContinuousOn (outer d) (fullAnnulus ρ)) →
    (∀ x ∈ fullAnnulus ρ, 0 < gap x) →
    (∀ x ∈ fullAnnulus ρ, (3*ρ)^2 ≤ articlePregluingRadiusSq x → outer (-1) x < outer 1 x) →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient B
    let P := fullExtendedPatch χ a k b c ρ B gap outer
    let F := fullExtendedMap χ a k b c ρ B gap outer
    IsClosedEmbedding F ∧ range F = P ∧ IsPathConnected P ∧ IsCompact P := by
  filter_upwards [eventually_full_bounds K hK] with t H
  intro R ρ χ hc he hs hn hm a b c α B ha haw hca hgraph hM hz gap outer hB hg ho hpG hpO k P F
  obtain ⟨hk,hb,hr,hM',hka,hca'⟩ := H a b c α B ha haw hca hgraph hM
  obtain ⟨emb,eq⟩ := fullExtended_geometry hc he hs hn hm ha hk hb hr B hB gap outer
    hgraph hM' hz rfl hka hca' hg ho hpG hpO
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  change range F = P at eq
  refine ⟨emb,eq,?_⟩
  rw [← eq]
  exact ⟨isPathConnected_range emb.continuous,isCompact_range emb.continuous⟩

end SteklovLean.Realization.Finite.BridgeScale
