module

public import SteklovLean.Realization.Finite.ArticleForcedTailSeparation

@[expose] public section

/-! Joint continuity in angle and radius up to the boundary of the
half-annulus, and embeddedness of the interpolated half-collars. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

theorem half_angle_continuousAt {x : ℝ × ℝ} (hx : 0 ≤ x.1)
    (hp : 0 < articlePregluingRadiusSq x) : ContinuousAt articlePregluingHalfAngle x := by
  rcases lt_trichotomy x.2 0 with h | h | h
  · have H : ContinuousAt (fun y : ℝ × ℝ => -(Real.pi/2) - Real.arctan (y.1/y.2)) x :=
      continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd h.ne))
    apply H.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [articlePregluingHalfAngle,hy,not_lt.mpr (le_of_lt hy)]
  · have h1 : 0 < x.1 := by
      unfold articlePregluingRadiusSq at hp
      nlinarith
    have H : ContinuousAt (fun y : ℝ × ℝ => Real.arctan (y.2/y.1)) x :=
      Real.continuous_arctan.continuousAt.comp (continuousAt_snd.div continuousAt_fst h1.ne')
    apply H.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h1)] with y hy
    exact articlePregluingHalfAngle_eq_arctan_of_firstCoord_pos hy
  · have H : ContinuousAt (fun y : ℝ × ℝ => Real.pi/2 - Real.arctan (y.1/y.2)) x :=
      continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd h.ne'))
    apply H.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [articlePregluingHalfAngle,hy]

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ sign : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hsg : |sign| = 1)

include hc he hs hn hm ha hk hb hr hsg in
theorem tailParam_joint {T : Type} [TopologicalSpace T] (r φ : T → ℝ)
    (hrr : Continuous r) (hφ : Continuous φ)
    (hwindow : ∀ x, r x ∈ Icc ρ (4*ρ)) (hangle : ∀ x, |φ x| ≤ Real.pi/2) :
    Continuous (fun x => tailParam χ a k c sign (r x) (φ x)) := by
  let s := fun x => tailParam χ a k c sign (r x) (φ x)
  let U := (4*ρ + a/2)/a
  have spec (x : T) := tailParam_spec hc he hs hn hm ha hk hb
    (hr.trans (hwindow x).1) hsg (hangle x)
  have hbound (x : T) : sign*s x ∈ Icc 1 U := by
    refine ⟨(spec x).1.le,?_⟩
    have hdev := forced_deviation hc he hs hn hm ha hk hb (s x) (hangle x)
    have heq : forcedFactor χ a k c (s x) (φ x) = r x := (spec x).2.1
    rw [heq] at hdev
    have hsign : Real.cosh (sign*s x) = Real.cosh (s x) := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsg with H | H <;> simp [H]
    have hle : sign*s x ≤ Real.cosh (s x) := by
      rw [← hsign]
      exact (Real.self_le_sinh_iff.mpr (by linarith [show 1 < sign*s x from (spec x).1])).trans
        (Real.sinh_lt_cosh _).le
    apply (le_div_iff₀ ha).mpr
    linarith [mul_le_mul_of_nonneg_left hle ha.le,(abs_le.mp hdev).1,(hwindow x).2]
  let f := fun x => (⟨sign*s x,hbound x⟩ : Icc 1 U)
  have hsq : sign * sign = 1 := by nlinarith [sq_abs sign]
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    let g := fun z : T × Icc 1 U =>
      forcedRadius true χ a k 0 c (φ z.1) (sign*z.2.val)
    have hg : Continuous g := (forced_radius_smooth hc true a k 0 c).continuous.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
        (hφ.comp continuous_fst))
    have hgraph : Function.graph f = {z : T × Icc 1 U | g z = r z.1} := by
      ext z
      rcases z with ⟨x,t⟩
      simp only [Function.mem_graph,mem_ofPred_eq]
      constructor
      · intro h
        subst t
        change forcedFactor χ a k c (sign * (sign * s x)) (φ x) = r x
        rw [← mul_assoc,hsq,one_mul]
        exact (spec x).2.1
      · intro h
        have heq : sign*t.val = s x := (spec x).2.2 _ (by
          rw [← mul_assoc,hsq,one_mul]; linarith [t.property.1]) h
        apply Subtype.ext
        change sign * s x = t.val
        rw [← heq,← mul_assoc,hsq,one_mul]
    rw [hgraph]
    exact isClosed_eq hg (hrr.comp continuous_fst)
  have heq : s = fun x => sign * (f x).val := by
    funext x
    change s x = sign * (sign * s x)
    rw [← mul_assoc,hsq,one_mul]
  change Continuous s
  rw [heq]
  exact continuous_const.mul (continuous_subtype_val.comp hf)

theorem halfCollar_compact (ρ : ℝ) : IsCompact (halfCollar ρ) := by
  have hrad : Continuous articlePregluingRadiusSq := by
    unfold articlePregluingRadiusSq
    fun_prop
  apply ((isCompact_Icc (a := (0 : ℝ)) (b := 4*|ρ|)).prod
    (isCompact_Icc (a := -(4*|ρ|)) (b := 4*|ρ|))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter (isClosed_Icc.preimage hrad)
  intro x hx
  have h := hx.2.2
  unfold articlePregluingRadiusSq at h
  have h' : 0 ≤ 4*|ρ| := by positivity
  have heq : (4*|ρ|)^2 = (4*ρ)^2 := by rw [mul_pow,sq_abs,mul_pow]
  exact ⟨⟨hx.1,by nlinarith [sq_nonneg x.2]⟩,by
    rw [mem_Icc,← abs_le]
    nlinarith [sq_abs x.2,sq_nonneg x.1]⟩

theorem radius_cont : Continuous (fun x : ℝ × ℝ => Real.sqrt (articlePregluingRadiusSq x)) := by
  unfold articlePregluingRadiusSq
  fun_prop

variable (B : ℝ → ℝ → ℝ) (hB : Continuous (Function.uncurry B))

include hc he hs hn hm ha hk hb hr hsg hB in
theorem tailHeight_continuous :
    ContinuousOn (tailHeight χ a k c sign B) (halfCollar ρ) := by
  let T := halfCollar ρ
  let r := fun x : T => Real.sqrt (articlePregluingRadiusSq x.val)
  let φ := fun x : T => articlePregluingHalfAngle x.val
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x =>
    (half_angle_continuousAt x.property.1
      ((sq_pos_of_pos hp).trans_le x.property.2.1)).comp continuous_subtype_val.continuousAt
  have hwindow (x : T) : r x ∈ Icc ρ (4*ρ) :=
    ⟨(Real.le_sqrt hp.le ((sq_nonneg _).trans x.property.2.1)).mpr x.property.2.1,
      (Real.sqrt_le_iff).mpr ⟨by positivity,x.property.2.2⟩⟩
  let s := fun x : T => tailParam χ a k c sign (r x) (φ x)
  have hs' : Continuous s := tailParam_joint hc he hs hn hm ha hk hb hr hsg r φ
    (radius_cont.comp continuous_subtype_val) hφ hwindow (fun x => half_angle_bound x.property.1)
  have hraw := (articleHalfBridgeRaw_continuous_joint a k B hB).comp (hs'.prodMk hφ)
  have hforce := (force_height_smooth hc a 0 c).continuous.comp (hs'.prodMk hφ)
  have ht : Continuous (fun x => Real.tanh (s x)) := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp hs').div (Real.continuous_cosh.comp hs')
      (fun x => (Real.cosh_pos _).ne')
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : T => forcedHalf χ a k c B (s x) (φ x) 2)
  simp only [forcedHalf,forceVector,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    articleBridgeNormal_coord2]
  exact ((PiLp.continuous_apply 2 _ _).comp hraw).add (hforce.mul ht)

theorem chart_denom_pos (hρ : 0 < ρ) (hsmall : 4*ρ < 1)
    (f : ℝ × ℝ → ℝ) (x : halfCollar ρ) :
    0 < sphereChartDenom (articlePregluingVerticalGraphPoint f x.val) := by
  have h := x.property.2.2
  unfold articlePregluingRadiusSq at h
  have h1 : x.val.1 < 1 := by nlinarith [sq_nonneg x.val.2]
  unfold sphereChartDenom
  rw [articlePregluingVerticalGraphPoint_coord0]
  linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint f x.val‖]

def collarMap (ρ : ℝ) (f : ℝ × ℝ → ℝ) (x : halfCollar ρ) : ExteriorAmbient :=
  sphereChart (articlePregluingVerticalGraphPoint f x.val)

theorem collarMap_embedding (hρ : 0 < ρ) (hsmall : 4*ρ < 1)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (halfCollar ρ)) :
    IsClosedEmbedding (collarMap ρ f) := by
  let _ : CompactSpace (halfCollar ρ) := isCompact_iff_compactSpace.mp (halfCollar_compact ρ)
  let g := fun x : halfCollar ρ => articlePregluingVerticalGraphPoint f x.val
  have hg : IsEmbedding g :=
    articlePregluingVerticalGraphPoint_restrict_isEmbedding_of_continuousOn _ hf
  have H : Continuous (collarMap ρ f) := continuous_iff_continuousAt.mpr fun x =>
    (sphereChart_contDiffAt_of_denom_ne (g x) (chart_denom_pos hρ hsmall f x).ne').continuousAt.comp
      (f := g) (hg.continuous.continuousAt (x := x))
  apply H.isClosedEmbedding
  intro x y h
  have heq := congrArg sphereChartInverse h
  unfold collarMap at heq
  rw [sphereChartInverse_leftInverse_of_denom_pos _ (chart_denom_pos hρ hsmall f x),
    sphereChartInverse_leftInverse_of_denom_pos _ (chart_denom_pos hρ hsmall f y)] at heq
  exact hg.injective heq


/-- The literal charted union of the forced half bridge and both
interpolations out to radius 4ρ. -/
def extendedPatch (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) :=
  forcedPatch χ a k c ρ B ∪ collarImage ρ (interpolant χ a k c ρ B gap outer 1) ∪
    collarImage ρ (interpolant χ a k c ρ B gap outer (-1))


end SteklovLean.Realization.Finite.BridgeScale
