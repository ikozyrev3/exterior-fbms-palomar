module

public import SteklovLean.Realization.Finite.ArticleBridgeNormalPieces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! One continuous unit normal on a whole half bridge in the sphere chart: upward on
the upper collar and downward on the lower one. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

theorem unitNormalOn.sign {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    (h : unitNormalOn M ν) {d : ℝ} (hd : |d| = 1) : unitNormalOn M (fun x => d • ν x) := by
  rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl
  · simpa only [one_smul] using h
  · simpa only [neg_smul,one_smul] using h.neg

/-- The upward unit normal of the graph of `h` over the half collar, in the sphere chart. -/
def upNormal (ρ : ℝ) (h : Plane → ℝ) (x : Plane) : ExteriorAmbient :=
  unitCross (fderivWithin ℝ (chartGraph h) (halfCollar ρ) x)

/-- Transport of a continuous unit normal by a linear isometry. -/
theorem unitNormalOn.isometry {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    (h : unitNormalOn M ν) (T : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    ∃ μ, unitNormalOn (T '' M) μ ∧ ∀ x ∈ M, μ (T x) = T (ν x) := by
  have emb : IsEmbedding (M.domRestrict T) :=
    T.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  obtain ⟨μ,hμ,val⟩ := h.conformal emb
    (D := fun _ => (T.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient))
    (fun x _ => T.toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt) continuousOn_const
    (c := fun _ => 1) (fun _ _ => one_pos)
    (fun x _ u w => by rw [one_mul]; exact T.inner_map_map u w)
  refine ⟨μ,hμ,fun x hx => (val x hx).trans ?_⟩
  change ‖T (ν x)‖⁻¹ • T (ν x) = T (ν x)
  rw [T.norm_map,(h.2 x hx).1,inv_one,one_smul]

/-- At the outer edge the upward collar normal is the normal of the sheet graph. -/
theorem collar_outer_unitCross {ρ : ℝ} (hρ : 0 < ρ) (hsmall : 4*ρ < 1) {tail plateau outer : Plane → ℝ}
    {x : Plane} (hx : x ∈ halfCollar ρ) (hcut : articlePregluingRadiusSq x = (4*ρ)^2)
    (hpl : ContDiffAt ℝ 6 plateau x) (ho : ContDiffAt ℝ 6 outer x) :
    let h := articlePregluingThreeStageInterpolation ρ tail plateau outer
    chartGraph h x = chartGraph outer x ∧
      upNormal ρ h x = unitCross (fderiv ℝ (chartGraph outer) x) := by
  intro h
  have x1 : x.1 < 1 := by
    unfold articlePregluingRadiusSq at hcut
    nlinarith [sq_nonneg x.2]
  have reg := (graph_chart_regular ho x1).1
  change ContDiffAt ℝ 6 (chartGraph outer) x at reg
  have DG := (reg.differentiableAt (by norm_num)).hasFDerivAt
  have oc : ContinuousWithinAt outer (halfCollar ρ) x := ho.continuousAt.continuousWithinAt
  obtain ⟨h0,h1⟩ := collar_outer_contact (K := halfCollar ρ) (tail := tail) hρ hcut
    (hpl.continuousAt.continuousWithinAt.isBigO_one ℝ) (oc.isBigO_one ℝ)
  have hden : sphereChartDenom (articlePregluingVerticalGraphPoint outer x) ≠ 0 := by
    apply ne_of_gt
    unfold sphereChartDenom
    rw [articlePregluingVerticalGraphPoint_coord0]
    nlinarith [sq_nonneg ‖articlePregluingVerticalGraphPoint outer x‖]
  have h3 := chartGraph_contact h0 h1 oc hden
  have ev : chartGraph h x = chartGraph outer x := by
    have h0' : h x = outer x := h0
    unfold chartGraph articlePregluingVerticalGraphPoint
    rw [h0']
  refine ⟨ev,?_⟩
  have DW : HasFDerivWithinAt (chartGraph h) (fderiv ℝ (chartGraph outer) x) (halfCollar ρ) x := by
    have h4 := DG.hasFDerivWithinAt (s := halfCollar ρ)
    refine HasFDerivWithinAt.of_isLittleO ((h3.add h4.isLittleO).congr_left fun y => ?_)
    rw [ev]
    abel
  unfold upNormal
  rw [DW.fderivWithin (halfCollar_uniqueDiff hρ x hx)]

/-- The same at an outer edge point, when the sheet height is known on the half annulus. -/
theorem collar_outer_unitCross_within {ρ : ℝ} (hρ : 0 < ρ) (hsmall : 4*ρ < 1)
    {tail plateau outer H : Plane → ℝ} {x : Plane} (hx : x ∈ halfCollar ρ)
    (hcut : articlePregluingRadiusSq x = (4*ρ)^2) (hpl : collarRegular ρ plateau)
    (hH : ContDiffAt ℝ 6 H x) (e : outer =ᶠ[𝓝[halfAnnulus ρ] x] H) :
    let h := articlePregluingThreeStageInterpolation ρ tail plateau outer
    chartGraph h x = chartGraph H x ∧ upNormal ρ h x = unitCross (fderiv ℝ (chartGraph H) x) := by
  intro h
  obtain ⟨Pl,hPl,ePl⟩ := hpl x hx
  let h' := articlePregluingThreeStageInterpolation ρ tail Pl H
  obtain ⟨h1,h2⟩ := collar_outer_unitCross (tail := tail) hρ hsmall hx hcut hPl hH
  have big : ∀ᶠ y in 𝓝[halfCollar ρ] x, (3*ρ)^2 < articlePregluingRadiusSq y :=
    (radiusSq_continuous.continuousAt.eventually_const_lt (by rw [hcut]; nlinarith)).filter_mono
      nhdsWithin_le_nhds
  have ev : chartGraph h =ᶠ[𝓝[halfCollar ρ] x] chartGraph h' := by
    filter_upwards [big,ePl,(eventually_nhdsWithin_iff.mp e).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with y hy hpy hy' hyc
    have h3 := hy' (halfCollar_outer hρ hyc hy.le)
    have h4 : h y = h' y := by
      unfold h h' articlePregluingThreeStageInterpolation articlePregluingOuterInterpolation
        articlePregluingGraphBlend
      simp only [h3,hpy]
    unfold chartGraph articlePregluingVerticalGraphPoint
    rw [h4]
  refine ⟨(ev.self_of_nhdsWithin hx).trans h1,Eq.trans ?_ h2⟩
  unfold upNormal
  rw [ev.fderivWithin_eq (ev.self_of_nhdsWithin hx)]

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c R α ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |c| ≤ 1/24)
    (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hmatch : R = 5/2*ρ)
    (hr : a*(Real.cosh 1+1) ≤ ρ) (hsmall : 4*ρ < 1)

include hc he hs hn hm ha hk hb hB hM hz hmatch hr hsmall in
theorem half_bridge_normal (emb : IsClosedEmbedding (coreMap χ a k c ρ B))
    {gap : Plane → ℝ} {outer : ℝ → Plane → ℝ}
    (hpl : ∀ d : ℝ, |d| = 1 →
      collarRegular ρ (articlePregluingPlateauGraph d (Function.uncurry B) gap))
    (ho : ∀ d : ℝ, |d| = 1 → edgeRegular ρ (outer d))
    (hsep : Disjoint (collarImage ρ (interpolant χ a k c ρ B gap outer (-1)))
      (collarImage ρ (interpolant χ a k c ρ B gap outer 1))) :
    ∃ μ, unitNormalOn (extendedPatch χ a k c ρ B gap outer) μ ∧
      ∀ d : ℝ, |d| = 1 → ∀ x ∈ halfCollar ρ,
        μ (chartGraph (interpolant χ a k c ρ B gap outer d) x) =
          d • upNormal ρ (interpolant χ a k c ρ B gap outer d) x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  let H := fun d => interpolant χ a k c ρ B gap outer d
  have cemb (d : ℝ) (hd : |d| = 1) : IsClosedEmbedding (collarMap ρ (H d)) := by
    refine collarMap_embedding hρ hsmall fun x hx => ?_
    obtain ⟨Pl,hPl,ePl⟩ := hpl d hd x hx
    obtain ⟨O,hO,eO⟩ := (ho d hd).interpolation hρ (tailHeight χ a k c d B) Pl hx
    obtain ⟨G,hG,eq,_⟩ := collar_chart_extension hc he hs hn hm ha hk hb hr hd B hB hmatch hx
      hPl (fun h => (hO h).1)
    have eq' := ((interpolation_plateau_congr (tailHeight χ a k c d B) (outer d) ePl).trans
      eO).trans eq
    exact hG.continuousAt.continuousWithinAt.congr_of_eventuallyEq eq' (eq'.self_of_nhdsWithin hx)
  have col (d : ℝ) (hd : |d| = 1) := collar_unitNormal hc he hs hn hm ha hk hb B hB hmatch hr
    hsmall hd (hpl d hd) (ho d hd) (cemb d hd)
  have closed (d : ℝ) (hd : |d| = 1) : IsClosed (collarImage ρ (H d)) := by
    have : range (collarMap ρ (H d)) = collarImage ρ (H d) :=
      (image_eq_range (chartGraph (H d)) (halfCollar ρ)).symm
    rw [← this]
    exact (cemb d hd).isClosed_range
  obtain ⟨ν,hν,νval⟩ := core_unitNormal hc he hs hn hm ha hk hb B hB hM hz hmatch hr hsmall emb
  -- the core and a collar agree on the seam
  have seam (d : ℝ) (hd : |d| = 1) (x) (hx : x ∈ halfCollar ρ)
      (hX : chartGraph (H d) x ∈ forcedPatch χ a k c ρ B) :
      ν (chartGraph (H d) x) = d • upNormal ρ (H d) x := by
    obtain ⟨φ,e⟩ := core_collar_radius hc he hs hn hm ha hk hb hr B hsmall (H d) hx hX
    have hcut : articlePregluingRadiusSq x = ρ^2 := by rw [e,ray_square]
    obtain ⟨e1,e2,e3⟩ := seam_unitCross hc he hs hn hm ha hk hb B hB hmatch hr hsmall hd hx hcut
      (hpl d hd) ((col d hd).1 x hx).differentiableWithinAt
    have e1' : chartGraph (H d) x = _ := e1
    rw [e1',νval _ e2]
    exact e3
  have h1 : |(1:ℝ)| = 1 := abs_one
  have h2 : |(-1:ℝ)| = 1 := by simp
  obtain ⟨ν1,hν1,val1⟩ := (col 1 h1).2
  obtain ⟨ν2,hν2,val2⟩ := (col (-1) h2).2
  let P : Fin 3 → Set ExteriorAmbient :=
    ![forcedPatch χ a k c ρ B,collarImage ρ (H 1),collarImage ρ (H (-1))]
  let V : Fin 3 → ExteriorAmbient → ExteriorAmbient :=
    ![ν,fun x => (1:ℝ) • ν1 x,fun x => (-1:ℝ) • ν2 x]
  have hP : ∀ j, IsClosed (P j) := by
    intro j
    fin_cases j
    · change IsClosed (forcedPatch χ a k c ρ B)
      rw [← coreMap_range]
      exact emb.isClosed_range
    · exact closed 1 h1
    · exact closed (-1) h2
  have hV : ∀ j, unitNormalOn (P j) (V j) := by
    intro j
    fin_cases j
    · exact hν
    · exact hν1.sign h1
    · exact hν2.sign h2
  have c1 : ∀ X ∈ P 0, X ∈ P 1 → V 0 X = V 1 X := by
    rintro _ hX ⟨x,hx,rfl⟩
    exact (seam 1 h1 x hx hX).trans (congrArg ((1:ℝ) • ·) (val1 x hx).symm)
  have c2 : ∀ X ∈ P 0, X ∈ P 2 → V 0 X = V 2 X := by
    rintro _ hX ⟨x,hx,rfl⟩
    exact (seam (-1) h2 x hx hX).trans (congrArg ((-1:ℝ) • ·) (val2 x hx).symm)
  have c3 : ∀ X ∈ P 1, X ∈ P 2 → V 1 X = V 2 X := fun X a b =>
    (disjoint_left.mp hsep b a).elim
  obtain ⟨μ,hμ,val⟩ := unitNormalOn_glue hP V hV (by
    intro i j X hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact c1 X hi hj
    · exact c2 X hi hj
    · exact (c1 X hj hi).symm
    · rfl
    · exact c3 X hi hj
    · exact (c2 X hj hi).symm
    · exact (c3 X hj hi).symm
    · rfl)
  have un : (⋃ j, P j) = extendedPatch χ a k c ρ B gap outer := by
    ext X
    simp only [mem_iUnion,Fin.exists_fin_succ,extendedPatch,mem_union]
    simp [P,H,or_assoc]
  rw [un] at hμ
  refine ⟨μ,hμ,fun d hd x hx => ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl
  · exact (val 1 _ ⟨x,hx,rfl⟩).trans (congrArg ((1:ℝ) • ·) (val1 x hx))
  · exact (val 2 _ ⟨x,hx,rfl⟩).trans (congrArg ((-1:ℝ) • ·) (val2 x hx))

end SteklovLean.Realization.Finite.BridgeScale
