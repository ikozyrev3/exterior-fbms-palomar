module

public import SteklovLean.Realization.Finite.ArticleFullCoreNormal
public import SteklovLean.Realization.Finite.ArticleFullTailNormal
public import SteklovLean.Realization.Finite.ArticleHalfBridgeNormal

@[expose] public section

/-! The continuous unit normal of a full bridge. On its two collars it is the upward and
the downward normal of the collar graph. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c R α ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hmatch : R = 5/2*ρ)
    (hr : a*(Real.cosh 1+1) ≤ ρ)

include hc he hs hn hm ha hk hb hB hM hz hmatch hr in
theorem full_bridge_normal (emb : IsClosedEmbedding (fullCoreMap χ a k b c ρ B))
    {gap : ℝ × ℝ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ}
    (hpl : ∀ d : ℝ, |d| = 1 →
      annularRegular ρ (articlePregluingPlateauGraph d (Function.uncurry B) gap))
    (ho : ∀ d : ℝ, |d| = 1 → annularRegular ρ (outer d))
    (order : ∀ x ∈ fullAnnulus ρ, fullInterpolant χ a k b c ρ B gap outer (-1) x <
      fullInterpolant χ a k b c ρ B gap outer 1 x) :
    ∃ μ, unitNormalOn (fullExtendedPatch χ a k b c ρ B gap outer) μ ∧
      ∀ d : ℝ, |d| = 1 → ∀ x ∈ fullAnnulus ρ,
        μ (flatGraph (fullInterpolant χ a k b c ρ B gap outer d) x) =
          d • flatNormal ρ (fullInterpolant χ a k b c ρ B gap outer d) x := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  let H := fun d => fullInterpolant χ a k b c ρ B gap outer d
  have col (d : ℝ) (hd : |d| = 1) := flat_unitNormal hρ
    (fullCollar_regular hc he hs hn hm ha hk hb B hB hmatch hr hd (hpl d hd) (ho d hd))
  obtain ⟨ν,hν,νval⟩ := fullCore_unitNormal hc he hs hn hm ha hk hb B hB hM hz hsize hmatch emb
  -- the core and a collar agree on the seam
  have seam (d : ℝ) (hd : |d| = 1) (x) (hx : x ∈ fullAnnulus ρ)
      (hX : flatGraph (H d) x ∈ range (fullCoreMap χ a k b c ρ B)) :
      ν (flatGraph (H d) x) = d • flatNormal ρ (H d) x := by
    obtain ⟨⟨p,hp⟩,ep⟩ := hX
    have h1 := congrArg articlePregluingVerticalGraphProjection ep
    unfold flatGraph at h1
    rw [fullCoreMap,full_projection,articlePregluingVerticalGraphProjection_point] at h1
    have h2 := (full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch hp).1
    have h3 : fullRadius χ a k b c p ≤ ρ := hp
    have hcut : articlePregluingRadiusSq x = ρ^2 := by
      have h4 := hx.1
      rw [← h1,fullRay_square] at h4 ⊢
      nlinarith
    obtain ⟨e1,e2,e3⟩ := fullSeam_unitCross (outer := outer d) hc he hs hn hm ha hk hb B hB hmatch hr hd
      (hpl d hd) hcut
    change flatGraph (H d) x = _ at e1
    rw [e1]
    exact (νval _ _ e2).trans e3
  have h1 : |(1:ℝ)| = 1 := abs_one
  have h2 : |(-1:ℝ)| = 1 := by simp
  obtain ⟨ν1,hν1,val1⟩ := (col 1 h1).2
  obtain ⟨ν2,hν2,val2⟩ := (col (-1) h2).2
  let P : Fin 3 → Set ExteriorAmbient :=
    ![range (fullCoreMap χ a k b c ρ B),flatGraph (H 1) '' fullAnnulus ρ,
      flatGraph (H (-1)) '' fullAnnulus ρ]
  let V : Fin 3 → ExteriorAmbient → ExteriorAmbient :=
    ![ν,fun x => (1:ℝ) • ν1 x,fun x => (-1:ℝ) • ν2 x]
  have hP : ∀ j, IsClosed (P j) := by
    intro j
    fin_cases j
    · exact emb.isClosed_range
    · exact (col 1 h1).1
    · exact (col (-1) h2).1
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
  have c3 : ∀ X ∈ P 1, X ∈ P 2 → V 1 X = V 2 X := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have e1 : y = x := by
      simpa only [flatGraph,articlePregluingVerticalGraphProjection_point] using
        congrArg articlePregluingVerticalGraphProjection e
    subst e1
    have e2 := congrArg (fun p : ExteriorAmbient => p 2) e
    simp only [flatGraph,articlePregluingVerticalGraphPoint_coord2] at e2
    exact ((order y hy).ne e2).elim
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
  have un : (⋃ j, P j) = fullExtendedPatch χ a k b c ρ B gap outer := by
    ext X
    simp only [mem_iUnion,Fin.exists_fin_succ,fullExtendedPatch,mem_union]
    simp [P,H,flatGraph,or_assoc]
  rw [un] at hμ
  refine ⟨μ,hμ,fun d hd x hx => ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl
  · exact (val 1 _ ⟨x,hx,rfl⟩).trans (congrArg ((1:ℝ) • ·) (val1 x hx))
  · exact (val 2 _ ⟨x,hx,rfl⟩).trans (congrArg ((-1:ℝ) • ·) (val2 x hx))

end SteklovLean.Realization.Finite.BridgeScale
