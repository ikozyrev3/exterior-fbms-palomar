module

public import SteklovLean.Realization.Finite.ArticleFullHeight
public import SteklovLean.Realization.Finite.ArticleMatchedFullCylinder

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c ρ R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ)
    (hB : MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B) ≤ R/64)
    (hmatch : R = 5/2 * ρ)

include hc he hs hn hm ha hk hb hr hB hM hmatch in
theorem fullBlend_outer_bound (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (d : ℝ) (hd : |d| = 1) (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ)
    (hg : a ≤ gap x ∧ gap x ≤ 2*physicalRadiusFlatDisplacement x + a)
    (hmid : |Function.uncurry B x| ≤ ρ) (ho : |outer d x| ≤ 14*ρ) :
    |fullInterpolant χ a k b c ρ B gap outer d x| ≤ 14*ρ := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  let P := fun t => articlePregluingPlateauGraph t (Function.uncurry B) gap
  rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h|h
  · have hh := fullBlend_height hc he hs hn hm ha hk hb hr B hB hM hmatch gap P d hd x hx
      hg (fun _ => hmid) (fun _ => by simp [P,hp.le])
    unfold fullInterpolant articlePregluingThreeStageInterpolation articlePregluingGraphBlend at hh ⊢
    rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h] at hh ⊢
    exact hh.trans (by linarith)
  · unfold fullInterpolant
    rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ (by nlinarith)]
    apply articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ _ ho
    have hx' : physicalRadiusFlatDisplacement x ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩
    unfold articlePregluingPlateauGraph
    apply (abs_add_le _ _).trans
    rw [abs_mul,hd,one_mul,abs_of_pos (ha.trans_le hg.1)]
    nlinarith [Real.one_le_cosh 1,hg.2]
open FraserSargentProperEmbedding (HalfCylinder)
include hc he hs hn hm ha hk hb hr hB hM hmatch in
theorem fullPatch_outer_bound {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (p : HalfCylinder (Real.artanh u))
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ x ∈ fullAnnulus ρ, a ≤ gap x ∧ gap x ≤ 2*physicalRadiusFlatDisplacement x + a)
    (hmid : ∀ x ∈ fullAnnulus ρ, |Function.uncurry B x| ≤ ρ)
    (ho : ∀ d : ℝ, |d| = 1 → ∀ x ∈ fullAnnulus ρ,
      |outer d x| ≤ 14*ρ)
    {X : ExteriorAmbient} (hx : X ∈ fullExtendedPatch χ a k b c ρ B gap outer) :
    ‖X‖ ≤ 15*ρ := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hl := (fullPatch_radius hu hu1 p hc he hs hn hm ha hk hb hr B gap outer hx).1
  have hn' : 0 ≤ fullHorizontalRadius p (fullPlace hu hu1 p X) := norm_nonneg _
  have hv : |X.ofLp 2| ≤ 14*ρ := by
    have aux (d : ℝ) (hd : |d| = 1) (x : ℝ × ℝ) (h : x ∈ fullAnnulus ρ) :=
      fullBlend_outer_bound hc he hs hn hm ha hk hb hr B hB hM hmatch gap outer d hd x h
        (hg x h) (hmid x h) (ho d hd x h)
    rcases hx with (⟨q,rfl⟩|⟨x,h,rfl⟩)|⟨x,h,rfl⟩
    · have h : fullRadius χ a k b c q.val ≤ ρ := q.property
      exact (fullInner_height hc he hs hn hm ha hk hb hr B hB hM hmatch q.val.1 q.val.2
        (h.trans (by linarith))).trans (by linarith)
    · rw [articlePregluingVerticalGraphPoint_coord2]
      exact aux 1 abs_one x h
    · rw [articlePregluingVerticalGraphPoint_coord2]
      exact aux (-1) (by norm_num) x h
  have hz := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hz
  nlinarith [fullPlace_norm_sq hu hu1 p X,pow_le_pow_left₀ hn' hl 2]

variable {U V : Type} [Fintype U] [Fintype V] {u τ d : ℝ} {A : FiniteDoublingData u U V}

theorem fullGraphs.outer_bound :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {u τ d : ℝ} {A : FiniteDoublingData u U V},
    0 < τ → Real.sqrt τ ≤ ε → 1/4 ≤ neckScale u → fullShellControl A τ d (1/2) →
    ∀ (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U) (s : ℝ)
      (x : ℝ × ℝ), x ∈ fullAnnulus (Real.sqrt τ) →
      |h.outer hu hu1 i s x| ≤ 14*Real.sqrt τ := by
  obtain ⟨δ,hδ,H⟩ := short_chord_projection
  refine ⟨min (δ/15) (1/360000),by positivity,?_⟩
  intro u τ d A ht heps hn hctl h hu hu1 i s x hx
  let j : Fin 2 := if s < 0 then 0 else 1
  let p := (A.fullPole i).val
  let q := (h hu hu1 j i).choose x
  let f := doublingSheets τ d A j
  let v := h.graph hu hu1 j i
  obtain ⟨_,_,hg,he,_⟩ := (h hu hu1 j i).choose_spec.choose_spec
  have hq : q ∈ fullShell p (Real.sqrt τ) := hg hx
  have hp := Real.sqrt_pos.mpr ht
  obtain ⟨hδ',hε⟩ := le_min_iff.mp heps
  have hsmall : ‖cylinderPoleCoordinates p q‖ ≤ 1/1000 :=
    ((physicalRadiusFlatDisplacement_norm_bounds _).1.trans
      (fullShell_coordinates hn hp p q hq).2.2).trans (by linarith)
  obtain ⟨_,_,hflat,_,hf⟩ := hctl j i
  have hval : |f q| ≤ 1/2*Real.sqrt τ := hf _ hq
  have hs := fullSheet_horizontal hu hu1 p q f (hflat _ hq) v x (he x hx) hsmall
  have hy : physicalRadiusFlatDisplacement x ≤ 4*Real.sqrt τ :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩
  have hch := H hu hu1 hn p q (hq.2.trans (by linarith))
  rw [show annulusPhysicalPoleRadiusBetween p q = physicalRadiusFlatDisplacement (physicalProjectedCoordinates p q) from projected_radius_coordinates hu hu1 p q] at hch
  have hdist : centreDistance p q + |f q| ≤ 14*Real.sqrt τ := by
    linarith [(abs_le.mp (physicalRadiusFlatDisplacement_sub_le x (physicalProjectedCoordinates p q))).1]
  have unitN (r : HalfCylinder (Real.artanh u)) : ‖articleAnnulusCylinderNormal u r‖ = 1 := by
    have e := articleAnnulusCylinderNormal_unit u r
    rw [real_inner_self_eq_norm_sq] at e
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal u r)]
  change |v x| ≤ _
  rw [fullSheet_vertical hu hu1 p q f (hflat _ hq) v x (he x hx)]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine le_trans (add_le_add (abs_real_inner_le_norm _ _)
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))) ?_
  rw [unitN,unitN,mul_one,mul_one,mul_one,← dist_eq_norm,dist_comm]
  exact hdist

theorem fullGraphs.cylinder_bound (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {u d : ℝ} {A : FiniteDoublingData u U V},
    1/4 ≤ neckScale u → fullShellControl A t d (1/2) →
    ∀ (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A t d), h.ordered →
    ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ q, dist (h.cylinder hu hu1 i B gap χ q)
      (annulusCylinderPosition u (A.fullPole i).val) ≤ 15*Real.sqrt t := by
  obtain ⟨ε,hε,O⟩ := fullGraphs.outer_bound (U := U) (V := V)
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [fullGraphs.extended (U := U) (V := V) K hK,eventually_full_bounds K hK,
    eventually_full_gap_size hK,self_mem_nhdsWithin,hlim.eventually_lt_const hε,
    hlim.eventually_lt_const (show 0 < 1/(7*K) by positivity)] with t H E S ht htε hsmall
  intro u d A hn' hctl hu hu1 h ho i α B gap hdata χ hc he hs hn hm q
  obtain ⟨ha,haw,hca,hC,_,hz,hB,hM,hmid,hv,_⟩ := hdata
  let p := (A.fullPole i).val
  let L := annulusRadius u p.1
  let a := t*A.fullWeight i
  let b := a/L*finiteDoublingFullRadialForce d A i
  let c := a/L*finiteDoublingFullAngularForce d A i
  let R := articleInitialErrorMatchingRadius t
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B)
  let F := fullExtendedMap χ a k b c (Real.sqrt t) (Function.curry B) gap (h.outer hu hu1 i)
  obtain ⟨hk,hb,hr,hM',_⟩ := E a b c α (Function.curry B) ha haw hca hB hM
  obtain ⟨_,eq,_⟩ := H hu hu1 h ho i χ hc he hs hn hm a b c α B ha haw hca hB hM hz hC gap hv
  have hq := eq.subset (show F q ∈ range F from mem_range_self q)
  change dist (fullPlace hu hu1 p (F q)) _ ≤ _
  rw [fullPlace_dist]
  refine fullPatch_outer_bound hc he hs hn hm ha hk hb hr (Function.curry B) hB hM' rfl
    hu hu1 p gap (h.outer hu hu1 i) (S a b c α gap ha haw hca hv) ?_
    (fun s _ => O ht htε.le hn' hctl h hu hu1 i s) hq
  intro x hx
  have hp := Real.sqrt_pos.mpr (show 0 < t from ht)
  have hx' : x ∈ Metric.closedBall (0 : ℝ × ℝ) (2*R) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hh : physicalRadiusFlatDisplacement x ≤ 4*Real.sqrt t :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩
    apply ((physicalRadiusFlatDisplacement_norm_bounds x).1.trans hh).trans
    unfold R articleInitialErrorMatchingRadius articleInitialErrorRho
    linarith
  refine (hmid x hx').2.2.2.trans ?_
  change K*((5/2)*Real.sqrt t)^2 ≤ Real.sqrt t
  linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 7*K)).mp hsmall) hp,
    show 0 < K*(Real.sqrt t)^2 by positivity]

end SteklovLean.Realization.Finite.BridgeScale
