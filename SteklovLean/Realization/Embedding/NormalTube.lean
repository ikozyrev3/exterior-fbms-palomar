module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleHalfRimProjection

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A quantitative tube for the auxiliary normal exponential map. If the unit normals of a
set are Lipschitz with constant `κ` and nearby points lie quadratically close to the tangent
planes, the normal map is injective on heights below a universal multiple of `1/κ`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph

private abbrev E := ExteriorAmbient
abbrev Box := (E × E) × ℝ

/-- The part of the normal exponential map of second order in the height. -/
def expRemainder (z : (ExteriorAmbient × ExteriorAmbient) × ℝ) : ExteriorAmbient :=
  endpoint z - z.1.1 - z.2 • z.1.2

/-- The remainder is Lipschitz, with a constant proportional to the height. -/
theorem expRemainder_lipschitz : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (P Q N M : ExteriorAmbient) (s t η : ℝ), 1 ≤ ‖P‖ → 1 ≤ ‖Q‖ → ‖N‖ = 1 → ‖M‖ = 1 →
      ‖P-Q‖ ≤ 1/2 → η ≤ δ → |s| ≤ η → |t| ≤ η →
      ‖expRemainder ((P,N),s) - expRemainder ((Q,M),t)‖ ≤ C*η*(‖P-Q‖+‖N-M‖+|s-t|) := by
  obtain ⟨η₀,hη₀,V,hV,hK,β,hβ,h0,hg,he⟩ := compact_flow
  let δ := min (η₀/4) (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have δ1 : δ < η₀/2 := by unfold δ; linarith [min_le_left (η₀/4) (1/4)]
  have δ2 : δ ≤ 1/4 := min_le_right _ _
  let g : Box → E := fun z => (β z).1 - z.1.1 - z.2 • z.1.2
  have hU : IsOpen (V ×ˢ ball (0:ℝ) η₀) := hV.prod isOpen_ball
  have cg : ContDiffOn ℝ ∞ g (V ×ˢ ball (0:ℝ) η₀) := by
    have h1 : ContDiff ℝ ∞ fun z : Box => z.1.1 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun z : Box => z.2 • z.1.2 := by fun_prop
    exact (hβ.fst.sub h1.contDiffOn).sub h2.contDiffOn
  let K := articleSectionTwoAuxiliaryCompactPhaseSet ×ˢ closedBall (0:ℝ) δ
  have hk : IsCompact K :=
    (((isCompact_closedBall (0 : ExteriorAmbient) 5).inter_right
      (isOpen_ball (x := (0 : ExteriorAmbient)) (ε := 1/2)).isClosed_compl).prod
      (isCompact_closedBall (0 : ExteriorAmbient) 5)).prod (isCompact_closedBall 0 δ)
  have KU : K ⊆ V ×ˢ ball (0:ℝ) η₀ := fun z hz =>
    ⟨hK hz.1,ball_subset_ball (show η₀/2 ≤ η₀ by linarith) (closedBall_subset_ball δ1 hz.2)⟩
  have at_ (z : Box) (hz : z ∈ V ×ˢ ball (0:ℝ) η₀) : ContDiffAt ℝ ∞ g z :=
    cg.contDiffAt (hU.mem_nhds hz)
  have hl : LocallyLipschitzOn K (fderiv ℝ g) := by
    intro z hz
    have h : ContDiffAt ℝ 1 (fderiv ℝ g) z :=
      (at_ z (KU hz)).fderiv_right (m := 1) (by norm_num)
    obtain ⟨M,U,hu,hM⟩ := h.exists_lipschitzOnWith
    exact ⟨M,U,mem_nhdsWithin_of_mem_nhds hu,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hk
  -- the differential vanishes at height zero
  have dz (q : E × E) (hq : q ∈ V) : fderiv ℝ g (q,0) = 0 := by
    have hd : HasFDerivAt g (fderiv ℝ g (q,0)) (q,0) :=
      ((at_ (q,0) ⟨hq,mem_ball_self hη₀⟩).differentiableAt (by simp)).hasFDerivAt
    have g0 (q : E × E) (hq : q ∈ V) : g (q,0) = 0 := by
      simp [g,h0 q hq]
    have h1 : (fderiv ℝ g (q,0)).comp (ContinuousLinearMap.inl ℝ (E × E) ℝ) = 0 := by
      have h2 : HasFDerivAt (fun p : E × E => g (p,0))
          ((fderiv ℝ g (q,0)).comp (ContinuousLinearMap.inl ℝ (E × E) ℝ)) q :=
        HasFDerivAt.comp (g := g) (f := fun p : E × E => ((p,0) : Box)) q hd
          (hasFDerivAt_prodMk_left q (0:ℝ))
      have h3 : (fun p : E × E => g (p,0)) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hV.mem_nhds hq] with p hp using g0 p hp
      exact h2.unique ((hasFDerivAt_const (0:E) q).congr_of_eventuallyEq h3)
    have h4 : fderiv ℝ g (q,0) (0,1) = 0 := by
      have h5 : HasDerivAt (fun t : ℝ => g (q,t)) (fderiv ℝ g (q,0) (0,1)) 0 := by
        have := hd.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id (0:ℝ)))
        exact this
      have h6 : HasDerivAt (fun t : ℝ => (β (q,t)).1) q.2 0 := by
        simpa [articleSectionTwoAuxiliaryAmbientGeodesicSpray] using
          (hg _ hq).hasFDerivAt.fst.hasDerivAt
      have h7 : HasDerivAt (fun t : ℝ => g (q,t)) (q.2 - q.2) 0 := by
        have h8 : HasDerivAt (fun t : ℝ => t • q.2) q.2 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).smul_const q.2
        exact (h6.sub_const q.1).sub h8
      rw [h5.unique h7,sub_self]
    refine ContinuousLinearMap.ext fun ⟨w,τ⟩ => ?_
    have h9 : ((w,τ) : Box) = (w,0) + τ • (0,1) := by simp
    rw [h9,map_add,map_smul,h4,smul_zero,add_zero]
    exact DFunLike.congr_fun h1 w
  have bound (z : Box) (hz : z ∈ K) : ‖fderiv ℝ g z‖ ≤ M*|z.2| := by
    have h0' : (z.1,(0:ℝ)) ∈ K := ⟨hz.1,mem_closedBall_self hδ.le⟩
    have h1 := hM.dist_le_mul z hz _ h0'
    rw [dz _ (hK hz.1),dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) M.coe_nonneg)
    rw [Prod.dist_eq]
    simp
  refine ⟨δ,M+1,hδ,by positivity,?_⟩
  intro P Q N L s t η hP hQ hN hL hPQ hη hs ht
  have hη0 : 0 ≤ η := (abs_nonneg s).trans hs
  by_cases h45 : ‖P‖ ≤ 9/2
  · have hQ5 : ‖Q‖ ≤ 5 := by linarith [norm_sub_norm_le Q P,norm_sub_rev Q P]
    have eg (z : Box) (h1 : z.1 ∈ V) (h2 : |z.2| < η₀/2) : expRemainder z = g z := by
      have := (he _ h1 z.2 h2).1
      unfold expRemainder
      change endpoint (z.1,z.2) - _ - _ = _
      rw [this]
    have seg : segment ℝ ((P,N),s) ((Q,L),t) ⊆ {z | z ∈ K ∧ |z.2| ≤ η} := by
      rintro z ⟨a,b,ha,hb,hab,rfl⟩
      have e : a • P + b • Q = P - b • (P-Q) := by
        rw [show a = 1-b by linarith]; module
      have n1 : ‖a • P + b • Q‖ ≤ 5 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
        nlinarith
      have n2 : 1/2 ≤ ‖a • P + b • Q‖ := by
        rw [e]
        have h1 := norm_sub_norm_le P (b • (P-Q))
        rw [norm_smul,Real.norm_of_nonneg hb] at h1
        nlinarith [norm_nonneg (P-Q)]
      have n3 : ‖a • N + b • L‖ ≤ 5 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hN,hL]
        linarith
      have n4 : |a*s+b*t| ≤ η := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
        nlinarith
      refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,n4⟩
      · simpa [mem_closedBall_zero_iff] using n1
      · simpa [mem_ball_zero_iff] using n2
      · simpa [mem_closedBall_zero_iff] using n3
      · simpa [mem_closedBall_zero_iff] using n4.trans hη
    have m1 := seg (left_mem_segment ℝ _ _)
    have m2 := seg (right_mem_segment ℝ _ _)
    rw [eg _ (hK m1.1.1) (by exact (hs.trans hη).trans_lt δ1),
      eg _ (hK m2.1.1) (by exact (ht.trans hη).trans_lt δ1)]
    have mv := (convex_segment ((P,N),s) ((Q,L),t)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := g) (C := M*η) (fun z hz =>
        (((at_ z (KU (seg hz).1)).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt)
      (fun z hz => (bound z (seg hz).1).trans
        (mul_le_mul_of_nonneg_left (seg hz).2 M.coe_nonneg))
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    refine mv.trans ?_
    have n : ‖(((P,N),s) : Box) - ((Q,L),t)‖ ≤ ‖P-Q‖+‖N-L‖+|s-t| := by
      change max (max ‖P-Q‖ ‖N-L‖) ‖s-t‖ ≤ _
      rw [Real.norm_eq_abs]
      refine max_le (max_le ?_ ?_) ?_ <;>
        linarith [norm_nonneg (P-Q),norm_nonneg (N-L),abs_nonneg (s-t)]
    calc _ ≤ M*η*(‖P-Q‖+‖N-L‖+|s-t|) := mul_le_mul_of_nonneg_left n (by positivity)
      _ ≤ _ := by gcongr; linarith
  · rw [not_le] at h45
    have flat (R W : E) (r : ℝ) (h1 : 4 ≤ ‖R‖) (h2 : ‖W‖ = 1) (h3 : |r| ≤ η) :
        expRemainder ((R,W),r) = 0 := by
      have e : endpoint ((R,W),r) = R + r • W :=
        (AnnulusGraph.relative_flat (by rw [h2]; linarith)).1
      unfold expRemainder
      change endpoint ((R,W),r) - R - r • W = 0
      rw [e]
      abel
    rw [flat P N s (by linarith) hN hs,
      flat Q L t (by linarith [norm_sub_norm_le P Q]) hL ht,sub_self,norm_zero]
    positivity

/-- **The abstract tube.** The constant `c` is universal. The two conditions are only needed
for points at distance at most `1/κ`. -/
theorem normal_map_injective : ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 1 ≤ κ →
    ∀ (P Q N M : ExteriorAmbient) (s t : ℝ), 1 ≤ ‖P‖ → 1 ≤ ‖Q‖ → ‖N‖ = 1 → ‖M‖ = 1 →
      (‖P-Q‖ ≤ 1/κ → |⟪Q-P,N⟫| ≤ κ*‖P-Q‖^2 ∧ ‖N-M‖ ≤ κ*‖P-Q‖) →
      |s| ≤ c/κ → |t| ≤ c/κ → endpoint ((P,N),s) = endpoint ((Q,M),t) → P = Q ∧ s = t := by
  obtain ⟨δ,C,hδ,hC,rem⟩ := expRemainder_lipschitz
  obtain ⟨δ',C',hδ',hC',disp⟩ := endpoint_displacement
  let c := min (min δ δ') (1/(16*(C+C'+1)))
  have hc : 0 < c := by unfold c; positivity
  have c1 : c ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : c*(16*(C+C'+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro κ hκ P Q N M s t hP hQ hN hM H hs ht e
  have hκ0 : 0 < κ := by linarith
  let η := c/κ
  have hη : 0 < η := by unfold η; positivity
  have ηκ : η*κ = c := by unfold η; field_simp
  have ηc : η ≤ c := div_le_self hc.le hκ
  let D := ‖P-Q‖
  have hD : 0 ≤ D := norm_nonneg _
  have a1 := disp P N s hP hN (hs.trans (ηc.trans c2))
  have a2 := disp Q M t hQ hM (ht.trans (ηc.trans c2))
  have D1 : D ≤ 2*C'*η := by
    have h1 : P-Q = (endpoint ((Q,M),t)-Q) - (endpoint ((P,N),s)-P) := by rw [e]; abel
    have h2 : D ≤ ‖endpoint ((Q,M),t)-Q‖ + ‖endpoint ((P,N),s)-P‖ := by
      change ‖P-Q‖ ≤ _
      rw [h1]
      exact norm_sub_le _ _
    have h3 := mul_le_mul_of_nonneg_left hs hC'.le
    have h4 := mul_le_mul_of_nonneg_left ht hC'.le
    change _ ≤ C'*η at h3 h4
    linarith
  have cC : c*C ≤ 1/16 := by nlinarith
  have cC' : c*C' ≤ 1/16 := by nlinarith
  have c4 : c ≤ 1/16 := by nlinarith
  have Dκ : κ*D ≤ 2*(c*C') := by
    calc κ*D ≤ κ*(2*C'*η) := mul_le_mul_of_nonneg_left D1 hκ0.le
      _ = 2*C'*(η*κ) := by ring
      _ = _ := by rw [ηκ]; ring
  have near : D ≤ 1/κ := by
    rw [le_div_iff₀ hκ0]
    linarith
  have half : D ≤ 1/2 := by nlinarith
  obtain ⟨T1,T2⟩ := H near
  change ‖N-M‖ ≤ κ*D at T2
  change _ ≤ κ*D^2 at T1
  have R := rem P Q N M s t η hP hQ hN hM half (ηc.trans c1) hs ht
  let g := expRemainder ((P,N),s) - expRemainder ((Q,M),t)
  have dist0 : 0 ≤ |s-t| := abs_nonneg _
  have Rg : ‖g‖ ≤ 1/8*D + 1/16*|s-t| := by
    refine R.trans ?_
    have h1 : C*η ≤ 1/16 := by nlinarith
    have h2 : C*η*(κ*D) ≤ 1/16*D := by
      calc C*η*(κ*D) = C*(η*κ)*D := by ring
        _ = c*C*D := by rw [ηκ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right cC hD
    have h3 : 0 ≤ C*η := by positivity
    calc C*η*(D+‖N-M‖+|s-t|) ≤ C*η*(D+κ*D+|s-t|) := by gcongr
      _ = C*η*D + C*η*(κ*D) + C*η*|s-t| := by ring
      _ ≤ 1/16*D + 1/16*D + 1/16*|s-t| := by gcongr
      _ = _ := by ring
  have key : Q-P = (s-t) • N + t • (N-M) + g := by
    have h1 : endpoint ((P,N),s) = P + s • N + expRemainder ((P,N),s) := by
      unfold expRemainder; abel
    have h2 : endpoint ((Q,M),t) = Q + t • M + expRemainder ((Q,M),t) := by
      unfold expRemainder; abel
    have h3 : P + s • N + expRemainder ((P,N),s) = Q + t • M + expRemainder ((Q,M),t) := by
      rw [← h1,← h2,e]
    have h4 : expRemainder ((P,N),s) = Q + t • M + expRemainder ((Q,M),t) - (P + s • N) := by
      rw [← h3]; abel
    change _ = _ + (expRemainder ((P,N),s) - expRemainder ((Q,M),t))
    rw [h4]
    module
  have tn : ‖t • (N-M)‖ ≤ 1/16*D := by
    rw [norm_smul,Real.norm_eq_abs]
    calc |t| *‖N-M‖ ≤ η*(κ*D) := mul_le_mul ht T2 (norm_nonneg _) hη.le
      _ = c*D := by rw [← mul_assoc,ηκ]
      _ ≤ _ := mul_le_mul_of_nonneg_right c4 hD
  have up : D ≤ |s-t| + 1/16*D + (1/8*D + 1/16*|s-t|) := by
    have h1 : D = ‖Q-P‖ := norm_sub_rev _ _
    rw [h1,key]
    refine (norm_add₃_le).trans ?_
    rw [← key,← h1,norm_smul,hN,mul_one,Real.norm_eq_abs]
    linarith
  have low : |s-t| ≤ 1/8*D + 1/16*D + (1/8*D + 1/16*|s-t|) := by
    have h1 : s-t = ⟪Q-P,N⟫ - ⟪t • (N-M),N⟫ - ⟪g,N⟫ := by
      rw [key,inner_add_left,inner_add_left,real_inner_smul_left N N (s-t),
        real_inner_self_eq_norm_sq,hN]
      ring
    have h2 := abs_real_inner_le_norm (t • (N-M)) N
    have h3 := abs_real_inner_le_norm g N
    rw [hN,mul_one] at h2 h3
    have h4 : κ*D^2 ≤ 1/8*D := by nlinarith
    calc |s-t| = |⟪Q-P,N⟫ - ⟪t • (N-M),N⟫ - ⟪g,N⟫| := congrArg abs h1
      _ ≤ |⟪Q-P,N⟫| + |⟪t • (N-M),N⟫| + |⟪g,N⟫| :=
        (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by linarith
  have D0 : D = 0 := by linarith
  have s0 : |s-t| = 0 := by linarith
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp D0),sub_eq_zero.mp (abs_eq_zero.mp s0)⟩

end SteklovLean.Realization.Embedding
