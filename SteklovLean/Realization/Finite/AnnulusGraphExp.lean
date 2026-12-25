module

public import SteklovLean.Realization.Finite.AnnulusGraphFlat
public import SteklovLean.Realization.Finite.AnnulusNormalCurvature
public import SteklovLean.Realization.Finite.ArticleCompactUnitPhaseSprayFlow
public import SteklovLean.Realization.Finite.FlowPositionQuadratic

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "spray" => articleSectionTwoAuxiliaryAmbientGeodesicSpray

def rescale (g : ℝ → E × E) (h s : ℝ) :=
  ((g (h*s)).1,h • (g (h*s)).2)

theorem rescale_spray {g : ℝ → E × E} {h s : ℝ}
    (hg : HasDerivAt g (spray (g (h*s))) (h*s)) :
    HasDerivAt (rescale g h) (spray (rescale g h s)) s := by
  have hd : HasDerivAt (fun r => g (h*r)) (h • spray (g (h*s))) s := by
    simpa [Function.comp_def] using hg.scomp s ((hasDerivAt_id' s).const_mul h)
  have hp : HasDerivAt (fun r => (g (h*r)).1) (h • (g (h*s)).2) s := by
    simpa [articleSectionTwoAuxiliaryAmbientGeodesicSpray] using hd.hasFDerivAt.fst.hasDerivAt
  have hv : HasDerivAt (fun r => (g (h*r)).2) (h • (spray (g (h*s))).2) s := by
    simpa using hd.hasFDerivAt.snd.hasDerivAt
  convert hp.prodMk (hv.const_smul h) using 1
  ext1
  · rfl
  · simp only [rescale,articleSectionTwoAuxiliaryAmbientGeodesicSpray,
      real_inner_smul_left,real_inner_smul_right,smul_sub,smul_smul]
    refine Prod.ext rfl ?_
    dsimp only
    module

def endpoint (z : (E × E) × ℝ) : E := by
  classical
  exact if h : ∃ q, ExpEndpoint z.1.1 z.1.2 z.2 q then h.choose else z.1.1

theorem flow_endpoint {z : (E × E) × ℝ} {g : ℝ → E × E}
    (h0 : g 0 = z.1)
    (hg : ∀ t ∈ Ioo (-2 : ℝ) 2, (g (z.2*t)).1 ≠ 0 ∧
      HasDerivAt g (spray (g (z.2*t))) (z.2*t)) :
    endpoint z = (g z.2).1 ∧ ∀ q, ExpEndpoint z.1.1 z.1.2 z.2 q ↔ endpoint z = q := by
  let f := rescale g z.2
  have hf : f 0 = (z.1.1,velocity z.1.1 z.1.2 z.2) := by simp [f,rescale,h0,velocity_eq]
  have hb (t : ℝ) : t ∈ Metric.ball (0 : ℝ) 2 ↔ t ∈ Ioo (-2 : ℝ) 2 := by
    simp [Metric.mem_ball,dist_zero_right,abs_lt]
  have he : ∀ q, ExpEndpoint z.1.1 z.1.2 z.2 q ↔ (g z.2).1 = q := by
    intro q
    constructor
    · rintro ⟨k,hk,hd,rfl⟩
      have hu := articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_eq_on_interval
        2 (by norm_num) _ (f := f) (g := k)
        (fun t ht => (hg t ((hb t).mp ht)).1)
        (fun t ht => rescale_spray (hg t ((hb t).mp ht)).2)
        (fun t ht => hd t ((hb t).mp ht)) hf hk
      simpa [f,rescale] using congrArg Prod.fst (hu 1 (by norm_num [Metric.mem_ball]))
    · rintro rfl
      exact ⟨f,hf,fun t ht => rescale_spray (hg t ht).2,by simp [f,rescale]⟩
  have hx : ∃ q, ExpEndpoint z.1.1 z.1.2 z.2 q := ⟨_,(he _).mpr rfl⟩
  have hv : endpoint z = (g z.2).1 := by
    rw [endpoint,dite_eq_left hx]
    exact ((he _).mp hx.choose_spec).symm
  exact ⟨hv,by rw [hv]; exact he⟩

open Metric ScaledHolder

theorem compact_flow :
    ∃ η : ℝ, 0 < η ∧ ∃ V : Set (E × E), IsOpen V ∧
      articleSectionTwoAuxiliaryCompactPhaseSet ⊆ V ∧
      ∃ β : (E × E) × ℝ → E × E, ContDiffOn ℝ ∞ β (V ×ˢ ball 0 η) ∧
        (∀ q ∈ V, β (q,0) = q) ∧
        (∀ q ∈ V, HasDerivAt (fun t => β (q,t)) (spray q) 0) ∧
        ∀ q ∈ V, ∀ t : ℝ, |t| < η/2 →
          endpoint (q,t) = (β (q,t)).1 ∧
          ∀ y, ExpEndpoint q.1 q.2 t y ↔ endpoint (q,t) = y := by
  obtain ⟨η,V,β,hη,hV,hK,hβ,h0,hg⟩ :=
    articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  refine ⟨η,hη,V,hV,hK,β,hβ,h0,?_,?_⟩
  · intro q hq
    simpa only [h0 q hq] using (hg q hq 0 (mem_ball_self hη)).2
  intro q hq t ht
  apply flow_endpoint (z := (q,t)) (g := fun s => β (q,s)) (h0 q hq)
  intro s hs
  apply hg q hq
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul]
  change |t| * |s| < η
  linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le (abs_nonneg t)]

theorem phase_ball {p : E × E} (hp : 1 ≤ ‖p.1‖) (hp' : ‖p.1‖ ≤ 4) (hv : ‖p.2‖ ≤ 1) :
    closure (ball p (1/4)) ⊆ articleSectionTwoAuxiliaryCompactPhaseSet := by
  intro x hx
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  rw [Prod.dist_eq] at hd
  have h1 := abs_le.mp ((abs_norm_sub_norm_le x.1 p.1).trans (max_le_iff.mp hd).1)
  have h2 := abs_le.mp ((abs_norm_sub_norm_le x.2 p.2).trans (max_le_iff.mp hd).2)
  simp only [articleSectionTwoAuxiliaryCompactPhaseSet,mem_prod,mem_inter_iff,mem_compl_iff,
    mem_closedBall,mem_ball,dist_zero_right,not_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def correction (q : P → E × E) (u : P → ℝ) (x : P) : E :=
  endpoint (q x,u x) - (q x).1 - u x • (q x).2

theorem scaled_correction {p : E × E} (hp : 1 ≤ ‖p.1‖) (hp' : ‖p.1‖ ≤ 4) (hv : ‖p.2‖ ≤ 1)
    (k : ℕ) {a B : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {S T : Set P} {r ε : ℝ} (q : P → E × E) (u : P → ℝ),
      IsOpen S → Convex ℝ S → IsOpen T → S ⊆ T →
      0 < r → r ≤ 1 → ε < δ →
      MemScaledHolder T (k+1) a 1 q → scaledHolderNorm T (k+1) a 1 q ≤ B →
      MapsTo q S (ball p (1/4)) →
      MemScaledHolder S (k+1) a r u → scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ S, ∀ y, ExpEndpoint (q x).1 (q x).2 (u x) y ↔ endpoint (q x,u x) = y) ∧
      MemScaledHolder S (k+1) a r (correction q u) ∧
      scaledHolderNorm S (k+1) a r (correction q u) ≤ C*ε^2 := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,h0,hg,he⟩ := compact_flow
  have hsub := (phase_ball hp hp' hv).trans hK
  obtain ⟨C,hC,h⟩ := flow_position_scaled_quadratic («E» := P) hV isOpen_ball
    (convex_ball p (1/4)) (isCompact_closedBall p (1/4) |>.of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall) hsub hη β spray hβ h0 hg k ha ha1 hB
  refine ⟨min 1 (η/4),C,by positivity,hC,?_⟩
  intro S T r ε q u hs hc ht hst hr hr1 hε hq hqN hqA hu huN hd
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hε
  obtain ⟨hm,hn⟩ := h q u hs hc ht hst hr hr1 h1.le h2 hq hqN hqA hu huN hd
  have hf (x) (hx : x ∈ S) := he (q x) (hsub (subset_closure (hqA hx))) (u x)
  have hh (x) (hx : x ∈ S) : |u x| < η/2 := by
    have hl := ENNReal.toReal_mono hu.2.2.2.2.ne
      ((ofReal_norm_le_eSupNormOn S u x hx).trans (eSupNormOn_le_eScaledHolderNorm S (k+1) a r u))
    have hl' : |u x| ≤ scaledHolderNorm S (k+1) a r u := by
      simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (abs_nonneg _),scaledHolderNorm] using hl
    linarith
  have eq : EqOn (fun x => (β (q x,u x)).1 - (q x).1 - u x • (spray (q x)).1)
      (correction q u) S := by
    intro x hx
    rw [correction,(hf x hx (hh x hx)).1]
    rfl
  refine ⟨fun x hx => (hf x hx (hh x hx)).2,hm.congr eq,?_⟩
  rw [scaledHolderNorm,← eScaledHolderNorm_congr S (k+1) a r eq]
  exact hn

/-- The constants are independent of the centre of a patch, including
patches meeting the unit sphere or the transition of the conformal factor. -/
theorem uniform_correction (k : ℕ) {a B : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {S T : Set P} {r ε : ℝ} (q : P → E × E) (u : P → ℝ),
      IsOpen S → Convex ℝ S → IsOpen T → S ⊆ T →
      0 < r → r ≤ 1 → ε < δ →
      MemScaledHolder T (k+1) a 1 q → scaledHolderNorm T (k+1) a 1 q ≤ B →
      (∃ p : E × E, 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 4 ∧ ‖p.2‖ ≤ 1 ∧ MapsTo q S (ball p (1/8))) →
      MemScaledHolder S (k+1) a r u → scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ S, ∀ y, ExpEndpoint (q x).1 (q x).2 (u x) y ↔ endpoint (q x,u x) = y) ∧
      MemScaledHolder S (k+1) a r (correction q u) ∧
      scaledHolderNorm S (k+1) a r (correction q u) ≤ C*ε^2 := by
  classical
  let K : Set (E × E) := {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 4 ∧ ‖p.2‖ ≤ 1}
  have hc : IsCompact K := by
    have he : K = (closedBall (0 : E) 4 ∩ (ball (0 : E) 1)ᶜ) ×ˢ closedBall (0 : E) 1 := by
      ext x
      simp [K,mem_closedBall,mem_ball,and_assoc,and_comm]
    rw [he]
    exact ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod
      (isCompact_closedBall _ _)
  let U (p : K) := ball p.val (1/8)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by norm_num)⟩)
  choose δ C hδ hC h using fun p : K =>
    scaled_correction (P := P) p.2.1 p.2.2.1 p.2.2.2 k ha ha1 hB
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ s, t < δ p :=
    (Filter.eventually_all_finset s).mpr fun p _ =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hδ p))
  obtain ⟨d,hdp,hd⟩ := (eventually_mem_nhdsWithin.and hd).exists
  refine ⟨d,∑ p ∈ s, C p,hdp,Finset.sum_nonneg (fun p _ => hC p),?_⟩
  rintro S T r ε q u ho hconv ht hst hr hr1 hε hq hqN ⟨x,hx,hx',hv,hm⟩ hu huN hdiam
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (show x ∈ K from ⟨hx,hx',hv⟩))
  obtain ⟨hmemp,hxp⟩ := mem_iUnion.mp hp
  have hmap : MapsTo q S (ball p.val (1/4)) := by
    intro y hy
    apply mem_ball.mpr
    have hxy := mem_ball.mp (hm hy)
    have hxp' : dist x p.val < 1/8 := mem_ball.mp hxp
    linarith [dist_triangle (q y) x p.val]
  obtain ⟨he,hm',hn⟩ := h p q u ho hconv ht hst hr hr1 (hε.trans (hd p hmemp))
    hq hqN hmap hu huN hdiam
  exact ⟨he,hm',hn.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => hC i) hmemp) (sq_nonneg _))⟩

theorem endpoint_germ {p N : E} (hp : 1 ≤ ‖p‖) (hp' : ‖p‖ ≤ 4) (hn : ‖N‖ ≤ 1) :
    ContDiffAt ℝ ∞ endpoint ((p,N),0) ∧ endpoint ((p,N),0) = p ∧
      HasDerivAt (fun t => endpoint ((p,N),t)) N 0 := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,h0,hg,he⟩ := compact_flow
  have hq : (p,N) ∈ V := hK (phase_ball (p := (p,N)) hp hp' hn
    (subset_closure (mem_ball_self (by norm_num))))
  have hh : endpoint =ᶠ[𝓝 ((p,N),(0:ℝ))] fun z => (β z).1 := by
    filter_upwards [(hV.prod isOpen_ball).mem_nhds
      (show ((p,N),(0:ℝ)) ∈ V ×ˢ ball 0 (η/2) from ⟨hq,mem_ball_self (by positivity)⟩)]
      with z hz
    exact (he _ hz.1 z.2 (by simpa [mem_ball] using hz.2)).1
  have hd : HasDerivAt (fun t => (β ((p,N),t)).1) N 0 := by
    simpa [articleSectionTwoAuxiliaryAmbientGeodesicSpray] using
      (hg _ hq).hasFDerivAt.fst.hasDerivAt
  refine ⟨(hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds
    (show ((p,N),(0:ℝ)) ∈ V ×ˢ ball 0 η from ⟨hq,mem_ball_self hη⟩))).fst.congr_of_eventuallyEq hh,
    hh.eq_of_nhds.trans (congrArg Prod.fst (h0 _ hq)),?_⟩
  exact hd.congr_of_eventuallyEq (hh.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

def normalPhase (c : ℝ) (x : ℝ × ℝ) : E × E :=
  (annulusPosition c x.1 x.2,annulusNormal x.1 x.2)


