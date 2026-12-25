module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceDifference

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def acceleration (p : SurfaceJet × SurfaceJet) :=
  fderiv ℝ (fderiv ℝ jetTrace) p.1 p.2 p.2

theorem acceleration_control (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
    let S := {p : SurfaceJet × SurfaceJet | ‖p.2‖ ≤ 1 ∧ ∃ x, ‖x‖ ≤ R ∧
      regularJet x ∧ b ≤ detJet x ∧ dist p.1 x ≤ δ}
    (∀ p ∈ S, ContDiffAt ℝ 2 jetTrace p.1 ∧ |acceleration p| ≤ L) ∧
    ∀ p ∈ S, ∀ q ∈ S, |acceleration p-acceleration q| ≤ L * dist p q := by
  let K := closedBall (0 : SurfaceJet) R ∩ {z | regularJet z ∧ b ≤ detJet z}
  have cn : Continuous (fun z : SurfaceJet => z.1) := continuous_fst
  have cu : Continuous (fun z : SurfaceJet => z.2.1) := continuous_snd.fst
  have cv : Continuous (fun z : SurfaceJet => z.2.2.1) := continuous_snd.snd.fst
  have hc : IsCompact K := by
    apply (isCompact_closedBall (0 : SurfaceJet) R).inter_right
    exact ((isClosed_eq cn.norm (continuous_const (y := 1))).inter
      ((isClosed_eq (cn.inner cu) (continuous_const (y := (0:ℝ)))).inter
        (isClosed_eq (cn.inner cv) (continuous_const (y := (0:ℝ)))))).inter
      (isClosed_le (continuous_const (y := b)) det_smooth.continuous)
  have hn (x) (hx : x ∈ K) : projected x ≠ 0 := by
    have h := oriented_eq hx.2.1 (hb.trans_le hx.2.2)
    intro he
    have hh := congrArg norm h
    simp [oriented,he,hx.2.1.1] at hh
  let U := {x : SurfaceJet | 0 < detJet x ∧ projected x ≠ 0}
  have ho : IsOpen U := (isOpen_lt continuous_const det_smooth.continuous).inter
    (isOpen_ne_fun projected_smooth.continuous continuous_const)
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open ho
    (show K ⊆ U from fun x hx => ⟨hb.trans_le hx.2.2,hn x hx⟩)
  let T := cthickening δ K ×ˢ closedBall (0 : SurfaceJet) 1
  have ht : IsCompact T := hc.cthickening.prod (isCompact_closedBall _ _)
  have hd (p) (hp : p ∈ T) := trace_smooth_three (hsub hp.1).1 (hsub hp.1).2
  have hl : LocallyLipschitzOn T acceleration := by
    intro p hp
    have h₂ : ContDiffAt ℝ 2 (fderiv ℝ jetTrace) p.1 := (hd p hp).fderiv_right (by norm_num)
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ jetTrace)) p.1 := h₂.fderiv_right (by norm_num)
    have hh : ContDiffAt ℝ 1 acceleration p :=
      ((h₁.comp p contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
    obtain ⟨M,V,hV,hM⟩ := hh.exists_lipschitzOnWith
    exact ⟨M,V,mem_nhdsWithin_of_mem_nhds hV,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact ht
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨δ,max C M,hδ,le_trans (by positivity) (le_max_right _ _),?_⟩
  intro S
  have hs : S ⊆ T := by
    rintro p ⟨hp,x,hx,hr,hd',hy⟩
    exact ⟨mem_cthickening_of_dist_le p.1 x δ K ⟨by simpa using hx,hr,hd'⟩ hy,by simpa using hp⟩
  refine ⟨fun p hp => ⟨(hd p (hs hp)).of_le (by norm_num),
    (hC _ (hs hp)).trans (le_max_left _ _)⟩,?_⟩
  intro p hp q hq
  rw [← Real.dist_eq]
  exact (hM.dist_le_mul _ (hs hp) _ (hs hq)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem stationary_bound {f g h : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ M) (h0 : f 0 = 0) (hg0 : g 0 = 0) :
    |f 1| ≤ M := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hm := (abs_nonneg _).trans (hb 0 hz)
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t‖ ≤ M := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hg s hs).hasDerivWithinAt) hb (convex_Icc _ _) hz ht
    rw [hg0,sub_zero,sub_zero,Real.norm_eq_abs t,abs_of_nonneg ht.1] at H
    exact H.trans (mul_le_of_le_one_right hm ht.2)
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hf s hs).hasDerivWithinAt) hh (convex_Icc _ _) hz (right_mem_Icc.mpr zero_le_one)
  simpa [h0] using H

theorem trace_path {x u : SurfaceJet} {a t : ℝ}
    (h : ContDiffAt ℝ 2 jetTrace (x+t • a • u)) :
    HasDerivAt (fun s : ℝ => jetTrace (x+s • a • u))
      (fderiv ℝ jetTrace (x+t • a • u) (a • u)) t ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ jetTrace (x+s • a • u) (a • u))
      (a^2 * acceleration (x+t • a • u,u)) t := by
  have hp : HasDerivAt (fun s : ℝ => x+s • a • u) (a • u) t := by
    simpa using ((hasDerivAt_id' t).smul_const (a • u)).const_add x
  constructor
  · have dh : DifferentiableAt ℝ jetTrace (x+t • a • u) := h.differentiableAt (by norm_num)
    exact dh.hasFDerivAt.comp_hasDerivAt t hp
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hh := (hd.hasFDerivAt.comp_hasDerivAt t hp).clm_apply (hasDerivAt_const t (a • u))
  simpa [Function.comp_def,acceleration,sq,mul_assoc] using hh

theorem stationary_trace_pair (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
    ∀ {a : ℝ}, |a| ≤ δ →
    let S := {p : SurfaceJet × SurfaceJet | ‖p.1‖ ≤ R ∧ regularJet p.1 ∧ b ≤ detJet p.1 ∧
      ‖p.2‖ ≤ 1 ∧ jetTrace p.1 = 0 ∧ HasDerivAt (fun t : ℝ => jetTrace (p.1+t • a • p.2)) 0 0}
    let F := fun p : SurfaceJet × SurfaceJet => jetTrace (p.1+a • p.2)
    (∀ p ∈ S, |F p| ≤ a^2*L) ∧
    ∀ p ∈ S, ∀ q ∈ S, |F p-F q| ≤ a^2*L*(dist p.1 q.1 + (1+δ)*dist p.2 q.2) := by
  obtain ⟨δ,L,hδ,hL,h,h'⟩ := acceleration_control R hb
  refine ⟨δ,L,hδ,hL,?_⟩
  intro a ha S F
  let z := fun (p : SurfaceJet × SurfaceJet) (t : ℝ) => p.1+t • a • p.2
  let f := fun p t => jetTrace (z p t)
  let g := fun (p : SurfaceJet × SurfaceJet) t => fderiv ℝ jetTrace (z p t) (a • p.2)
  let H := fun (p : SurfaceJet × SurfaceJet) t => a^2 * acceleration (z p t,p.2)
  have ht' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t‖*‖a‖ ≤ δ := by
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ha
  have hm (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) : dist (z p t) p.1 ≤ δ := by
    unfold z; rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hp.2.2.2.1).trans (ht' t ht)
  have mem (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) :=
    h (z p t,p.2) ⟨hp.2.2.2.1,p.1,hp.1,hp.2.1,hp.2.2.1,hm p hp t ht⟩
  have hd (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f p) (g p t) t ∧ HasDerivAt (g p) (H p t) t :=
    trace_path (x := p.1) (u := p.2) (mem p hp t ht).1
  have hf0 (p) (hp : p ∈ S) : f p 0 = 0 := by simpa [f,z] using hp.2.2.2.2.1
  have hg0 (p) (hp : p ∈ S) : g p 0 = 0 :=
    (hd p hp 0 (by simp)).1.unique hp.2.2.2.2.2
  constructor
  · intro p hp
    have hh := stationary_bound (fun t ht => (hd p hp t ht).1) (fun t ht => (hd p hp t ht).2)
      (M := a^2*L) (fun t ht => by
        unfold H; rw [abs_mul,abs_sq]
        exact mul_le_mul_of_nonneg_left (mem p hp t ht).2 (sq_nonneg _)) (hf0 p hp) (hg0 p hp)
    simpa [f,z,F] using hh
  intro p hp q hq
  have hb' (t) (ht : t ∈ Icc (0:ℝ) 1) :
      |H p t-H q t| ≤ a^2*L*(dist p.1 q.1 + (1+δ)*dist p.2 q.2) := by
    have hh := h' (z p t,p.2) ⟨hp.2.2.2.1,p.1,hp.1,hp.2.1,hp.2.2.1,hm p hp t ht⟩
      (z q t,q.2) ⟨hq.2.2.2.1,q.1,hq.1,hq.2.1,hq.2.2.1,hm q hq t ht⟩
    unfold H
    rw [← mul_sub,abs_mul,abs_sq,mul_assoc (a^2)]
    apply mul_le_mul_of_nonneg_left (hh.trans _) (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hL
    rw [Prod.dist_eq,max_le_iff]
    dsimp only
    constructor
    · unfold z
      apply (dist_add_add_le _ _ _ _).trans
      apply add_le_add le_rfl
      rw [dist_eq_norm,← smul_sub,← smul_sub,norm_smul,norm_smul,← mul_assoc,dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (by linarith [ht' t ht]) (norm_nonneg _)
    · nlinarith [dist_nonneg (x := p.1) (y := q.1),dist_nonneg (x := p.2) (y := q.2)]
  have hh := stationary_bound (f := fun t => f p t-f q t) (g := fun t => g p t-g q t)
    (h := fun t => H p t-H q t) (fun t ht => (hd p hp t ht).1.sub (hd q hq t ht).1)
    (fun t ht => (hd p hp t ht).2.sub (hd q hq t ht).2) hb'
    (by rw [hf0 p hp,hf0 q hq,sub_zero]) (by rw [hg0 p hp,hg0 q hq,sub_zero])
  simpa [f,z,F] using hh

end SteklovLean.Realization.Finite.AnnulusGraph


