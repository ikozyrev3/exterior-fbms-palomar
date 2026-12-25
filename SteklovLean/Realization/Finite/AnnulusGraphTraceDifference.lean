module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceJet
public import SteklovLean.Realization.Finite.ScaledHolderNorm

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient

theorem trace_smooth_three {z : SurfaceJet} (hd : 0 < detJet z) (hp : projected z ≠ 0) :
    ContDiffAt ℝ 3 jetTrace z := by
  have hn : ContDiffAt ℝ 3 oriented z :=
    (((projected_smooth.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).contDiffAt.norm ℝ hp).inv
      (norm_ne_zero_iff.mpr hp)).smul (projected_smooth.of_le (by simp)).contDiffAt
  have hu : ContDiffAt ℝ 3 (fun x : SurfaceJet => x.2.1) z := by fun_prop
  have hv : ContDiffAt ℝ 3 (fun x : SurfaceJet => x.2.2.1) z := by fun_prop
  have hh (f : SurfaceJet → E) (hf : ContDiffAt ℝ 3 f z) := hn.inner ℝ hf
  exact ((((hv.inner ℝ hv).mul (hh (fun x => x.2.2.2.1) (by fun_prop))).add
    ((hu.inner ℝ hu).mul (hh (fun x => x.2.2.2.2.1) (by fun_prop)))).sub
    ((contDiffAt_const.mul (hu.inner ℝ hv)).mul (hh (fun x => x.2.2.2.2.2) (by fun_prop)))).div
      (det_smooth.of_le (by simp)).contDiffAt hd.ne'

theorem trace_smooth_two {z : SurfaceJet} (hd : 0 < detJet z) (hp : projected z ≠ 0) :
    ContDiffAt ℝ 2 jetTrace z := (trace_smooth_three hd hp).of_le (by norm_num)

theorem trace_derivative_bounds (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
    let S := {y : SurfaceJet | ∃ x, ‖x‖ ≤ R ∧ regularJet x ∧ b ≤ detJet x ∧ dist y x ≤ δ}
    (∀ y ∈ S, DifferentiableAt ℝ jetTrace y ∧ ‖fderiv ℝ jetTrace y‖ ≤ L) ∧
    ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ jetTrace y - fderiv ℝ jetTrace z‖ ≤ L * ‖y-z‖ := by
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
  let T := cthickening δ K
  have ht : IsCompact T := hc.cthickening
  have hd (x) (hx : x ∈ T) := trace_smooth_two (hsub hx).1 (hsub hx).2
  have hf (x) (hx : x ∈ T) : ContDiffAt ℝ 1 (fderiv ℝ jetTrace) x :=
    (hd x hx).fderiv_right (by norm_num)
  have hl : LocallyLipschitzOn T (fderiv ℝ jetTrace) := by
    intro x hx
    obtain ⟨M,V,hV,hM⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨M,V,mem_nhdsWithin_of_mem_nhds hV,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact ht
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨δ,max C M,hδ,le_trans (by positivity) (le_max_right _ _),?_⟩
  intro S
  have hs : S ⊆ T := by
    rintro y ⟨x,hx,hr,hd',hy⟩
    exact mem_cthickening_of_dist_le y x δ K ⟨by simpa using hx,hr,hd'⟩ hy
  refine ⟨fun y hy => ⟨(hd y (hs hy)).differentiableAt (by norm_num),
    (hC _ (hs hy)).trans (le_max_left _ _)⟩,?_⟩
  intro y hy z hz
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (hM.dist_le_mul _ (hs hy) _ (hs hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem trace_difference (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ x y u v : SurfaceJet,
      ‖x‖ ≤ R → regularJet x → b ≤ detJet x →
      ‖y‖ ≤ R → regularJet y → b ≤ detJet y →
      ‖u‖ ≤ δ → ‖v‖ ≤ δ →
      |(jetTrace (x+u)-jetTrace x) - (jetTrace (y+v)-jetTrace y)| ≤
        L * ((‖x-y‖+‖u-v‖)*‖u‖ + ‖u-v‖) := by
  obtain ⟨δ,L,hδ,hL,hd,hl⟩ := trace_derivative_bounds R hb
  refine ⟨δ,L,hδ,hL,?_⟩
  intro x y u v hx hrx hbx hy hry hby hu hv
  let X := fun t : ℝ => x+t • u
  let Y := fun t : ℝ => y+t • v
  let D := fderiv ℝ jetTrace
  let f := fun t => jetTrace (X t) - jetTrace (Y t)
  let g := fun t => D (X t) u - D (Y t) v
  have hs (w z : SurfaceJet) (hz : ‖z‖ ≤ δ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (w+t • z) w ≤ δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hX (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hd (X t) ⟨x,hx,hrx,hbx,hs x u hu t ht⟩
  have hY (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hd (Y t) ⟨y,hy,hry,hby,hs y v hv t ht⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (g t) (Icc (0:ℝ) 1) t := by
    have hdx : HasDerivAt X u t := by
      simpa [X] using ((hasDerivAt_id' t).smul_const u).const_add x
    have hdy : HasDerivAt Y v t := by
      simpa [Y] using ((hasDerivAt_id' t).smul_const v).const_add y
    exact (((hX t ht).1.hasFDerivAt.comp_hasDerivAt t hdx).sub
      ((hY t ht).1.hasFDerivAt.comp_hasDerivAt t hdy)).hasDerivWithinAt
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖g t‖ ≤ L * ((‖x-y‖+‖u-v‖)*‖u‖ + ‖u-v‖) := by
    have hxy : ‖X t-Y t‖ ≤ ‖x-y‖+‖u-v‖ := by
      rw [show X t-Y t = (x-y)+t • (u-v) by unfold X Y; module]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    have hdiff := hl (X t) ⟨x,hx,hrx,hbx,hs x u hu t ht⟩ (Y t) ⟨y,hy,hry,hby,hs y v hv t ht⟩
    rw [show g t = (D (X t)-D (Y t)) u + D (Y t) (u-v) by simp [g],mul_add,← mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add
      (((D (X t)-D (Y t)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
        (hdiff.trans (mul_le_mul_of_nonneg_left hxy hL)) (norm_nonneg _)))
      (((D (Y t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hY t ht).2 (norm_nonneg _))))
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hg (convex_Icc _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show jetTrace (x+u)-jetTrace x - (jetTrace (y+v)-jetTrace y) = f 1-f 0 by
    simp [f,X,Y]; ring]
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using H

open ScaledHolder

theorem trace_holder_difference (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {S : Set (ℝ × ℝ)} {r a M B : ℝ}
      (X U : ℝ × ℝ → SurfaceJet), 0 < r → 0 ≤ M → 0 ≤ B → M ≤ δ*r →
      (∀ x ∈ S, ‖X x‖ ≤ R ∧ regularJet (X x) ∧ b ≤ detJet (X x) ∧ r*‖U x‖ ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S, r^a * ‖X x-X y‖ ≤ B * dist x y^a ∧
        r^a * (r * ‖U x-U y‖) ≤ M * dist x y^a) →
      ENNReal.ofReal (r^a) * eHolderSeminormOn S a
        (fun x => r * (jetTrace (X x+U x)-jetTrace (X x))) ≤
        ENNReal.ofReal (L*(B+δ+1)*M) := by
  obtain ⟨δ,L,hδ,hL,h⟩ := trace_difference R hb
  refine ⟨δ,L,hδ,hL,?_⟩
  intro S r a M B X U hr hM hB hm hs hv
  unfold eHolderSeminormOn
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun x => iSup_le fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases he : x.val = y.val
  · simp only [he,sub_self,norm_zero,zero_div,mul_zero]; positivity
  rw [← mul_div_assoc,div_le_iff₀ (by exact Real.rpow_pos_of_pos (dist_pos.mpr he) a),
    ← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos hr,Real.norm_eq_abs]
  obtain ⟨hx,rx,bx,ux⟩ := hs x x.2
  obtain ⟨hy,ry,by',uy⟩ := hs y y.2
  have hu (w : SurfaceJet) (hw : r*‖w‖ ≤ M) : ‖w‖ ≤ δ :=
    le_of_mul_le_mul_left (hw.trans (hm.trans_eq (mul_comm δ r))) hr
  obtain ⟨ha,hb'⟩ := hv x x.2 y y.2
  have hd := h _ _ _ _ hx rx bx hy ry by' (hu _ ux) (hu _ uy)
  let d := dist x.val y.val ^ a
  have hv' : r^a * ‖U x-U y‖ ≤ δ*d := by
    apply le_of_mul_le_mul_left _ hr
    rw [mul_left_comm,← mul_assoc r δ,mul_comm r δ]
    exact hb'.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hr.le)
    (by positivity : 0 ≤ r^a)).trans
  have h₁ := mul_le_mul (add_le_add ha hv') ux (by positivity) (by unfold d; positivity)
  calc
    _ = L*((r^a*‖X x-X y‖ + r^a*‖U x-U y‖)*(r*‖U x‖) + r^a*(r*‖U x-U y‖)) := by ring
    _ ≤ L*((B*d+δ*d)*M+M*d) := mul_le_mul_of_nonneg_left (add_le_add h₁ hb') hL
    _ = _ := by unfold d; ring

end SteklovLean.Realization.Finite.AnnulusGraph


