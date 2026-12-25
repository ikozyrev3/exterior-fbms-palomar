module

public import SteklovLean.Realization.Assembly.CutPointReads
public import SteklovLean.Realization.Assembly.SheetReads

@[expose] public section

/-! **The height of `X_M` satisfies `heightOn` of the flux stream.** `exists_heightOn`: on a surface with the known pieces the function `w` of an element of `X_M` is of class `C²` up to the boundary of `M`, satisfies the Neumann condition on the sphere, and `|w| ≤ μ`, `|∇w| ≤ μ / s`, for every scale `s` which is compared with the conformal factors of the pieces. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_cd6f42c3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- At `X` the function `w` is read by a chart, with the gradient bound `ν`. -/
def ReadAt (M : Set ExteriorAmbient) (w : ExteriorAmbient → ℝ) (ν : ℝ) (X : ExteriorAmbient) : Prop :=
  ∃ (D : Set Pl) (Y : Pl → ExteriorAmbient) (κ : ℝ) (ξ z : Pl), Y z = X ∧ ReadsHeight M w D Y κ ξ z ∧ κ ≤ ν

theorem strip_unique {S : ℝ} (hS : 0 < S) {q : Pl} (hq : |q.1| ≤ S) : UniqueDiffWithinAt ℝ {q : Pl | |q.1| ≤ S} q := by
  have e : {q : Pl | |q.1| ≤ S} = Icc (-S) S ×ˢ univ := by ext y; simp [abs_le]
  rw [e]
  exact ((uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ) q ⟨abs_le.mp hq, trivial⟩

theorem halfBox_unique {S : ℝ} (hS : 0 < S) {q : Pl} (hq : q ∈ halfBox S) : UniqueDiffWithinAt ℝ (halfBox S) q := by
  have hp := Real.pi_pos
  have e : halfBox S = Icc (-S) S ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by ext y; exact and_congr abs_le abs_le
  rw [e]
  exact ((uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))) q ⟨abs_le.mp hq.1, abs_le.mp hq.2⟩

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The inner points of the full necks. -/
theorem PiecesOn.neckF_reads {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) {w : ExteriorAmbient → ℝ} {ε : ℝ} (hε : |ε| = 1) (e : EF) (a0 : 0 < G.aF e)
    (U : NeckC2HolderJet (neckDN_pos (hF e)).le α) (wF : ∀ q : Pl, |q.1| ≤ SF e → w (G.pF e + G.qF e (G.YF e q)) = ε * Jets.heightJet (neckDN_pos (hF e)).le U 0 q) {q : Pl} (q1 : |q.1| < SF e) (q2 : |q.2| < 4) :
    ReadsHeight M w {q : Pl | |q.1| ≤ SF e} (fun q => G.pF e + G.qF e (G.YF e q)) (2 * ‖U‖ / (m * (G.aF e * Real.cosh q.1))) (0, 1) q := by
  have near : ∀ᶠ y : Pl in 𝓝 q, |y.2| < 4 := (by fun_prop : ContinuousAt (fun y : Pl => |y.2|) q).eventually (gt_mem_nhds q2)
  have ch : EdgeChart M {q : Pl | |q.1| ≤ SF e} (0, 1) (m * (G.aF e * Real.cosh q.1)) (fun q => G.pF e + G.qF e (G.YF e q)) q :=
    edgeChart_domain (edge.neckF e q ⟨q1.le, q2.le⟩) q1.le (nhdsWithin_eq_iff_eventuallyEqSet.mpr (near.mono fun y hy => propext ⟨fun a => ⟨a, hy.le⟩, fun a => a.1⟩))
  have cov := (h.neck_free (.inl e) (q := q) q1.le (fun k => absurd k q1.ne)).1
  refine neck_reads (neckDN_pos (hF e)) U hε (fun q hq => hq) (fun q hq => wF q hq) ch (mul_pos hm (mul_pos a0 (Real.cosh_pos _))) (strip_unique (h.posF e) q1.le) cov fun n => ?_
  refine absurd n (ch.no_contact h.exterior (Eventually.of_forall fun t => ?_))
  change |q.1 + t * 0| ≤ SF e
  rw [mul_zero, add_zero]; exact q1.le

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The inner points of the half necks, with the edges on the sphere. -/
theorem PiecesOn.neckH_reads {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) {w : ExteriorAmbient → ℝ} {ε : ℝ} (hε : |ε| = 1) (e : EH) (a0 : 0 < G.aH e)
    (U : neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (wH : ∀ q ∈ halfBox (SH e), w (0 + G.qH e (G.YH e q)) = ε * Jets.heightJet (neckDN_pos (hH e)).le U.val 0 q) {q : Pl} (q1 : |q.1| < SH e) (q2 : |q.2| ≤ Real.pi / 2) :
    ReadsHeight M w (halfBox (SH e)) (fun q => 0 + G.qH e (G.YH e q)) (2 * ‖U.val‖ / (m * (G.aH e * Real.cosh q.1))) (0, 1) q := by
  have hp := Real.pi_pos
  have ch : EdgeChart M (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh q.1)) (fun q => 0 + G.qH e (G.YH e q)) q := by simpa only [zero_add] using edge.neckH e q ⟨q1.le, q2⟩
  have near : ∀ᶠ y : Pl in 𝓝 q, wrap y.2 = y.2 := by
    have : ∀ᶠ y : Pl in 𝓝 q, |y.2| < Real.pi := (by fun_prop : ContinuousAt (fun y : Pl => |y.2|) q).eventually (gt_mem_nhds (by linarith))
    exact this.mono fun y hy => wrap_of_abs_lt hy
  have w0 : wrap q.2 = q.2 := near.self_of_nhds
  have cov := (h.neck_free (.inr e) (q := q) ⟨q1.le, by rw [w0]; exact q2⟩ (fun k => absurd k.1 q1.ne)).1
  have en : 𝓝[pieceDomain T SF SH R (.inr (.inl e))] q = 𝓝[halfBox (SH e)] q := nhdsWithin_eq_iff_eventuallyEqSet.mpr (near.mono fun y hy => propext (by change (|y.1| ≤ SH e ∧ |wrap y.2| ≤ Real.pi / 2) ↔ _; rw [hy]; rfl))
  have cov' : 𝓝[M] (0 + G.qH e (G.YH e q)) ≤ map (fun q => 0 + G.qH e (G.YH e q)) (𝓝[halfBox (SH e)] q) := by
    have k : pieceChart G (.inr (.inl e)) q = 0 + G.qH e (G.YH e q) := by change 0 + G.qH e (G.YH e (q.1, wrap q.2)) = _; rw [w0]
    have c : 𝓝[M] (pieceChart G (.inr (.inl e)) q) ≤ map (pieceChart G (.inr (.inl e))) (𝓝[pieceDomain T SF SH R (.inr (.inl e))] q) := cov
    rw [k, en] at c
    refine c.trans (le_of_eq (Filter.map_congr ?_))
    filter_upwards [nhdsWithin_le_nhds near] with y hy
    change 0 + G.qH e (G.YH e (y.1, wrap y.2)) = _
    rw [hy]
  refine neck_reads (neckDN_pos (hH e)) U.val hε (fun q hq => hq.1) wH ch (mul_pos hm (mul_pos a0 (Real.cosh_pos _))) (halfBox_unique (h.posH e) ⟨q1.le, q2⟩) cov' fun n => ?_
  rcases q2.lt_or_eq with k | k
  · refine absurd n (ch.no_contact h.exterior ?_)
    have c : ContinuousAt (fun t : ℝ => |q.2 + t|) 0 := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds (show |q.2 + 0| < Real.pi / 2 by rwa [add_zero]))] with t ht
    refine ⟨?_, ?_⟩
    · change |q.1 + t * 0| ≤ SH e
      rw [mul_zero, add_zero]; exact q1.le
    · change |q.2 + t * 1| ≤ Real.pi / 2
      rw [mul_one]; exact le_of_lt ht
  · exact heightJet_angular_edge _ U k

/-- **`heightOn` from the readings at the cuts**: `cutF`, `cutH` are the points of the full cuts and of the half cuts. -/
theorem PiecesOn.heightOn_of_cuts {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) (hα : 0 < (α : ℝ)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (rad : ∀ i, SheetRadii (T i) R)
    (aF : ∀ e, 0 < G.aF e) (aH : ∀ e, 0 < G.aH e) {x : BrokenHeights hF hH T hR α δ} {w : ExteriorAmbient → ℝ} {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (eF1 : ∀ e, |εF e| = 1) (eH1 : ∀ e, |εH e| = 1) (σ1 : ∀ i, |σ i| = 1)
    (wF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → w (G.pF e + G.qF e (G.YF e q)) = εF e * Jets.heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 q)
    (wH : ∀ e, ∀ q ∈ halfBox (SH e), w (0 + G.qH e (G.YH e q)) = εH e * Jets.heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 q)
    (wX : ∀ i, ∀ q ∈ closedOutside (T i) R, w (G.X i q) = σ i * (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) q)
    {B μ : ℝ} (hB : ‖x‖ < B) (hμ : 2 * B ≤ μ) {s : ExteriorAmbient → ℝ}
    (sF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → 2 * ‖x.1.1 e‖ / (m * (G.aF e * Real.cosh q.1)) ≤ μ / s (G.pF e + G.qF e (G.YF e q)))
    (sH : ∀ e, ∀ q ∈ halfBox (SH e), 2 * ‖(x.1.2.2.1 e).val‖ / (m * (G.aH e * Real.cosh q.1)) ≤ μ / s (0 + G.qH e (G.YH e q)))
    (sX : ∀ i, ∀ q ∈ closedOutside (T i) R, SlopeBound (T i) B (m * filledDoublingScale (T i).d q.1) (μ / s (G.X i q)) q)
    (cutF : ∀ (p : EF × Bool) (φ : ℝ), |φ| < 4 → ∃ Zc : Pl → ExteriorAmbient, Zc (0, φ) = G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ)) ∧ Zc (0, φ) = G.X (eF p).1 (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) ∧
      ReadsHeight M w univ Zc (2 * ‖x.1.1 p.1‖ / (m * (G.aF p.1 * Real.cosh (SF p.1)))) (0, 1) (0, φ))
    (cutH : ∀ (p : EH × Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 → ∃ Zc : Pl → ExteriorAmbient, Zc (0, φ) = 0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ)) ∧ Zc (0, φ) = G.X (eH p).1 (cutCircle (T (eH p).1) R (.inr (eH p).2) φ) ∧
      ReadsHeight M w {x | |x.2| ≤ Real.pi / 2} Zc (2 * ‖(x.1.2.2.1 p.1).val‖ / (m * (G.aH p.1 * Real.cosh (SH p.1)))) (0, 1) (0, φ)) : SteklovLean.Realization.Flux.heightOn M s μ w := by
  letI : TopologicalSpace (EF ⊕ EH ⊕ I) := ⊥
  haveI : DiscreteTopology (EF ⊕ EH ⊕ I) := ⟨rfl⟩
  have n1 (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x))
  have n2 (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))
  have n3 (i : I) : ‖x.2 i‖ < B := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans_lt hB
  have x0 := norm_nonneg x
  have se (b : Bool) : |endSign b| = 1 := by cases b <;> simp [endSign]
  -- the points of the cuts
  have CF (p : EF × Bool) (φ : ℝ) (hφ : |φ| < 4) : ReadAt M w (μ / s (G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ)))) (G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ))) := by
    obtain ⟨Zc, z1, -, z3⟩ := cutF p φ hφ
    have ab : |endSign p.2 * SF p.1| = SF p.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posF p.1)]
    have k := sF p.1 (endSign p.2 * SF p.1, φ) ab.le
    rw [show Real.cosh ((endSign p.2 * SF p.1, φ) : Pl).1 = Real.cosh (SF p.1) by change Real.cosh (endSign p.2 * SF p.1) = _; rw [← Real.cosh_abs, ab]] at k
    exact ⟨_, Zc, _, _, _, z1, z3, k⟩
  have CH (p : EH × Bool) (φ : ℝ) (hφ : |φ| ≤ Real.pi / 2) : ReadAt M w (μ / s (0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ)))) (0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ))) := by
    obtain ⟨Zc, z1, -, z3⟩ := cutH p φ hφ
    have ab : |endSign p.2 * SH p.1| = SH p.1 := by rw [abs_mul, se, one_mul, abs_of_pos (h.posH p.1)]
    have k := sH p.1 (endSign p.2 * SH p.1, φ) ⟨ab.le, hφ⟩
    rw [show Real.cosh ((endSign p.2 * SH p.1, φ) : Pl).1 = Real.cosh (SH p.1) by change Real.cosh (endSign p.2 * SH p.1) = _; rw [← Real.cosh_abs, ab]] at k
    exact ⟨_, Zc, _, _, _, z1, z3, k⟩
  have all : ∀ X ∈ M, |w X| ≤ μ ∧ ReadAt M w (μ / s X) X := by
    intro X hX
    obtain ⟨k, q, hq, rfl⟩ := h.gluing.cover hM hX
    rcases k with e | e | i
    · -- a full neck
      obtain ⟨n, hn⟩ := wrap_same q.2
      have eq : pieceChart G (.inl e) q = G.pF e + G.qF e (G.YF e (q.1, wrap q.2)) := by
        have k := h.chart_periodic (.inl e) (q.1, wrap q.2) n
        rw [← hn] at k; exact k
      have q0 : |q.1| ≤ SF e := hq
      have ph : |wrap q.2| < 4 := (abs_wrap_le_pi _).trans_lt Real.pi_lt_four
      rw [eq]
      refine ⟨?_, ?_⟩
      · rw [wF e (q.1, wrap q.2) q0, abs_mul, eF1, one_mul]
        exact ((Jets.heightJet_HB _ (x.1.1 e) 0 univ).1 _ trivial).trans (by linarith [n1 e])
      · rcases q0.lt_or_eq with lt | side
        · exact ⟨_, _, _, _, (q.1, wrap q.2), rfl, h.neckF_reads (hF := hF) hm edge (eF1 e) e (aF e) (x.1.1 e) (wF e) lt ph, sF e (q.1, wrap q.2) q0⟩
        · have k := CF (e, endSide q) (wrap q.2) ph
          rwa [show endSign (e, endSide q).2 * SF (e, endSide q).1 = q.1 from endSide_spec (h.posF e) side] at k
    · -- a half neck
      have q0 : ((q.1, wrap q.2) : Pl) ∈ halfBox (SH e) := hq
      change |w (0 + G.qH e (G.YH e (q.1, wrap q.2)))| ≤ μ ∧ ReadAt M w (μ / s (0 + G.qH e (G.YH e (q.1, wrap q.2)))) (0 + G.qH e (G.YH e (q.1, wrap q.2)))
      refine ⟨?_, ?_⟩
      · rw [wH e _ q0, abs_mul, eH1, one_mul]
        exact ((Jets.heightJet_HB _ (x.1.2.2.1 e).val 0 univ).1 _ trivial).trans (by linarith [n2 e])
      · rcases (show |q.1| ≤ SH e from q0.1).lt_or_eq with lt | side
        · exact ⟨_, _, _, _, (q.1, wrap q.2), rfl, h.neckH_reads (hH := hH) hm edge (eH1 e) e (aH e) (x.1.2.2.1 e) (wH e) lt q0.2, sH e _ q0⟩
        · have k := CH (e, endSide q) (wrap q.2) q0.2
          rwa [show endSign (e, endSide q).2 * SH (e, endSide q).1 = q.1 from endSide_spec (h.posH e) side] at k
    · -- a sheet
      have hq : q ∈ closedOutside (T i) R := hq
      change |w (G.X i q)| ≤ μ ∧ ReadAt M w (μ / s (G.X i q)) (G.X i q)
      refine ⟨?_, ?_⟩
      · rw [wX i _ hq, abs_mul, σ1, one_mul]
        exact (sheet_value hδ (x.2 i) (n3 i) hq).trans hμ
      · by_cases st : ∀ j, sheetHole R (T i).tF j ≠ holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q
        · refine ⟨_, _, _, _, q, rfl, sheet_reads hα hδ hδ1 (rad i) (x.2 i) (n3 i) (σ1 i) (wX i) hq.1 (fun j => lt_of_le_of_ne (hq.2 j) (st j)) (mul_pos hm (sheetScale_pos _ _)) (edge.sheet i q hq.1 hq.2) h.exterior ?_ (sX i q hq), le_rfl⟩
          exact (h.sheet_free i hq st).trans (map_mono (nhdsWithin_mono _ fun q hq => hq.1))
        · push Not at st
          obtain ⟨j, hj⟩ := st
          obtain ⟨φ, f1, f2, f3⟩ := exists_cutCircle h.radius hj.symm
          have eX : G.X i (cutCircle (T i) R j φ) = G.X i q := by
            obtain ⟨g1, n, g2⟩ := f2
            have k := h.chartX_period i (cutCircle (T i) R j φ) n
            rw [← g2, g1] at k; exact k.symm
          rcases j with j | j
          · obtain ⟨p, hp⟩ := eF.surjective ⟨i, j⟩
            have ph : |φ| < 4 := f1.trans_lt Real.pi_lt_four
            have k := CF p φ ph
            obtain ⟨Zc, z1, z2, -⟩ := cutF p φ ph
            rw [hp] at z2
            rw [← z1, z2] at k
            have k : ReadAt M w (μ / s (G.X i (cutCircle (T i) R (.inl j) φ))) (G.X i (cutCircle (T i) R (.inl j) φ)) := k
            rwa [eX] at k
          · obtain ⟨p, hp⟩ := eH.surjective ⟨i, j⟩
            have ph : |φ| ≤ Real.pi / 2 := f3 hq.1
            have k := CH p φ ph
            obtain ⟨Zc, z1, z2, -⟩ := cutH p φ ph
            rw [hp] at z2
            rw [← z1, z2] at k
            have k : ReadAt M w (μ / s (G.X i (cutCircle (T i) R (.inr j) φ))) (G.X i (cutCircle (T i) R (.inr j) φ)) := k
            rwa [eX] at k
  exact heightOn_of_reads (fun X hX => (all X hX).1) fun X hX => (all X hX).2


end Steklov.Realization.Nonlinear
