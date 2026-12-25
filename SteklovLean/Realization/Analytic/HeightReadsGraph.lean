module

public import SteklovLean.Realization.Analytic.AmplitudeSource
public import SteklovLean.Realization.Analytic.PieceNormal
public import SteklovLean.Realization.Assembly.GlobalHeightOn
public import SteklovLean.Realization.Nonlinear.SurfaceScaleClosed

@[expose] public section

/-! **The height of an element of `X_M` is read by its broken data.** `w` is the function on `M` of an element `x` of `X_M` (`IsHeightOf`), `ν` the unit normal of `M` which is the signed normal of the chart in every piece, with the same signs. Then the graph of `w` over `M` is, in the inner part of every chart, the graph of the component of `x` (`ReadsGraph`).
`PiecesOn.dense`: the inner parts of the charts are dense in the surface. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal RealInnerProductSpace
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local instance localInstance_f143364b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- An edge chart is a chart of the surface at the inner points of its domain. -/
theorem inner_surfaceChart {M : Set ExteriorAmbient} {D : Set Pl} {ξ x : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} (h : EdgeChart M D ξ r Y x) (hr : 0 < r) (hD : D ∈ 𝓝 x) (cv : Convex ℝ D) (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (ch : ∀ X ∈ M, ∃ Φ D' y, surfaceChart M Φ D' y ∧ Φ y = X) : surfaceChart M Y D x := by
  obtain ⟨m, inj⟩ := h.interior hD hr
  obtain ⟨Ψ, D', z, c, ez⟩ := ch _ m
  obtain ⟨E, hE⟩ := h.extends_
  have e : Y =ᶠ[𝓝 x] E := by have := hE.eq; rwa [nhdsWithin_eq_nhds.mpr hD] at this
  exact chart_of_immersion c ext (hE.smooth.congr_of_eventuallyEq e) inj cv ⟨x, mem_interior_iff_mem_nhds.mpr hD⟩ h.mem h.into ez.symm (.inl hD)

/-- Smoothness and injectivity are invariant under a period. -/
theorem immersed_of_period {Y : Pl → ExteriorAmbient} {c p : Pl} (per : ∀ y, Y (y + c) = Y y) (s : ContDiffAt ℝ 2 Y (p + c)) (inj : Injective (fderiv ℝ Y (p + c))) : ContDiffAt ℝ 2 Y p ∧ Injective (fderiv ℝ Y p) := by
  have e : (fun y => Y (y + c)) = Y := funext per
  have k := fderiv_comp_add_right (𝕜 := ℝ) (f := Y) (x := p) c
  rw [e] at k
  have s' : ContDiffAt ℝ 2 (fun y => Y (y + c)) p := ContDiffAt.comp (g := Y) (f := fun y => y + c) p s (by fun_prop)
  rw [e] at s'
  exact ⟨s', by rw [k]; exact inj⟩

/-- **The reading in one chart.** -/
theorem readsGraphAt_of_chart {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hν : unitNormalOn M ν) (hw : ∀ X ∈ M, |w X| < η) {E : Pl → ExteriorAmbient} {D O : Set Pl} {p : Pl} (c : surfaceChart M E D p) (hO : O ∈ 𝓝 p) (sub : O ⊆ D) {u : Pl → ℝ} (cu : ContinuousAt u p) {ε : ℝ} (hε : |ε| = 1)
    (n : ∀ q ∈ O, ν (E q) = ε • chartNormal E q) (v : ∀ q ∈ O, w (E q) = ε * u q) : ReadsGraphAt M ν β w E u p := by
  have hD : D ∈ 𝓝 p := mem_of_superset hO sub
  have nh : 𝓝[D] p = 𝓝 p := nhdsWithin_eq_nhds.mpr hD
  have up : |u p| < η := by
    have k := hw _ (chart_point c)
    rwa [v p (mem_of_mem_nhds hO), abs_mul, hε, one_mul] at k
  have near := c.nearby
  rw [nh] at near
  obtain ⟨-, -, -, g⟩ := graph_reading (w := w) fl hV ext hν c cu.continuousWithinAt up (by
    rw [nh]
    filter_upwards [hO, near] with z h1 h2
    have n1 : ‖chartNormal E z‖ = 1 := unitCross_norm h2.inj
    rw [v z h1, n z h1, real_inner_smul_left, real_inner_self_eq_norm_sq, n1, one_pow, mul_one])
  rw [nh] at g
  exact ⟨⟨D, c, mem_interior_iff_mem_nhds.mpr hD⟩, g⟩

theorem box_nhds {S : ℝ} {p : Pl} (h : |p.1| < S) : {q : Pl | |q.1| < S} ∈ 𝓝 p := (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds h
theorem angle_nhds {S : ℝ} {p : Pl} (h : |p.2| < S) : {q : Pl | |q.2| < S} ∈ 𝓝 p := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds h

variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {M : Set ExteriorAmbient}

/-- Points of the image of a closure are limits of the image. -/
theorem frequently_of_closure {D O : Set Pl} {Y : Pl → ExteriorAmbient} {q : Pl} {P : ExteriorAmbient → Prop} (c : ContinuousWithinAt Y D q) (into : ∀ y ∈ O, Y y ∈ M) (sub : O ⊆ D) (cl : q ∈ closure O) (hP : ∀ y ∈ O, P (Y y)) : ∃ᶠ X in 𝓝[M] (Y q), P X := by
  have : (𝓝[O] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  have t : Tendsto Y (𝓝[O] q) (𝓝[M] (Y q)) := tendsto_nhdsWithin_iff.mpr ⟨(c.mono sub).tendsto, by filter_upwards [self_mem_nhdsWithin] with y hy using into y hy⟩
  exact t.frequently (Eventually.frequently (by filter_upwards [self_mem_nhdsWithin] with y hy using hP y hy))

theorem strip_closure {S : ℝ} (hS : 0 < S) {q : Pl} (hq : |q.1| ≤ S) : q ∈ closure {y : Pl | |y.1| < S} := by
  have c : Continuous fun t : ℝ => ((t * q.1, q.2) : Pl) := by fun_prop
  have t : Tendsto (fun t : ℝ => ((t * q.1, q.2) : Pl)) (𝓝[<] 1) (𝓝 q) := by
    have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with t (h1 : t < 1) (h0 : 0 < t)
  change |t * q.1| < S
  rw [abs_mul, abs_of_pos h0]
  nlinarith [abs_nonneg q.1]

/-- **The inner parts of the charts are dense in the surface.** -/
theorem PiecesOn.dense [Finite EF] [Finite EH] [Finite I] (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M) : ∀ X ∈ M, ∃ᶠ Y in 𝓝[M] X, (∃ e, ∃ p : Pl, |p.1| < SF e ∧ Y = G.pF e + G.qF e (G.YF e p)) ∨
    (∃ e, ∃ p : Pl, |p.1| < SH e ∧ |p.2| < Real.pi / 2 ∧ Y = 0 + G.qH e (G.YH e p)) ∨ ∃ i, ∃ p : Pl, filledDoublingA (T i).d < p.1 ∧ (T i).outside R p ∧ Y = G.X i p := by
  let P : ExteriorAmbient → Prop := fun Y => (∃ e, ∃ p : Pl, |p.1| < SF e ∧ Y = G.pF e + G.qF e (G.YF e p)) ∨
    (∃ e, ∃ p : Pl, |p.1| < SH e ∧ |p.2| < Real.pi / 2 ∧ Y = 0 + G.qH e (G.YH e p)) ∨ ∃ i, ∃ p : Pl, filledDoublingA (T i).d < p.1 ∧ (T i).outside R p ∧ Y = G.X i p
  have atF (e : EF) (q : Pl) (hq : |q.1| ≤ SF e) : ∃ᶠ X in 𝓝[M] (pieceChart G (.inl e) q), P X :=
    frequently_of_closure (O := {y : Pl | |y.1| < SF e}) (h.chart_continuous (.inl e) q hq) (fun y hy => h.chart_into (.inl e) (show |y.1| ≤ SF e from (show |y.1| < SF e from hy).le)) (fun y hy => (show |y.1| < SF e from hy).le) (strip_closure (h.posF e) hq)
      fun y hy => .inl ⟨e, y, hy, rfl⟩
  have atH (e : EH) (q : Pl) (hq : q ∈ halfBox (SH e)) : ∃ᶠ X in 𝓝[M] (0 + G.qH e (G.YH e q)), P X := by
    obtain ⟨r, r0, ch⟩ := h.edgeH e q hq
    have sub : neckInterior true (SH e) ⊆ halfBox (SH e) := fun y hy => ⟨hy.1.le, (hy.2 rfl).le⟩
    refine frequently_of_closure (Y := fun y => 0 + G.qH e (G.YH e y)) ch.continuousWithinAt_edge (fun y hy => ?_) sub (halfBox_closure (h.posH e) hq) fun y hy => .inr (.inl ⟨e, y, hy.1, hy.2 rfl, rfl⟩)
    obtain ⟨_, _, c⟩ := h.edgeH e y (sub hy)
    exact c.into.self_of_nhdsWithin c.mem
  intro X hX
  change ∃ᶠ Y in 𝓝[M] X, P Y
  let _ : TopologicalSpace (EF ⊕ EH ⊕ I) := ⊥
  have : DiscreteTopology (EF ⊕ EH ⊕ I) := ⟨rfl⟩
  obtain ⟨k, q, hq, rfl⟩ := h.gluing.cover hM hX
  rcases k with e | e | i
  · exact atF e q hq
  · exact atH e (q.1, wrap q.2) hq
  · by_cases cut : ∃ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q = sheetHole R (T i).tF j
    · obtain ⟨j, hj⟩ := cut
      obtain ⟨φ, f1, ⟨g1, n, g2⟩, f3⟩ := exists_cutCircle h.radius hj
      have same : pieceChart G (.inr (.inr i)) q = G.X i (cutCircle (T i) R j φ) := by
        have k := h.chartX_period i (cutCircle (T i) R j φ) n
        rw [g1, ← g2] at k
        exact k
      rw [same]
      rcases j with j | j
      · obtain ⟨⟨e, b⟩, hp⟩ := eF.surjective ⟨i, j⟩
        have sd : endSide ((endSign b * SF e, φ) : Pl) = b := endSide_eq (h.posF e) rfl
        have hs : |endSign b * SF e| = SF e := by rw [abs_mul, abs_of_pos (h.posF e), endSign_unit, one_mul]
        have k := (h.endF e (q := (endSign b * SF e, φ)) hs).1
        dsimp only at k
        rw [sd, hp] at k
        rw [k]
        exact atF e _ hs.le
      · obtain ⟨⟨e, b⟩, hp⟩ := eH.surjective ⟨i, j⟩
        have f4 : |φ| ≤ Real.pi / 2 := f3 hq.1
        have w : wrap φ = φ := wrap_of_abs_lt (by linarith [Real.pi_pos])
        have sd : endSide ((endSign b * SH e, φ) : Pl) = b := endSide_eq (h.posH e) rfl
        have hs : |endSign b * SH e| = SH e := by rw [abs_mul, abs_of_pos (h.posH e), endSign_unit, one_mul]
        have k := (h.endH e (q := (endSign b * SH e, φ)) hs (by rw [w]; exact f4)).1
        dsimp only at k
        rw [sd, w, hp] at k
        rw [k]
        change ∃ᶠ Y in 𝓝[M] (0 + G.qH e (G.YH e (_, wrap φ))), P Y
        rw [w]
        exact atH e _ ⟨hs.le, f4⟩
    · push Not at cut
      have st (j) : sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q := lt_of_le_of_ne (hq.2 j) (cut j).symm
      let O : Set Pl := {y | filledDoublingA (T i).d < y.1 ∧ (T i).outside R y}
      have sub : O ⊆ closedOutside (T i) R := fun y hy => ⟨hy.2.1, fun j => (hy.2.2 j).le⟩
      refine frequently_of_closure (O := O) (h.chart_continuous (.inr (.inr i)) q hq) (fun y hy => h.chart_into (.inr (.inr i)) (sub hy)) sub ?_ fun y hy => .inr (.inr ⟨i, y, hy.1, hy.2, rfl⟩)
      have c : Continuous fun t : ℝ => ((q.1 + t, q.2) : Pl) := by fun_prop
      have t : Tendsto (fun t : ℝ => ((q.1 + t, q.2) : Pl)) (𝓝[>] 0) (𝓝 q) := by
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine mem_closure_of_tendsto t ?_
      have ev : ∀ᶠ y : Pl in 𝓝 q, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) y := eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (st j))
      filter_upwards [t.eventually ev, self_mem_nhdsWithin] with t h1 (h2 : 0 < t)
      have a : filledDoublingA (T i).d < q.1 + t := by have : filledDoublingA (T i).d ≤ q.1 := hq.1; linarith
      exact ⟨a, a.le, h1⟩

variable {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ}

/-- **The graph of the height of an element of `X_M` is read by the element.** -/
theorem IsHeightOf.readsGraph [Fintype EF] [Fintype EH] [Fintype I] {m : ℝ} {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} {x : BrokenHeights hF hH T hR α δ} {w : ExteriorAmbient → ℝ} (k : IsHeightOf G M m εF εH σ x w) (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M)
    {ν : ExteriorAmbient → ExteriorAmbient} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (hν : unitNormalOn M ν) (hw : ∀ X ∈ M, |w X| < η)
    (σ1 : ∀ i, |σ i| = 1) (eF1 : ∀ e, |εF e| = 1) (eH1 : ∀ e, |εH e| = 1) (nF : ∀ e, ∀ q : Pl, |q.1| < SF e → ν (G.pF e + G.qF e (G.YF e q)) = εF e • chartNormal (fun y => G.pF e + G.qF e (G.YF e y)) q)
    (nH : ∀ e, ∀ q : Pl, |q.1| < SH e → |q.2| < Real.pi / 2 → ν (0 + G.qH e (G.YH e q)) = εH e • chartNormal (fun y => 0 + G.qH e (G.YH e y)) q)
    (nX : ∀ i, ∀ q ∈ closedOutside (T i) R, filledDoublingA (T i).d < q.1 → ν (G.X i q) = σ i • chartNormal (G.X i) q) : G.ReadsGraph M ν β w x := by
  refine ⟨fun e p hp => ?_, fun e p hp hφ => ?_, fun i p ha ho => ?_, h.dense hM⟩
  · -- a full neck, shifted to one period
    obtain ⟨n, hn⟩ := wrap_same p.2
    have per (y : Pl) : G.YF e (y.1, y.2 + n * (2 * Real.pi)) = G.YF e y := h.chartF_period e y n
    have O1 : {q : Pl | |q.1| < SF e} ∈ 𝓝 p := box_nhds hp
    have c0 : surfaceChart M (fun y => G.pF e + G.qF e (G.YF e y)) (strip (SF e)) p := by
      obtain ⟨r, r0, ch⟩ := h.edgeStrip e (q := (p.1, wrap p.2)) hp.le ((abs_wrap_le_pi _).trans_lt Real.pi_lt_four)
      have s0 : strip (SF e) ∈ 𝓝 ((p.1, wrap p.2) : Pl) := mem_of_superset (box_nhds (p := (p.1, wrap p.2)) hp) fun _ h => (show |_| < SF e from h).le
      have s1 : strip (SF e) ∈ 𝓝 p := mem_of_superset O1 fun _ h => (show |_| < SF e from h).le
      obtain ⟨m, inj⟩ := ch.interior s0 r0
      obtain ⟨E, hE⟩ := ch.extends_
      have e1 := hE.eq
      rw [nhdsWithin_eq_nhds.mpr s0] at e1
      have cY := hE.smooth.congr_of_eventuallyEq e1
      have ep : p + ((0, -(n * (2 * Real.pi))) : Pl) = (p.1, wrap p.2) := Prod.ext (add_zero _) (by change p.2 + -_ = _; linarith)
      obtain ⟨cY', inj'⟩ := immersed_of_period (Y := fun y => G.pF e + G.qF e (G.YF e y)) (c := (0, -(n * (2 * Real.pi)))) (p := p) (fun y => by
        rw [show y + ((0, -(n * (2 * Real.pi))) : Pl) = (y.1, y.2 + -(n * (2 * Real.pi))) from Prod.ext (add_zero _) rfl, ← per (y.1, y.2 + -(n * (2 * Real.pi)))]
        simp) (by rw [ep]; exact cY) (by rw [ep]; exact inj)
      have m' : G.pF e + G.qF e (G.YF e p) ∈ M := h.chart_into (.inl e) (q := p) hp.le
      obtain ⟨Ψ, D', z, c, ez⟩ := h.charts _ m'
      exact chart_of_immersion c h.exterior cY' inj' (strip_convex _) (strip_fat (h.posF e)) hp.le (by filter_upwards [self_mem_nhdsWithin] with y hy using h.chart_into (.inl e) (q := y) hy) ez.symm (.inl s1)
    exact readsGraphAt_of_chart fl hV h.exterior hν hw c0 O1 (fun _ h => (show |_| < SF e from h).le)
      ((heightJet_contDiffOn_closed (neckDN_pos (hF e)) _).continuousOn.continuousAt (mem_of_superset O1 fun _ h => (show |_| < SF e from h).le)) (eF1 e) (fun q hq => nF e q hq) (fun q hq => k.neckF e q (show |q.1| < SF e from hq).le)
  · have O1 : {q : Pl | |q.1| < SH e} ∩ {q : Pl | |q.2| < Real.pi / 2} ∈ 𝓝 p := inter_mem (box_nhds hp) (angle_nhds hφ)
    have sub : {q : Pl | |q.1| < SH e} ∩ {q : Pl | |q.2| < Real.pi / 2} ⊆ halfBox (SH e) := fun q hq => ⟨(show |q.1| < SH e from hq.1).le, (show |q.2| < Real.pi / 2 from hq.2).le⟩
    obtain ⟨r, r0, ch⟩ := h.edgeH e p ⟨hp.le, hφ.le⟩
    exact readsGraphAt_of_chart fl hV h.exterior hν hw (inner_surfaceChart ch r0 (mem_of_superset O1 sub) (halfBox_convex _) h.exterior h.charts) O1 sub
      ((heightJet_contDiffOn_closed (neckDN_pos (hH e)) _).continuousOn.continuousAt (mem_of_superset (box_nhds hp) fun _ h => (show |_| < SH e from h).le)) (eH1 e) (fun q hq => nH e q hq.1 hq.2) (fun q hq => k.neckH e q (sub hq))
  · have O1 := outside_open (T i) R ha ho
    obtain ⟨r, r0, ch⟩ := h.edgeX i p ⟨ho.1, fun j => (ho.2 j).le⟩
    exact readsGraphAt_of_chart fl hV h.exterior hν hw (inner_surfaceChart ch r0 (sideSet_interior _ ha) (sideSet_convex _) h.exterior h.charts) O1 (fun q hq => hq.1.le)
      ((((SheetHeightData.mk (T i) R hR α δ).isHeight (x.2 i)).regular p ho).interior ha).continuousAt (σ1 i) (fun q hq => nX i q ⟨hq.2.1, fun j => (hq.2.2 j).le⟩ hq.1) (fun q hq => k.sheet i q ⟨hq.2.1, fun j => (hq.2.2 j).le⟩)


end Steklov.Realization.Nonlinear
