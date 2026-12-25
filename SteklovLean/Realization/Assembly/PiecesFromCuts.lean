module

public import SteklovLean.Realization.Assembly.ActualInverse
public import SteklovLean.Realization.Assembly.HalfCutLink
public import SteklovLean.Realization.Assembly.PiecesOn
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts

@[expose] public section

/-! **The data `PiecesOn` from the cuts and the charts with edge.** `exists_piecesOn`: for cuts with constants `e₀, R₀` which do not depend on the surface, `CutsPlaced` and `AreEdgeCharts` give the links at all cuts. What remains are statements on the surface: it is exterior and has charts, the rims lie on the unit sphere, the sheets go to infinity, and one point has one preimage. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_c9d03d1e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- **The pieces from the cuts.** -/
theorem exists_piecesOn : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (EF EH I : Type) (T : I → ReferenceSheet) (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R m : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (M : Set ExteriorAmbient),
    0 < m → 0 < R → CutsPlaced G SF SH R eF eH e₀ R₀ → G.AreEdgeCharts SF SH R m M → (∀ e x, G.YF e (x + (0, 2 * Real.pi)) = G.YF e x) → (∀ i a b, G.X i (a, b + 2 * Real.pi) = G.X i (a, b)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = Y) →
    (∀ e, ∀ x ∈ halfBox (SH e), |x.2| = Real.pi / 2 → ‖0 + G.qH e (G.YH e x)‖ = 1) → (∀ i, ∀ x ∈ closedOutside (T i) R, x.1 = filledDoublingA (T i).d → ‖G.X i x‖ = 1) →
    (∀ Y ∈ M, ∃ U ∈ 𝓝 Y, ∃ B : ℝ, ∀ i, ∀ q ∈ closedOutside (T i) R, G.X i q ∈ U → q.1 ≤ B) →
    (∃ i, ∃ q₀ ∈ closedOutside (T i) R, ∀ k, ∀ q ∈ pieceDomain T SF SH R k, pieceChart G k q = G.X i q₀ → k = .inr (.inr i) ∧ SamePoint q q₀) → PiecesOn G SF SH R eF eH M := by
  obtain ⟨e₁, R₁, h1, h2, r1, HF⟩ := fullCut_constants
  obtain ⟨e₂, R₂, h3, h4, HL⟩ := Wide.halfCut_link
  obtain ⟨K₀, e₃, R₃, -, h5, h6, HH⟩ := Wide.halfCut_constants
  refine ⟨min e₁ (min e₂ e₃), min R₁ (min R₂ R₃), lt_min h1 (lt_min h3 h5), lt_min h2 (lt_min h4 h6), ?_⟩
  intro EF EH I T G SF SH R m eF eH M hm hR cuts edge perF perX ext charts rimH rimX far one
  have full (p : EF × Bool) : ∃ (Z : ℂ → ExteriorAmbient) (c : ℝ) (hc : 0 < c) (hc1 : c < 1), IsFullCut (T (eF p).1) hc hc1 (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₁ R₁ := by
    obtain ⟨-, Z, c, hc, hc1, -, h⟩ := cuts.full p
    obtain ⟨ε, a1, a2, a3⟩ := h.collar
    exact ⟨Z, c, hc, hc1, { h with small := h.small.trans (min_le_left _ _), collar := ⟨ε, a1, a2.trans (min_le_left _ _), a3⟩ }⟩
  have half (p : EH × Bool) : ∃ (Z : ℂ → ExteriorAmbient) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), Wide.IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R (min e₂ e₃) (min R₂ R₃) := by
    obtain ⟨Z, θ, L, -, h⟩ := cuts.half p
    exact ⟨Z, θ, L, h.mono (min_le_right _ _) (min_le_right _ _)⟩
  have posF (e : EF) : 0 < SF e ∧ 0 < G.aF e := by obtain ⟨Z, c, hc, hc1, h⟩ := full (e, true); exact ⟨h.length, h.waist⟩
  have posH (e : EH) : 0 < SH e ∧ 0 < G.aH e := by obtain ⟨Z, θ, L, h⟩ := half (e, true); exact ⟨h.length, h.waist⟩
  have edgeF : ∀ e, ∀ x ∈ fullBox (SF e), ∃ r, 0 < r ∧ EdgeChart M (fullBox (SF e)) (0, 1) r (fun y => G.pF e + G.qF e (G.YF e y)) x := fun e x hx => ⟨_, mul_pos hm (mul_pos (posF e).2 (Real.cosh_pos _)), edge.neckF e x hx⟩
  have edgeH : ∀ e, ∀ x ∈ halfBox (SH e), ∃ r, 0 < r ∧ EdgeChart M (halfBox (SH e)) (0, 1) r (fun y => 0 + G.qH e (G.YH e y)) x := fun e x hx => ⟨_, mul_pos hm (mul_pos (posH e).2 (Real.cosh_pos _)), by simpa only [zero_add] using edge.neckH e x hx⟩
  have edgeX : ∀ i, ∀ x ∈ closedOutside (T i) R, ∃ r, 0 < r ∧ EdgeChart M {q | filledDoublingA (T i).d ≤ q.1} (1, 0) r (G.X i) x := fun i x hx => ⟨_, mul_pos hm (sheetScale_pos _ _), edge.sheet i x hx.1 hx.2⟩
  have small : ∀ i, ∀ j : Fin (T i).γ ⊕ Fin (T i).β, R < 3 * filledDoublingScale (T i).d (sheetTau (T i).tF j) := by
    rintro i (j | j)
    · obtain ⟨p, hp⟩ := eF.surjective ⟨i, j⟩
      obtain ⟨Z, c, hc, hc1, h⟩ := full p
      rw [hp] at h
      have a := h.far
      rw [← h.scale] at a
      have b := h.small
      change R < 3 * filledDoublingScale (T i).d ((T i).tF j).val
      linarith
    · obtain ⟨p, hp⟩ := eH.surjective ⟨i, j⟩
      obtain ⟨Z, θ, L, h⟩ := half p
      have b := (HH _ _ _ _ _ _ _ _ _ _ _ (h.mono (min_le_right _ _) (min_le_right _ _))).1
      rw [hp] at h
      have a := h.lower
      change R < 3 * filledDoublingScale (T i).d (filledDoublingA (T i).d)
      rw [filledDoublingScale_side (T i).pole.le (T i).le_half]
      change 1 / 2 ≤ filledDoublingC (T i).d at a
      linarith
  have apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j) := by
    rintro i q (j | j)
    · obtain ⟨p, hp⟩ := eF.surjective ⟨i, j⟩
      obtain ⟨Z, c, hc, hc1, h⟩ := full p
      rw [hp] at h
      exact h.apart q (.inl j)
    · obtain ⟨p, hp⟩ := eH.surjective ⟨i, j⟩
      obtain ⟨Z, θ, L, h⟩ := half p
      rw [hp] at h
      exact h.apart q (.inr j)
  refine { posF := fun e => (posF e).1, posH := fun e => (posH e).1, radius := hR, small := small, apart := apart, periodF := perF, periodX := perX, exterior := ext, charts := charts, edgeF := edgeF, edgeH := edgeH, edgeX := edgeX, rimH := rimH, rimX := rimX
           linkF := fun p φ => ?_, linkH := fun p φ hφ => ?_, far := far, one := one }
  · obtain ⟨Z, c, hc, hc1, h⟩ := full p
    have reg := (HF _ c hc hc1 _ _ Z _ _ _ _ R h φ).1
    refine ⟨cutChart R Z, _, ?_, by rw [nhdsWithin_univ]; exact reg.coord.cut⟩
    have hl := sheetScale_pos (T (eF p).1) ((T (eF p).1).tF (eF p).2).val
    have sm : R ≤ filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := by
      have a := h.far
      rw [← h.scale] at a
      have b := h.small
      linarith
    have cm : ContDiff ℝ 1 (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) := fullCutPoint_contDiff _ _ _ _
    have memN {a : Pl} (ha : |a.1| ≤ SF p.1) : G.pF p.1 + G.qF p.1 (G.YF p.1 a) ∈ M := by
      obtain ⟨n, hn⟩ := wrap_same a.2
      have pr : Function.Periodic (fun t => G.YF p.1 (a.1, t)) (2 * Real.pi) := fun t => by simpa using perF p.1 (a.1, t)
      have e : G.YF p.1 a = G.YF p.1 (a.1, wrap a.2) := by
        have := pr.int_mul n (wrap a.2)
        rw [← this]
        exact congrArg (G.YF p.1) (Prod.ext rfl hn)
      obtain ⟨r, -, ch⟩ := edgeF p.1 _ (PiecesOn.mem_boxF ha)
      rw [e]; exact ch.into.self_of_nhdsWithin ch.mem
    have se : |endSign p.2| = 1 := h.sign
    refine reg.link se (posF p.1).1 cm.continuous (closedOutside_closed _ _) (fun q hq => ⟨le_of_lt hq.1, fun j => le_of_lt (hq.2.2 j)⟩) ?_ (cm.differentiable (by norm_num) _) (eventually_nhdsWithin_of_forall fun a ha => memN ha)
      (eventually_nhdsWithin_of_forall fun a ha => by obtain ⟨r, -, ch⟩ := edgeX _ a ha; exact ch.into.self_of_nhdsWithin ch.mem) ?_
    · have ex : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Real.exp x.1 < 37 / 20 := (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (by simp; norm_num))
      filter_upwards [ex] with x hx x0 k
      have a := k.2 (.inl (eF p).2)
      have b := fullCutPoint_hole (t := ((T (eF p).1).tF (eF p).2).val) (θ := (T (eF p).1).θF (eF p).2) hl hR sm hx
      have a : R / filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val ≤ holeDist ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) _ := a
      rw [b] at a
      have := mul_lt_mul_of_pos_left (show Real.exp x.1 < 1 by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr x0) (div_pos hR hl)
      linarith
    · have g0 := reg.coord.cut.self_of_nhds rfl
      have e := reg.neck.self_of_nhds
      rw [← e, g0]
      refine charts _ (memN ?_)
      change |endSign p.2 * SF p.1| ≤ SF p.1
      rw [abs_mul, se, one_mul, abs_of_pos (posF p.1).1]
  · obtain ⟨Z, θ, L, h⟩ := half p
    have hp := Real.pi_pos
    have cl := (HH _ _ _ _ _ _ _ _ _ _ _ (h.mono (min_le_right _ _) (min_le_right _ _))).2.2
    have se : |endSign p.2| = 1 := h.sign
    refine ⟨_, _, HL _ _ _ Z _ θ L _ _ _ R (h.mono (min_le_left _ _) (min_le_left _ _)) M ext charts φ hφ (edgeH p.1 _ ⟨?_, hφ⟩) (edgeX _), ?_⟩
    · change |endSign p.2 * SH p.1| ≤ SH p.1
      rw [abs_mul, se, one_mul, abs_of_pos (posH p.1).1]
    · refine eventually_nhdsWithin_of_forall fun x hx x0 => ?_
      have := (cl x.2 hx).1
      rwa [show ((0, x.2) : Pl) = x from Prod.ext x0.symm rfl] at this


end Steklov.Realization.Nonlinear
