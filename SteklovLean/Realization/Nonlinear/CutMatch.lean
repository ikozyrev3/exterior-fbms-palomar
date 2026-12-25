module

public import SteklovLean.Realization.Nonlinear.CutOuter
public import SteklovLean.Realization.Nonlinear.HalfCuts

@[expose] public section

/-! **Neck and sheet at a closed half cut**, end points on the sphere included: they agree on the cut, the neck covers the points of the collar with `ρ ≤ 0`, and the neck meets the points with `ρ ≥ 0` only on the cut. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_684d6a66_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The two-sided strip at a half cut. -/
def cutBand : Set Pl := {x | |x.2| ≤ Real.pi / 2}

/-- **The neck `N` and the sheet `X` at the cut `σ = s S`**, which is the half circle `m (0, φ)` of the sheet. -/
structure CutMatch (N X : Pl → ExteriorAmbient) (m : Pl → Pl) (s S : ℝ) : Prop where
  same : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → N (s * S, φ) = X (m (0, φ))
  cover : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ∀ U ∈ 𝓝[halfBox S] ((s * S, φ) : Pl), ∀ᶠ x in 𝓝[cutBand] ((0, φ) : Pl), x.1 ≤ 0 → ∃ v ∈ halfBox S, v ∈ U ∧ N v = X (m x)
  apart : ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ∃ U ∈ 𝓝[halfBox S] ((s * S, φ) : Pl), ∃ V ∈ 𝓝[cutBand] ((0, φ) : Pl), ∀ v ∈ U, ∀ x ∈ V, 0 ≤ x.1 → N v = X (m x) → x.1 = 0 ∧ v = (s * S, x.2)

theorem planeProj_graph (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (f : Pl → ℝ) {x : ℂ} (hx : ‖x‖ < 1) : planeProj (L.symm (L (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))))) = x := by
  have first : (articlePregluingVerticalGraphPoint f (x.re, x.im)).ofLp 0 = x.re := by simp [articlePregluingVerticalGraphPoint]
  have lt : (articlePregluingVerticalGraphPoint f (x.re, x.im)).ofLp 0 < 1 := by rw [first]; exact (Complex.re_le_norm x).trans_lt hx
  change (⟨(chartPlane (L.symm _)).1, (chartPlane (L.symm _)).2⟩ : ℂ) = x
  rw [L.symm_apply_apply, (chartPlane_chart lt).1, articlePregluingVerticalGraphProjection_point]

theorem polar_ring (R φ : ℝ) : polarPoint R (0, φ) = ⟨R * Real.cos φ, R * Real.sin φ⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [polarPoint, Jets.planeC_apply, Complex.exp_re, Complex.exp_im]

theorem halfCut_match : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R : ℝ), IsHalfCut T N X Z j θ a S s R e₀ R₀ →
    CutMatch N X (cutPoint (filledDoublingC T.d) (T.θH j) R) s S := by
  obtain ⟨e₁, R₁, h1, h2, H⟩ := halfCut_change
  obtain ⟨e₂, R₂, h3, h4, K⟩ := collar_plane_deriv
  refine ⟨min e₁ e₂, min (min R₁ R₂) (1 / 4), lt_min h1 h3, lt_min (lt_min h2 h4) (by norm_num), ?_⟩
  intro T N X Z j θ a S s R h
  have r1 : R ≤ R₁ := h.small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : R ≤ R₂ := h.small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : R ≤ 1 / 4 := h.small.trans (min_le_right _ _)
  have h' : IsHalfCut T N X Z j θ a S s R e₁ R₁ := by
    obtain ⟨ε, k1, k2, k3⟩ := h.collar
    exact { h with small := r1, collar := ⟨ε, k1, k2.trans (min_le_left _ _), k3⟩ }
  obtain ⟨-, cl⟩ := H T N X Z j θ a S s R h'
  obtain ⟨hθ, c2, c3, ⟨O, Zs, eZ, eX⟩, ⟨ε, f, Ψ, e0, e1, gr⟩, ha, hS, hs, hR, hcut, -, ⟨ε', e0', e1', hZ⟩, edge, apart, -⟩ := h
  have pi := Real.pi_gt_three
  have hc : 0 < filledDoublingC T.d := by linarith
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  set L := halfFrame (filledDoublingC T.d) θ with hL
  have hsc := filledDoublingScale_side T.pole.le T.le_half
  -- the sheet near the cut is its collar chart
  have near (x : Pl) (hx : Real.exp x.1 < 37 / 20) : X (cutPoint (filledDoublingC T.d) (T.θH j) R x) = cutChart R Z x := by
    have e : centreCoord (sheetTau T.tF (.inr j)) (mixAngle T.θF T.θH (.inr j)) (filledDoublingScale T.d (sheetTau T.tF (.inr j))) (cutPoint (filledDoublingC T.d) (T.θH j) R x) = polarPoint R x := by
      change centreCoord (Real.artanh (filledDoublingC T.d)) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) _ = _
      rw [hsc]
      exact centreCoord_cutPoint hc hR _ (by nlinarith [Real.exp_pos x.1])
    rw [eX, gluedChart_near (j := .inr j) apart (by rw [e, norm_polarPoint hR]; nlinarith), e, eZ]
    rfl
  have small : ∀ φ : ℝ, ∀ᶠ x : Pl in 𝓝 (0, φ), Real.exp x.1 < 7 / 4 := fun φ => by
    refine (by fun_prop : ContinuousAt (fun x : Pl => Real.exp x.1) (0, φ)).eventually (gt_mem_nhds ?_)
    simp; norm_num
  have cutZ (φ : ℝ) (hφ : |φ| ≤ Real.pi / 2) : planeProj (L.symm (cutChart R Z (0, φ))) = polarPoint R (0, φ) := by
    have n0 : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
    have sy : polarPoint R (0, φ) ∈ side true := by
      change 0 ≤ (polarPoint R (0, φ)).re
      rw [polarPoint_re]
      exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2))
    have z0 := gr.cut _ sy (n0.trans (by ring))
    change planeProj (L.symm (Z (polarPoint R (0, φ)))) = _
    rw [z0]
    exact planeProj_graph L f (by rw [n0]; linarith)
  refine ⟨fun φ hφ => ?_, fun φ hφ U hU => ?_, fun φ hφ => ?_⟩
  · obtain ⟨g0, -, -, ev⟩ := cl φ hφ
    have k := (ev.self_of_nhdsWithin (show ((0, φ) : Pl) ∈ {x : Pl | |x.2| ≤ Real.pi / 2} from hφ)).2.2
    rw [g0] at k
    rw [near (0, φ) (by simp; norm_num)]; exact k
  · obtain ⟨g0, sg, -, ev⟩ := cl φ hφ
    set g := cutChange L a s R Z with hg
    have cg : Tendsto g (𝓝[cutBand] (0, φ)) (𝓝 (s * S, φ)) := by have := sg.continuousWithinAt.tendsto; rwa [g0] at this
    have pos : ∀ᶠ v : Pl in 𝓝 (s * S, φ), -S < s * v.1 := by
      refine (by fun_prop : ContinuousAt (fun v : Pl => s * v.1) (s * S, φ)).eventually (lt_mem_nhds ?_)
      change -S < s * (s * S)
      rw [← mul_assoc, ss, one_mul]; linarith
    have hU' : ∀ᶠ v in 𝓝 ((s * S, φ) : Pl), v ∈ halfBox S → v ∈ U := eventually_nhdsWithin_iff.mp hU
    filter_upwards [ev, cg.eventually pos, cg.eventually hU', (small φ).filter_mono nhdsWithin_le_nhds] with x a1 a2 a3 a4 a5
    have m : g x ∈ halfBox S := by
      refine ⟨?_, a1.2.1⟩
      have : |(g x).1| = |s * (g x).1| := by rw [abs_mul, hs, one_mul]
      rw [this, abs_le]
      exact ⟨a2.le, a1.1 a5⟩
    exact ⟨g x, m, a3 m, a1.2.2.trans (near x (by linarith)).symm⟩
  · -- the neck lies over the closed disc, the outer side of the collar over the outside
    have gv : ∀ᶠ v : Pl in 𝓝 (s * S, φ), 0 < s * v.1 ∧ S - 1 / 2 ≤ |v.1| ∧ 2 * (2 / 5 * R) ≤ a * Real.cosh v.1 ∧ a * Real.cosh v.1 < 4 * (2 / 5 * R) := by
      have c1 : ContinuousAt (fun v : Pl => s * v.1) (s * S, φ) := by fun_prop
      have c2 : ContinuousAt (fun v : Pl => |v.1|) (s * S, φ) := continuous_fst.abs.continuousAt
      have c3 : ContinuousAt (fun v : Pl => a * Real.cosh v.1) (s * S, φ) := by fun_prop
      have v1 : s * (s * S) = S := by rw [← mul_assoc, ss, one_mul]
      have v2 : |s * S| = S := by rw [abs_mul, hs, one_mul, abs_of_pos hS]
      have v3 : a * Real.cosh (s * S) = R := by rw [← Real.cosh_abs, v2, hcut]
      filter_upwards [c1.eventually (lt_mem_nhds (show 0 < s * (s * S) by rw [v1]; exact hS)), c2.eventually (lt_mem_nhds (show S - 1 / 2 < |s * S| by rw [v2]; linarith)),
        c3.eventually (lt_mem_nhds (show 2 * (2 / 5 * R) < a * Real.cosh (s * S) by rw [v3]; linarith)), c3.eventually (gt_mem_nhds (show a * Real.cosh (s * S) < 4 * (2 / 5 * R) by rw [v3]; linarith))] with v b1 b2 b3 b4
        using ⟨b1, b2.le, b3.le, b4⟩
    refine ⟨{v | v ∈ halfBox S ∧ 0 < s * v.1 ∧ S - 1 / 2 ≤ |v.1| ∧ 2 * (2 / 5 * R) ≤ a * Real.cosh v.1 ∧ a * Real.cosh v.1 < 4 * (2 / 5 * R)}, ?_, {x | |x.2| ≤ Real.pi / 2 ∧ Real.exp x.1 < 7 / 4}, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, gv.filter_mono nhdsWithin_le_nhds] with v b1 b2 using ⟨b1, b2⟩
    · filter_upwards [self_mem_nhdsWithin, (small φ).filter_mono nhdsWithin_le_nhds] with x b1 b2 using ⟨b1, b2⟩
    · rintro v ⟨⟨v1, v2⟩, b1, b2, b3, b4⟩ x ⟨x2, x3⟩ x1 e
      have nv : ‖ringC a v‖ = a * Real.cosh v.1 := norm_ringC ha v
      have le : a * Real.cosh v.1 ≤ R := by
        rw [← hcut, ← Real.cosh_abs v.1]
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_abs, abs_of_pos hS]; exact v1)) ha.le
      have pN : planeProj (L.symm (N v)) = ringC a v := by
        rw [gr.neck v b1 b2 v2 b3 b4]
        exact planeProj_graph L f (by rw [nv]; linarith)
      rw [near x (by linarith)] at e
      have key : planeProj (L.symm (cutChart R Z x)) = ringC a v := by rw [← e, pN]
      rcases x1.lt_or_eq with x1 | x1
      · exfalso
        have co : ContinuousWithinAt (fun y => planeProj (L.symm (Z y))) (side true) (polarPoint R x) := by
          have re : 0 ≤ (polarPoint R x).re := by
            rw [polarPoint_re]
            exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp x2).1 (abs_le.mp x2).2))
          have n1 : ‖polarPoint R x‖ = R * Real.exp x.1 := norm_polarPoint hR x
          have ex1 := Real.one_lt_exp_iff.mpr x1
          rcases re.lt_or_eq with r | r
          · exact ((K ε' _ R θ _ c2 c3 hR r2 e0' (e1'.trans (min_le_right _ _)) hZ _ r (by rw [n1]; nlinarith) (by rw [n1]; nlinarith)).1).continuousAt.continuousWithinAt
          · -- a point of the edge
            have cZ : ContinuousWithinAt Z (side true) (polarPoint R x) := (edge _ r.symm (by rw [n1]; nlinarith) (by rw [n1]; nlinarith)).continuousWithinAt
            have col := gr.collar (polarPoint R x) re (by rw [n1]; nlinarith) (by rw [n1]; nlinarith)
            have lt : ‖Ψ (polarPoint R x)‖ < 1 := by
              have := norm_le_norm_add_norm_sub' (Ψ (polarPoint R x)) (polarPoint R x)
              rw [n1] at this
              nlinarith [col.2.1]
            have lt' : (articlePregluingVerticalGraphPoint f ((Ψ (polarPoint R x)).re, (Ψ (polarPoint R x)).im)).ofLp 0 < 1 := by
              have : (articlePregluingVerticalGraphPoint f ((Ψ (polarPoint R x)).re, (Ψ (polarPoint R x)).im)).ofLp 0 = (Ψ (polarPoint R x)).re := by simp [articlePregluingVerticalGraphPoint]
              rw [this]; exact (Complex.re_le_norm _).trans_lt lt
            have cP : ContinuousAt (fun X => planeProj (L.symm X)) (Z (polarPoint R x)) := by
              have c' : ContinuousAt (fun X => chartPlane (L.symm X)) (Z (polarPoint R x)) := by
                refine ContinuousAt.comp (g := chartPlane) ?_ L.symm.continuous.continuousAt
                rw [col.2.2, L.symm_apply_apply]
                exact (chartPlane_chart lt').2.continuousAt
              exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp c'
            exact cP.comp_continuousWithinAt cZ
        have lt := close_outside_closed (W := fun y => planeProj (L.symm (Z y))) hR (fun y y0 y1 y2 => K ε' _ R θ _ c2 c3 hR r2 e0' (e1'.trans (min_le_right _ _)) hZ y y0 y1 y2) (fun ψ hψ => cutZ ψ hψ.le) x2 x1 x3 co
        change R < ‖planeProj (L.symm (cutChart R Z x))‖ at lt
        rw [key, nv] at lt
        linarith
      · have ex : x = (0, x.2) := Prod.ext x1.symm rfl
        rw [ex, cutZ _ x2, polar_ring] at key
        have nR : a * Real.cosh v.1 = R := by
          rw [← nv, ← key, ← polar_ring, norm_polarPoint hR]; simp
        have cS : Real.cosh v.1 = Real.cosh S := mul_left_cancel₀ ha.ne' (nR.trans hcut.symm)
        have aS : |v.1| = S := Real.cosh_strictMonoOn.injOn (show (0 : ℝ) ≤ |v.1| from abs_nonneg _) (show (0 : ℝ) ≤ S from hS.le) (by rw [Real.cosh_abs]; exact cS)
        have sv : s * v.1 = S := by rw [← abs_of_pos b1, abs_mul, hs, one_mul, aS]
        have v1' : v.1 = s * S := by rw [← sv, ← mul_assoc, ss, one_mul]
        have im := congrArg Complex.im key
        change R * Real.sin x.2 = a * (Real.cosh v.1 * Real.sin v.2) at im
        rw [← mul_assoc, nR] at im
        have : x.2 = v.2 := Real.injOn_sin (abs_le.mp x2) (abs_le.mp v2) (mul_left_cancel₀ hR.ne' im)
        exact ⟨x1.symm, Prod.ext v1' this.symm⟩


end Steklov.Realization.Nonlinear
