module

public import SteklovLean.Realization.Analytic.SheetInhomogeneous
public import SteklovLean.Realization.Analytic.StripTraces

@[expose] public section

/-! **The traces of a height on a sheet with holes are bounded by its height norm.** A field that is regular outside the holes, satisfies
the Neumann condition, and has height norm at most `M` has value traces in `T²` of norm at most `M` and derivative traces in `T¹` of norm
at most `3 M` on all cuts, with constants independent of the sheet and of `R`. In log-polar coordinates `(-log ρ, φ)` around a centre the
derivative `-R ∂_r` on the cut is the derivative in the first variable. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_f6f7577b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section local_cut
variable {a t0 c k R κ : ℝ} {u : ℝ × ℝ → ℝ}

/-- The derivative along a ray at the cut in log-polar coordinates. -/
theorem ray_hasDerivWithinAt (hk : 0 < k) (hR : 0 < R) (hκ : R / k < κ) {x w : ℝ}
    (h : HasDerivWithinAt (fun s => u (centrePolar t0 c (s, x))) w (Icc (-Real.log κ) (-Real.log (R / k))) (-Real.log (R / k))) :
    HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve k (t0, c) (x : AddCircle (2 * Real.pi)) r)) (-w / R) (Ici R) R := by
  have hκ0 : 0 < κ := (div_pos hR hk).trans hκ
  have hlt : R < κ * k := (div_lt_iff₀ hk).mp hκ
  have h1 : HasDerivAt (fun r : ℝ => -Real.log (r / k)) (-(1 / R)) R := by
    have h2 := (((hasDerivAt_id R).div_const k).log (div_pos hR hk).ne').neg
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
  have hm : MapsTo (fun r : ℝ => -Real.log (r / k)) (Icc R (κ * k)) (Icc (-Real.log κ) (-Real.log (R / k))) := fun r hr =>
    ⟨neg_le_neg (Real.log_le_log (div_pos (hR.trans_le hr.1) hk) ((div_le_iff₀ hk).mpr hr.2)),
      neg_le_neg (Real.log_le_log (div_pos hR hk) (div_le_div_of_nonneg_right hr.1 hk.le))⟩
  have h3 := (HasDerivWithinAt.comp R h h1.hasDerivWithinAt hm).congr_deriv (show w * -(1 / R) = -w / R by ring)
  have h4 := h3.congr (f₁ := fun r => u (filledPhysicalRadialCurve k (t0, c) (x : AddCircle (2 * Real.pi)) r)) (fun r hr =>
    congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk (hR.trans_le hr.1) t0 c x))
    (congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR t0 c x))
  refine h4.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr hr' using ⟨hr, le_of_lt hr'⟩

/-- The part of the height norm at the centre `(t₀, c)`. -/
def cutPatch (a t0 c Sh κ : ℝ) : Set (ℝ × ℝ) := {z | a ≤ (centrePolar t0 c z).1 ∧ Sh ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ}

theorem exp_mem_of_strip {Sh κ s : ℝ} (hS : 0 < Sh) (hκ : 0 < κ) (h1 : -Real.log κ ≤ s) (h2 : s ≤ -Real.log Sh) :
    Sh ≤ Real.exp (-s) ∧ Real.exp (-s) ≤ κ :=
  ⟨(Real.log_le_iff_le_exp hS).mp (by linarith), (Real.le_log_iff_exp_le hκ).mp (by linarith)⟩

/-- **A full cut.** -/
theorem full_cut_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hk : 0 < k) (hR : 0 < R) (hκ : R / k < κ) (hκ1 : κ ≤ 1)
    (hfar : a + 1 ≤ t0) {M : ℝ} (hM : 0 ≤ M) (hb : PatchC2Bound α (cutPatch a t0 c (R / k) κ) (fun z => u (centrePolar t0 c z)) M)
    (hreg : ∀ p : ℝ × ℝ, a ≤ p.1 → R / k < holeDist t0 c p → holeDist t0 c p ≤ κ → RegularAt a u p) :
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 → SideTraceable a t0 c σ (R / k) u) ∧ ∃ (Y : CircleC2Jet α) (W : CircleC1Jet α),
      (∀ θ, u (filledPhysicalRadialCurve k (t0, c) θ R) = Y.val.1 θ) ∧
      (∀ θ, HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve k (t0, c) θ r)) (-values W.val.1 θ / R) (Ici R) R) ∧
      ‖Y‖ ≤ M ∧ ‖W‖ ≤ 3 * M := by
  have hS : 0 < R / k := div_pos hR hk
  have hκ0 : 0 < κ := hS.trans hκ
  have ha {z : ℝ × ℝ} (hz : Real.exp (-z.1) ≤ κ) : a ≤ (centrePolar t0 c z).1 := by
    change a ≤ t0 + Real.exp (-z.1) * Real.cos z.2
    have h1 := Real.neg_one_le_cos z.2
    nlinarith [Real.exp_pos (-z.1)]
  have hlt : -Real.log κ < -Real.log (R / k) := neg_lt_neg (Real.log_lt_log hS hκ)
  refine ⟨fun σ hσ => ?_, ?_⟩
  · obtain ⟨κ', h1, h2⟩ := exists_between hκ
    have hκ' : κ' * k / k = κ' := mul_div_cancel_right₀ _ hk.ne'
    refine sideTraceable_of_polar (κ := κ' * k) (M := M) hα1 hk hR ((div_lt_iff₀ hk).mp h1) (by rw [hκ']; linarith)
      (hb.restrict fun z hz => ?_) (fun w hw hw' => ?_) hσ
    · have e1 : R / k ≤ Real.exp (-z.1) := (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact hz.1)
      have e2 : Real.exp (-z.1) ≤ κ := (le_of_mul_le_mul_left ((mul_comm κ' k) ▸ hz.2 : k * Real.exp (-z.1) ≤ k * κ') hk).trans h2.le
      exact ⟨ha e2, e1, e2⟩
    · rw [hκ'] at hw'
      have n1 : |w.1| ≤ κ' := (Real.abs_le_sqrt (by nlinarith [sq_nonneg w.2])).trans hw'
      have n2 : |w.2| ≤ κ' := (Real.abs_le_sqrt (by nlinarith [sq_nonneg w.1])).trans hw'
      have hd : holeDist t0 c (t0 + w.1, c + w.2) = √(w.1 ^ 2 + w.2 ^ 2) := by
        rw [holeDist_of_abs_lt (by simpa using n2.trans_lt (by linarith [Real.pi_gt_three]))]
        simp
      have hin : a < t0 + w.1 := by linarith [(abs_le.mp n1).1]
      exact (hreg (t0 + w.1, c + w.2) hin.le (by rwa [hd]) (by rw [hd]; exact hw'.trans h2.le)).interior hin
  · obtain ⟨Y, W, hY, hW, hYn, hWn⟩ := exists_full_strip_traces hα hα1 hlt hM (g := fun z => u (centrePolar t0 c z))
      (fun s φ => by simp only [centrePolar, Real.cos_add_two_pi, Real.sin_add_two_pi])
      (hb.restrict fun z hz => by
        have h1 := exp_mem_of_strip hS hκ0 hz.1 hz.2
        exact ⟨ha h1.2, h1⟩)
    refine ⟨Y, W, fun θ => ?_, fun θ => ?_, hYn, hWn⟩
    · induction θ using QuotientAddGroup.induction_on with
      | H x => exact (congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR t0 c x)).trans (hY x).symm
    · induction θ using QuotientAddGroup.induction_on with
      | H x => exact ray_hasDerivWithinAt hk hR hκ (hW x)

/-- **A half cut.** The Neumann condition is used at the end points of the half circles. -/
theorem half_cut_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hk : 0 < k) (hR : 0 < R) (hκ : R / k < κ) (hκ1 : κ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hb : PatchC2Bound α (cutPatch a a c (R / k) κ) (fun z => u (centrePolar a c z)) M)
    (hreg : ∀ p : ℝ × ℝ, a ≤ p.1 → R / k < holeDist a c p → holeDist a c p ≤ κ → RegularAt a u p)
    (hN : ∀ θ, R / k < holeDist a c (a, θ) → holeDist a c (a, θ) ≤ κ → radialD a u (a, θ) = 0) :
    SideTraceable a a c 1 (R / k) u ∧ ∃ (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α),
      (∀ x : NeckHalfAngle, u (filledPhysicalRadialCurve k (a, c) (x.val : AddCircle (2 * Real.pi)) R) = Y.val.val.1 x) ∧
      (∀ x : NeckHalfAngle, HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve k (a, c) (x.val : AddCircle (2 * Real.pi)) r))
        (-(W.val.val.1 x) / R) (Ici R) R) ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ M := by
  have hS : 0 < R / k := div_pos hR hk
  have hκ0 : 0 < κ := hS.trans hκ
  have ha {z : ℝ × ℝ} (hz : 0 ≤ Real.cos z.2) : a ≤ (centrePolar a c z).1 :=
    le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hz)
  have hlt : -Real.log κ < -Real.log (R / k) := neg_lt_neg (Real.log_lt_log hS hκ)
  refine ⟨?_, ?_⟩
  · obtain ⟨κ', h1, h2⟩ := exists_between hκ
    have hκ' : κ' * k / k = κ' := mul_div_cancel_right₀ _ hk.ne'
    obtain ⟨S1, hS1, hS1'⟩ := exists_between h1
    obtain ⟨D, hD⟩ := hasCutTraces_of_polar (κ := κ' * k) (S0 := S1) (M := M) hk hR (by rwa [hκ']) (hb.restrict fun z hz => by
        have e1 : R / k ≤ Real.exp (-z.1) := (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact hz.2.1)
        have e2 : Real.exp (-z.1) ≤ κ := (le_of_mul_le_mul_left ((mul_comm κ' k) ▸ hz.2.2 : k * Real.exp (-z.1) ≤ k * κ') hk).trans h2.le
        exact ⟨ha hz.1, e1, e2⟩) (u := u) fun z hz hzr => by
        rw [hκ'] at hz
        have hd := holeDist_flat (a := a) (c := c) (by linarith [Real.pi_gt_three] : κ' < Real.pi) hz
        exact hreg _ (le_add_of_nonneg_right hz.1) (by rwa [hd]) (by rw [hd]; exact hz.2.2.trans h2.le)
    have h3 := hD.side
    refine HasSideTraces.traceable (S0 := S1) (D := D) ⟨h3.value_cont.congr fun z _ => ?_, h3.radial_cont, fun _ _ _ => rfl, h3.radial_eq⟩ hS1
    simp only [sidePoint, one_mul]
  · have hsub : halfStrip (-Real.log κ) (-Real.log (R / k)) ⊆ cutPatch a a c (R / k) κ := fun z hz =>
      ⟨ha (Real.cos_nonneg_of_mem_Icc hz.2), exp_mem_of_strip hS hκ0 hz.1.1 hz.1.2⟩
    obtain ⟨Y, W, hY, hW, hYn, hWn⟩ := exists_half_strip_traces hα hlt hM (g := fun z => u (centrePolar a c z)) (hb.restrict hsub)
      fun G hG => by
        have hin (s : ℝ) (hs : s ∈ Ioo (-Real.log κ) (-Real.log (R / k))) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : G 2 (s, ε * (Real.pi / 2)) = 0 := by
          have he1 : R / k < Real.exp (-s) := (Real.log_lt_iff_lt_exp hS).mp (by linarith [hs.2])
          have he2 : Real.exp (-s) ≤ κ := (Real.le_log_iff_exp_le hκ0).mp (by linarith [hs.1])
          have hd := holeDist_boundary (a := a) (c := c) hε (Real.exp_pos (-s)).le (he2.trans hκ1)
          refine patchJet_angular_corner hε hG ?_ ?_
          · have hc : Tendsto (fun η : ℝ => s + Real.log (Real.cos η)) (𝓝 0) (𝓝 s) := by
              have h : ContinuousAt (fun η : ℝ => s + Real.log (Real.cos η)) 0 :=
                continuousAt_const.add (Real.continuous_cos.continuousAt.log (by simp))
              simpa using h.tendsto
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc (Ioi_mem_nhds hs.1)),
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with η h1 h2 h3
            have h1' : 0 ≤ η := h1
            have h3' : η < Real.pi / 2 := h3
            have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h3'⟩
            have hlog : Real.log (Real.cos η) ≤ 0 := Real.log_nonpos hcos.le (Real.cos_le_one η)
            refine ⟨⟨le_of_lt h2, by change s + _ ≤ _; linarith [hs.2]⟩, ?_⟩
            change ε * (Real.pi / 2 - η) ∈ _
            rcases hε with rfl | rfl <;> constructor <;> linarith
          · have hr := hreg (a, c + ε * Real.exp (-s)) le_rfl (by rwa [hd]) (by rwa [hd])
            have h1 := (hr.lines.self_of_nhdsWithin (show a ≤ a from le_rfl)).1.hasDerivWithinAt
            exact h1.congr_deriv (hN _ (by rwa [hd]) (by rwa [hd]))
        intro s hs ε hε
        rcases hs.2.eq_or_lt with rfl | hs'
        · have hmem (s : ℝ) (hs : s ∈ Icc (-Real.log κ) (-Real.log (R / k))) : ((s, ε * (Real.pi / 2)) : ℝ × ℝ) ∈
              halfStrip (-Real.log κ) (-Real.log (R / k)) :=
            ⟨hs, by rcases hε with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]⟩
          have hc : ContinuousWithinAt (fun s => G 2 (s, ε * (Real.pi / 2))) (Icc (-Real.log κ) (-Real.log (R / k))) (-Real.log (R / k)) :=
            (hasDerivWithinAt_radial (hG.2.2.2 _ (hmem _ ⟨hlt.le, le_rfl⟩)) hmem).continuousWithinAt
          have hc' := hc.mono (Ioo_subset_Icc_self (a := -Real.log κ))
          have : (𝓝[Ioo (-Real.log κ) (-Real.log (R / k))] (-Real.log (R / k))).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
            exact ⟨hlt.le, le_rfl⟩
          refine tendsto_nhds_unique hc' (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with s hs using (hin s hs ε hε).symm
        · exact hin s ⟨hs.1, hs'⟩ ε hε
    exact ⟨Y, W, fun x => (congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR a c x.val)).trans (hY x).symm,
      fun x => ray_hasDerivWithinAt hk hR hκ (hW x), hYn, hWn⟩
end local_cut

namespace ReferenceSheet
variable {T : ReferenceSheet} {R : ℝ} {α : ℝ≥0}

/-- **Traces are bounded by the height norm.** -/
theorem exists_traces_of_height (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hR : 0 < R) {δ K Sm M : ℝ} (hM : 0 ≤ M)
    (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val)
    (hr : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ K) {u : ℝ × ℝ → ℝ}
    (hreg : ∀ p, T.outside R p → RegularAt (filledDoublingA T.d) u p)
    (hN : ∀ θ, T.outside R (filledDoublingA T.d, θ) → radialD (filledDoublingA T.d) u (filledDoublingA T.d, θ) = 0)
    (hb : SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Sm u M) :
    ∃ (Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j) (W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j), T.HasTraces R u Y W ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ 3 * M := by
  have hk (j : Fin T.γ ⊕ Fin T.β) : 0 < filledDoublingScale T.d (sheetTau T.tF j) := filledDoublingScale_pos_all T.pole.le T.le_half _
  have hout (j : Fin T.γ ⊕ Fin T.β) (p : ℝ × ℝ) (hp : filledDoublingA T.d ≤ p.1) (h1 : sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p)
      (h2 : holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p ≤ T.κ j) : T.outside R p := ⟨hp, fun i => by
    by_cases hij : j = i
    · subst hij
      exact h1
    · exact (hr.above i).trans (hr.disjoint j i hij p h2)⟩
  have key (j : Fin T.γ ⊕ Fin T.β) : ∃ (Y : MixV (Fin T.γ) (Fin T.β) α j) (W : MixT (Fin T.γ) (Fin T.β) α j),
      (∀ σ ∈ mixSides j, SideTraceable (filledDoublingA T.d) (sheetTau T.tF j) (mixAngle T.θF T.θH j) σ (sheetHole R T.tF j) u) ∧
      (∀ x, u (T.cut R j x) = mixV α j Y x) ∧
      (∀ x, HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF j))
        (sheetTau T.tF j, mixAngle T.θF T.θH j) (mixArg j x) r)) (-(mixW α j (mixTW α j W) x) / R) (Ici R) R) ∧ ‖Y‖ ≤ M ∧ ‖W‖ ≤ 3 * M := by
    match j with
    | .inl j =>
      obtain ⟨h1, Y, W, h2, h3, h4, h5⟩ := full_cut_traces hα hα1 (hk (.inl j)) hR (hr.above (.inl j)) (hr.le_one (.inl j)) (hfar j) hM
        (hb.1 (.inl j)) fun p hp h1 h2 => hreg p (hout (.inl j) p hp h1 h2)
      exact ⟨Y, W, fun σ hσ => h1 σ (by simpa [mixSides] using hσ), h2, h3, h4, h5⟩
    | .inr j =>
      obtain ⟨h1, Y, W, h2, h3, h4, h5⟩ := half_cut_traces hα (hk (.inr j)) hR (hr.above (.inr j)) (hr.le_one (.inr j)) hM
        (hb.1 (.inr j)) (fun p hp h1 h2 => hreg p (hout (.inr j) p hp h1 h2))
        fun θ h1 h2 => hN θ (hout (.inr j) _ le_rfl h1 h2)
      refine ⟨Y, W, fun σ hσ => ?_, h2, h3, h4, h5.trans (by linarith)⟩
      rw [show σ = 1 by simpa [mixSides] using hσ]
      exact h1
  choose Y W h1 h2 h3 h4 h5 using key
  refine ⟨Y, W, ⟨h1, h2, fun j x => (h3 j x).differentiableWithinAt, fun j x => ?_⟩, (pi_norm_le_iff_of_nonneg hM).mpr h4,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr h5⟩
  unfold rayRadial
  rw [(h3 j x).derivWithin (uniqueDiffWithinAt_Ici R)]
  field_simp
end ReferenceSheet


end Steklov.Realization.Analytic
