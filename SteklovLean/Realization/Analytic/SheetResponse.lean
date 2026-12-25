module

public import SteklovLean.Realization.Analytic.SheetLemmaRadial

@[expose] public section

/-! The response of a sheet as a bounded linear operator. In lem:sheet the field `u` and the error `N` of the derivative trace are given
for each value trace `Y`; by uniqueness both depend linearly on `Y`. This is the form used in thm:reference. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_d2829c5b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {γ β : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ : ℝ) {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (R : ℝ)
  (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ)

/-- `u` is the homogeneous field with value traces `Y`, and `N` is the error of its derivative traces (lem:sheet). -/
structure IsRadialSheetSolution (κ : Fin γ ⊕ Fin β → ℝ) (Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ) (H : ℝ)
    (Y : ∀ j, MixV (Fin γ) (Fin β) α j) (u : ℝ × ℝ → ℝ) (N : ∀ j, MixW (Fin γ) (Fin β) α j) : Prop where
  field : IsPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) u (fun _ => 0)
  values : ∀ j x, u (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
      (mixArg j x) R) = mixV α j (Y j) x
  differentiable : ∀ j x, RayDifferentiable d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u
  normal : ∀ j x, rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u =
      -(Ginv (fun j => mixMean α j (Y j)) j) + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x + mixW α j (N j) x
  neumann : ∀ j, MixNeumann j (N j)
  traces : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) u
  height : SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u
      (H * ‖Y‖)
  unique : ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) v →
      (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) v) →
      (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
        (mixArg j x) R) = mixV α j (Y j) x) →
      ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → v p = u p

variable {hα hα1 δ hd0 hd R tF θF θH}

theorem mix_isHoleSides {κ : Fin γ ⊕ Fin β → ℝ} {K : ℝ} (hfar : ∀ j, filledDoublingA d + 1 ≤ (tF j).val)
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ K) (j : Fin γ ⊕ Fin β) :
    IsHoleSides (filledDoublingA d) (sheetTau tF j) (κ j) (mixSides j) := by
  match j with
  | .inl j => exact Or.inr ⟨rfl, by change _ ≤ (tF j).val; linarith [hfar j, hr.le_one (.inl j)]⟩
  | .inr j => exact Or.inl ⟨rfl, rfl⟩

/-- The points on a ray slightly outside a cut lie on the sheet and outside all holes. -/
theorem ray_outside {κ : Fin γ ⊕ Fin β → ℝ} {K : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hR : 0 < R)
    (hfar : ∀ j, filledDoublingA d + 1 ≤ (tF j).val)
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ K) (j : Fin γ ⊕ Fin β) (x : MixA (Fin γ) (Fin β) j) {r : ℝ}
    (h1 : R < r) (h2 : r < κ j * filledDoublingScale d (sheetTau tF j)) :
    filledDoublingA d ≤ (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
        (mixArg j x) r).1 ∧
      ∀ i, sheetHole R tF i < holeDist (sheetTau tF i) (mixAngle θF θH i) (filledPhysicalRadialCurve
        (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j) (mixArg j x) r) := by
  have hk : 0 < filledDoublingScale d (sheetTau tF j) := filledDoublingScale_pos_all hd0.le hd _
  have hr0 : 0 < r := hR.trans h1
  have hrk : r / filledDoublingScale d (sheetTau tF j) < κ j := (div_lt_iff₀ hk).mpr h2
  have hdist := holeDist_curve (t0 := sheetTau tF j) (c := mixAngle θF θH j) hk hr0.le
    (hrk.trans_le ((hr.le_one j).trans (by linarith [Real.pi_gt_three]))) (mixArg j x)
  refine ⟨?_, fun i => ?_⟩
  · match j with
    | .inl j =>
      have h := (abs_le.mp (cut_height_abs_le hk hr0.le (tF j).val (θF j) x)).1
      have h3 : filledDoublingA d - (tF j).val ≤ (filledPhysicalRadialCurve (filledDoublingScale d (tF j).val)
        ((tF j).val, θF j) x r).1 - (tF j).val := le_trans (by
          have a1 := hfar j
          have a2 := hr.le_one (.inl j)
          change r / filledDoublingScale d (tF j).val < _ at hrk
          change _ ≤ -(r / filledDoublingScale d (tF j).val)
          linarith) h
      exact (sub_le_sub_iff_right _).mp h3
    | .inr j => exact cutPoint_mem hk hr0.le x
  · by_cases hij : j = i
    · subst hij
      rw [hdist]
      exact div_lt_div_of_pos_right h1 hk
    · exact (hr.above i).trans (hr.disjoint j i hij _ (by rw [hdist]; exact hrk.le))

/-- **Linearity of the response**, from the uniqueness. -/
theorem IsRadialSheetSolution.combination {κ : Fin γ ⊕ Fin β → ℝ} {K H : ℝ} (hR : 0 < R)
    (hfar : ∀ j, filledDoublingA d + 1 ≤ (tF j).val)
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ K)
    {Gi : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)} {Y Y' : ∀ j, MixV (Fin γ) (Fin β) α j} (c : ℝ) {u u' w : ℝ × ℝ → ℝ}
    {N N' P : ∀ j, MixW (Fin γ) (Fin β) α j} (h : IsRadialSheetSolution hα hα1 δ hd0 hd R tF θF θH κ Gi H Y u N)
    (h' : IsRadialSheetSolution hα hα1 δ hd0 hd R tF θF θH κ Gi H Y' u' N')
    (hw : IsRadialSheetSolution hα hα1 δ hd0 hd R tF θF θH κ Gi H (c • Y + Y') w P) :
    P = c • N + N' ∧ ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
      (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → w p = c * u p + u' p := by
  have hV (j) (x) : mixV α j ((c • Y + Y') j) x = c * mixV α j (Y j) x + mixV α j (Y' j) x := by
    rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rfl
  have hout : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
      (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → w p = c * u p + u' p := by
    intro p hp hpo
    refine (hw.unique (fun q => c * u q + u' q) (h.field.toBounded.combination c h'.field.toBounded) (fun j σ hσ => ?_) (fun j x => ?_)
      p hp hpo).symm
    · refine (h.traces j σ hσ).combination c (h'.traces j σ hσ) (hr.above j) fun z hz hzr => ?_
      obtain ⟨h1, h2⟩ := (mix_isHoleSides hfar hr j).point (c := mixAngle θF θH j)
        ((hr.le_one j).trans_lt (by linarith [Real.pi_gt_three])) hσ hz
      have h3 : ∀ i, sheetHole R tF i < holeDist (sheetTau tF i) (mixAngle θF θH i) (sidePoint (sheetTau tF j) (mixAngle θF θH j) σ z) := by
        intro i
        by_cases hij : j = i
        · subst hij
          rw [h2]
          exact hzr
        · exact (hr.above i).trans (hr.disjoint j i hij _ (by rw [h2]; exact hz.2.2))
      exact ⟨h1, h.field.regular _ h1 h3, h'.field.regular _ h1 h3⟩
    · rw [hV]
      beta_reduce
      rw [h.values, h'.values]
  refine ⟨funext fun j => mixW_injective j (funext fun x => ?_), hout⟩
  have hk : 0 < filledDoublingScale d (sheetTau tF j) := filledDoublingScale_pos_all hd0.le hd _
  have hlt : R < κ j * filledDoublingScale d (sheetTau tF j) := (div_lt_iff₀ hk).mp (hr.above j)
  have hev : ∀ᶠ r in 𝓝[Ici R] R, w (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j))
      (sheetTau tF j, mixAngle θF θH j) (mixArg j x) r) =
      c * u (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j) (mixArg j x) r) +
        u' (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j) (mixArg j x) r) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r h1 h2
    rcases (mem_Ici.mp h1).eq_or_lt with h3 | h3
    · rw [← h3, hw.values, h.values, h'.values, hV]
    · obtain ⟨h4, h5⟩ := ray_outside hd0 hd hR hfar hr j x h3 h2
      exact hout _ h4 h5
  have hn : rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) w =
      c * rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u +
        rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u' := by
    rw [rayRadial_eq_factor hd0.le hd, rayRadial_eq_factor hd0.le hd, rayRadial_eq_factor hd0.le hd,
      rayConormal_combination u u' w (h.differentiable j x) (h'.differentiable j x) hev]
    ring
  rw [hw.normal, h.normal, h'.normal] at hn
  have hm : (fun j => mixMean α j ((c • Y + Y') j)) = c • (fun j => mixMean α j (Y j)) + fun j => mixMean α j (Y' j) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  have hp : mixW α j (mixP hα hα1 j (mixPr hα1.le j ((c • Y + Y') j))) x =
      c * mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y' j))) x := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  have hq : mixW α j ((c • N + N') j) x = c * mixW α j (N j) x + mixW α j (N' j) x := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  rw [hm, hp, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn
  rw [hq]
  linarith

/-- **The sheet response.** The homogeneous part of lem:sheet gives a bounded linear operator `N`, with `‖N Y‖ ≤ ε ‖Y‖` and values in the
trace spaces, and fields `U Y` that depend linearly on `Y` outside the holes. -/
theorem SheetRadialHomogeneousPart.exists_response {κ : Fin γ ⊕ Fin β → ℝ} {K ε H : ℝ} (hR : 0 < R)
    (hfar : ∀ j, filledDoublingA d + 1 ≤ (tF j).val)
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ K)
    {G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)}
    (h : SheetRadialHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ G.symm ε H) :
    ∃ (N : (∀ j, MixV (Fin γ) (Fin β) α j) →L[ℝ] (∀ j, MixW (Fin γ) (Fin β) α j))
      (U : (∀ j, MixV (Fin γ) (Fin β) α j) → ℝ × ℝ → ℝ), (∀ Y, ‖N Y‖ ≤ ε * ‖Y‖) ∧
      (∀ Y, IsRadialSheetSolution hα hα1 δ hd0 hd R tF θF θH κ G.symm H Y (U Y) (N Y)) ∧
      ∀ (c : ℝ) Y Y' (p : ℝ × ℝ), filledDoublingA d ≤ p.1 →
        (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → U (c • Y + Y') p = c * U Y p + U Y' p := by
  choose U N h1 h2 h3 h4 h5 h6 h7 h8 h9 using h
  have hs (Y) : IsRadialSheetSolution hα hα1 δ hd0 hd R tF θF θH κ (G.symm.toLinearEquiv.toLinearMap) H Y (U Y) (N Y) :=
    ⟨h1 Y, h2 Y, h3 Y, h4 Y, h5 Y, h7 Y, h8 Y, h9 Y⟩
  have hc (c : ℝ) (Y Y') := (hs Y).combination hR hfar hr c (hs Y') (hs (c • Y + Y'))
  have hadd (Y Y') : N (Y + Y') = N Y + N Y' := by
    have h := (hc 1 Y Y').1
    rwa [one_smul, one_smul] at h
  have h0 : N 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hsmul (c : ℝ) (Y) : N (c • Y) = c • N Y := by
    have h := (hc c Y 0).1
    rwa [add_zero, h0, add_zero] at h
  exact ⟨LinearMap.mkContinuous ⟨⟨N, hadd⟩, hsmul⟩ ε h6, U, h6, hs, fun c Y Y' => (hc c Y Y').2⟩
end


end Steklov.Realization.Analytic
