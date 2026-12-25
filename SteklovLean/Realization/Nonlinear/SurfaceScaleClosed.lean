module

public import SteklovLean.Realization.Nonlinear.BrokenGlobal

@[expose] public section

/-! **The scale of the surface up to the edges of the charts.** Bounds of a continuous scale inside the pieces hold up to the free boundary: `scaleBounds_of_open`. Also the cutoff function of the half necks: `exists_neck_cutoff`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_25cc5849_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem le_of_mem_closure {D O : Set Pl} {f g : Pl → ℝ} {x : Pl} (cl : x ∈ closure O) (sub : O ⊆ D) (cf : ContinuousWithinAt f D x) (cg : ContinuousAt g x) (h : ∀ y ∈ O, f y ≤ g y) : f x ≤ g x := by
  haveI : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  exact le_of_tendsto_of_tendsto (cf.mono sub) cg.continuousWithinAt (eventually_mem_nhdsWithin.mono h)

theorem halfBox_closure {S : ℝ} (hS : 0 < S) {x : Pl} (hx : x ∈ halfBox S) : x ∈ closure (neckInterior true S) := by
  have t : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have : ContinuousAt (fun t : ℝ => t • x) 1 := by fun_prop
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with t (h1 : t < 1) (h0 : 0 < t)
  have k {a B : ℝ} (hB : 0 < B) (ha : |a| ≤ B) : |t * a| < B := by
    rw [abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg a]
  exact ⟨k hS hx.1, fun _ => k (by positivity) hx.2⟩

variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m K : ℝ} {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- **Bounds of the scale up to the edges.** -/
theorem scaleBounds_of_open (h : G.IsBrokenAtlas SF SH R m M eH) (rc : ∀ X ∈ M, ContinuousWithinAt r M X) (hK : 2 ≤ K)
    (neck : ∀ e, ∀ x ∈ neckInterior true (SH e), r (G.qH e (G.YH e x)) ≤ K * (G.aH e * Real.cosh x.1))
    (sheet : ∀ i (q : Pl), filledDoublingA (T i).d < q.1 → (T i).outside R q → r (G.X i q) ≤ 2 * filledDoublingScale (T i).d q.1 ∧
      ∀ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q ≤ 1 → r (G.X i q) ≤ K * (filledDoublingScale (T i).d q.1 * holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q)) : ScaleBounds G SH R K r := by
  refine ⟨fun e x hx => ?_, fun i q o => ?_⟩
  · have c := (Atlas.neck_edge h e hx).continuousWithinAt
    have into : MapsTo (fun y => G.qH e (G.YH e y)) (halfBox (SH e)) M := fun y hy => Atlas.into h (.inl ⟨e, ⟨y, hy⟩⟩)
    have cr : ContinuousWithinAt (fun y => r (G.qH e (G.YH e y))) (halfBox (SH e)) x := ContinuousWithinAt.comp (g := r) (f := fun y => G.qH e (G.YH e y)) (rc _ (into hx)) c into
    exact le_of_mem_closure (D := halfBox (SH e)) (g := fun x => K * (G.aH e * Real.cosh x.1)) (halfBox_closure (h.length e) hx) (fun y hy => ⟨hy.1.le, (hy.2 rfl).le⟩) cr (by fun_prop) (neck e)
  · have qd : q ∈ sheetDom (T i) R := ⟨o.1, fun j => (o.2 j).le⟩
    have c := (Atlas.sheet_edge h i qd).continuousWithinAt
    have into : MapsTo (G.X i) (sheetDom (T i) R) M := fun y hy => Atlas.into h (.inr ⟨i, ⟨y, hy⟩⟩)
    have cr : ContinuousWithinAt (fun y => r (G.X i y)) (sheetDom (T i) R) q := ContinuousWithinAt.comp (g := r) (f := G.X i) (rc _ (into qd)) (c.mono fun y hy => hy.1) into
    have cl {U : Set Pl} (hU : U ∈ 𝓝 q) : q ∈ closure {y : Pl | y ∈ U ∧ filledDoublingA (T i).d < y.1 ∧ (T i).outside R y} := by
      have t : Tendsto (fun s : ℝ => ((q.1 + s, q.2) : Pl)) (𝓝[>] 0) (𝓝 q) := by
        have : ContinuousAt (fun s : ℝ => ((q.1 + s, q.2) : Pl)) 0 := by fun_prop
        simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine mem_closure_of_tendsto t ?_
      have ho : ∀ᶠ p in 𝓝 q, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p :=
        eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (o.2 j))
      filter_upwards [t.eventually hU, t.eventually ho, self_mem_nhdsWithin] with s h1 h2 (h3 : 0 < s)
      have k : filledDoublingA (T i).d < q.1 + s := by linarith [show filledDoublingA (T i).d ≤ q.1 from o.1]
      exact ⟨h1, k, ⟨k.le, h2⟩⟩
    have cs : Continuous (filledDoublingScale (T i).d) := by unfold filledDoublingScale; fun_prop
    have l0 := filledDoublingScale_pos_all (T i).pole.le (T i).le_half q.1
    have first : r (G.X i q) ≤ 2 * filledDoublingScale (T i).d q.1 :=
      le_of_mem_closure (D := sheetDom (T i) R) (g := fun q => 2 * filledDoublingScale (T i).d q.1) (cl univ_mem) (fun y hy => ⟨hy.2.2.1, fun j => (hy.2.2.2 j).le⟩) cr (by fun_prop) fun y hy => (sheet i y hy.2.1 hy.2.2).1
    refine ⟨first.trans (mul_le_mul_of_nonneg_right hK l0.le), fun j hj => ?_⟩
    rcases hj.lt_or_eq with lt | eq
    · have ch := continuous_holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j)
      exact le_of_mem_closure (D := sheetDom (T i) R) (g := fun q => K * (filledDoublingScale (T i).d q.1 * holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q)) (cl (ch.continuousAt.eventually (gt_mem_nhds lt)))
        (fun y hy => ⟨hy.2.2.1, fun j => (hy.2.2.2 j).le⟩) cr (by fun_prop) fun y hy => (sheet i y hy.2.1 hy.2.2).2 j (le_of_lt hy.1)
    · rw [eq, mul_one]
      exact first.trans (mul_le_mul_of_nonneg_right hK l0.le)

/-- A smooth cutoff with values in `[0, 1]`, equal to `0` left of `-1` and to `1` right of `-1/2`, with bounded derivatives. -/
theorem exists_neck_cutoff : ∃ (ψ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ ψ ∧ (∀ x ≤ -1, ψ x = 0) ∧ (∀ x, -(1 / 2) ≤ x → ψ x = 1) ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M := by
  let ψ : ℝ → ℝ := fun x => Real.smoothTransition (2 * x + 2)
  have sm : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have z (x : ℝ) (hx : x ≤ -1) : ψ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have o (x : ℝ) (hx : -(1 / 2) ≤ x) : ψ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have b (j : ℕ) : ∃ B, ∀ x ∈ Icc (-1 : ℝ) 0, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn (sm.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).continuousOn
  choose B hB using b
  have co (c : ℝ) (hc : |c| ≤ 1) (j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j (fun _ : ℝ => c) x‖ ≤ 1 := by
    rcases j with - | j
    · rw [norm_iteratedFDeriv_zero]; exact hc
    · rw [iteratedFDeriv_succ_const]; simp
  refine ⟨ψ, 1 + ∑ j ∈ Finset.range 4, |B j|, sm, z, o, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun j hj x => ?_⟩
  have s0 : 0 ≤ ∑ j ∈ Finset.range 4, |B j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hx : x ∈ Icc (-1 : ℝ) 0
  · have := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (show j < 4 by omega))
    linarith [hB j x hx, le_abs_self (B j)]
  · have e : ∃ c : ℝ, |c| ≤ 1 ∧ ψ =ᶠ[𝓝 x] fun _ => c := by
      rcases lt_or_ge x (-1) with h | h
      · exact ⟨0, by simp, by filter_upwards [Iio_mem_nhds h] with y hy using z y (le_of_lt hy)⟩
      · have h0 : 0 < x := not_le.mp fun k => hx ⟨h, k⟩
        exact ⟨1, by simp, by filter_upwards [Ioi_mem_nhds h0] with y (hy : 0 < y) using o y (by linarith)⟩
    obtain ⟨c, hc, e⟩ := e
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    linarith [co c hc j x]


end Steklov.Realization.Nonlinear
