module

public import SteklovLean.Realization.Analytic.EdgeLimits
public import SteklovLean.Realization.Nonlinear.PatchCurvature

@[expose] public section

/-! **thm:actualinverse, second assertion, for the conjugated Jacobi operator in one chart across a cut.** Zero jumps of the value and of the auxiliary conormal derivative and one continuous source on both sides give a function which is `C²`
across the cut. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ

theorem continuousAt_vjet {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] {f : Pl → C} {p : Pl} (hf : ContDiffAt ℝ 2 f p) (m : Fin 6) : ContinuousAt (fun x => vjet f x m) p := by
  have c1 : ContinuousAt (fderiv ℝ f) p := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  have c2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  fin_cases m
  · exact hf.continuousAt
  · exact c1.clm_apply continuousAt_const
  · exact c1.clm_apply continuousAt_const
  · exact (c2.clm_apply continuousAt_const).clm_apply continuousAt_const
  · exact (c2.clm_apply continuousAt_const).clm_apply continuousAt_const
  · exact (c2.clm_apply continuousAt_const).clm_apply continuousAt_const

/-- The points of the cut are limits of points of both sides. -/
theorem side_neBot {x : Pl} (h : x.1 = 0) : (𝓝[{y : Pl | y.1 < 0}] x).NeBot ∧ (𝓝[{y : Pl | 0 < y.1}] x).NeBot := by
  have c (s : ℝ) : Tendsto (fun t : ℝ => ((s * t, x.2) : Pl)) (𝓝[>] 0) (𝓝 x) := by
    have : ContinuousAt (fun t : ℝ => ((s * t, x.2) : Pl)) 0 := by fun_prop
    have e : ((s * 0, x.2) : Pl) = x := Prod.ext (by simp [h]) rfl
    exact (e ▸ this.tendsto).mono_left nhdsWithin_le_nhds
  constructor
  · refine NeBot.mono (map_neBot (f := 𝓝[>] (0 : ℝ))) (tendsto_nhdsWithin_iff.mpr ⟨c (-1), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    linarith
  · refine NeBot.mono (map_neBot (f := 𝓝[>] (0 : ℝ))) (tendsto_nhdsWithin_iff.mpr ⟨c 1, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [one_mul]
    exact ht

/-- An equation between continuous functions on an open side holds on the cut. -/
theorem equation_on_cut {A q : Pl → ℝ} {S : Set Pl} {x : Pl} [(𝓝[S] x).NeBot] (hA : ContinuousAt A x) (hq : ContinuousAt q x) (h : ∀ᶠ y in 𝓝 x, y ∈ S → A y = q y) : A x = q x :=
  tendsto_nhds_unique ((hA.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_iff.mpr h)) (hq.mono_left nhdsWithin_le_nhds)


/-- The conormal derivative under a linear change of the coordinates `(v, φ)` which preserves the direction of the cut. -/
theorem conormal_change {a a' : Entry → ℝ} {k r l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hg : 0 < gdet a) (h0 : ∀ i, a' (.inl (i, 0)) = k * a (.inl (i, 0)) + r * a (.inl (i, 1)))
    (h1 : ∀ i, a' (.inl (i, 1)) = l * a (.inl (i, 1))) {u u' : Fin 6 → ℝ} (u1 : u' 1 = k * u 1 + r * u 2) (u2 : u' 2 = l * u 2) : conormal a' u' = k / |k| * conormal a u := by
  have d00 : Jets.dot a' 0 0 = k ^ 2 * Jets.dot a 0 0 + 2 * k * r * Jets.dot a 0 1 + r ^ 2 * Jets.dot a 1 1 := by simp only [Jets.dot, h0]; ring
  have d01 : Jets.dot a' 0 1 = l * (k * Jets.dot a 0 1 + r * Jets.dot a 1 1) := by simp only [Jets.dot, h0, h1]; ring
  have d11 : Jets.dot a' 1 1 = l ^ 2 * Jets.dot a 1 1 := by simp only [Jets.dot, h1]; ring
  have dg : gdet a' = (k * l) ^ 2 * gdet a := by simp only [gdet, d00, d01, d11]; ring
  have p1 : 0 < i11 a := i11_pos hg
  have g0 := hg.ne'
  have kp : 0 < |k| := abs_pos.mpr hk
  have e11 : i11 a' = i11 a / |k| ^ 2 := by rw [sq_abs, i11, i11, d11, dg]; field_simp
  have e12 : i12 a' = (k * i12 a - r * i11 a) / (k ^ 2 * l) := by rw [i12, i12, i11, d01, dg]; field_simp; ring
  have s : Real.sqrt (i11 a') = Real.sqrt (i11 a) / |k| := by rw [e11, Real.sqrt_div p1.le, Real.sqrt_sq kp.le]
  have q0 : 0 < Real.sqrt (i11 a) := Real.sqrt_pos.mpr p1
  have qq : i11 a = Real.sqrt (i11 a) ^ 2 := (Real.sq_sqrt p1.le).symm
  have kk : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  simp only [conormal, con1, con2, s, e12, u1, u2]
  rw [kk]
  generalize Real.sqrt (i11 a) = q at *
  rw [qq]
  field_simp
  ring

/-- **The conormal derivative along the cut does not depend on the chart**, up to the orientation: `ψ` maps the cut into a line `{v = const}`. -/
theorem conormal_comp {X : Pl → ExteriorAmbient} {ψ : Pl → Pl} {v : Pl} (hX : DifferentiableAt ℝ X (ψ v)) (hψ : DifferentiableAt ℝ ψ v) {u : Pl → ℝ} (hu : DifferentiableAt ℝ u (ψ v)) (cut : (fderiv ℝ ψ v (0, 1)).1 = 0)
    (hk : (fderiv ℝ ψ v (1, 0)).1 ≠ 0) (hl : (fderiv ℝ ψ v (0, 1)).2 ≠ 0) (hg : 0 < gdet (surfaceEntries X (ψ v))) :
    conormal (surfaceEntries (fun v => X (ψ v)) v) (vjet (fun v => u (ψ v)) v) =
      (fderiv ℝ ψ v (1, 0)).1 / |(fderiv ℝ ψ v (1, 0)).1| * conormal (surfaceEntries X (ψ v)) (vjet u (ψ v)) := by
  have split (w : Pl) : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have dX : fderiv ℝ (fun v => X (ψ v)) v = (fderiv ℝ X (ψ v)).comp (fderiv ℝ ψ v) := fderiv_comp v hX hψ
  have du : fderiv ℝ (fun v => u (ψ v)) v = (fderiv ℝ u (ψ v)).comp (fderiv ℝ ψ v) := fderiv_comp v hu hψ
  have ent (Y : Pl → ExteriorAmbient) (p : Pl) (i : Fin 3) (j : Fin 5) : surfaceEntries Y p (.inl (i, j)) = vjet Y p j.succ i := jetOf_eq_vjet Y i j.succ p
  refine conormal_change (k := (fderiv ℝ ψ v (1, 0)).1) (r := (fderiv ℝ ψ v (1, 0)).2) (l := (fderiv ℝ ψ v (0, 1)).2) hk hl hg (fun i => ?_) (fun i => ?_) ?_ ?_
  · rw [ent, ent, ent]
    change (fderiv ℝ (fun v => X (ψ v)) v (1, 0)) i = _ * (fderiv ℝ X (ψ v) (1, 0)) i + _ * (fderiv ℝ X (ψ v) (0, 1)) i
    rw [dX, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [split (fderiv ℝ ψ v (1, 0)), map_add, map_smul, map_smul]
    simp
  · rw [ent, ent]
    change (fderiv ℝ (fun v => X (ψ v)) v (0, 1)) i = _ * (fderiv ℝ X (ψ v) (0, 1)) i
    rw [dX, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [split (fderiv ℝ ψ v (0, 1)), cut, map_add, map_smul, map_smul]
    simp
  · change fderiv ℝ (fun v => u (ψ v)) v (1, 0) = _ * fderiv ℝ u (ψ v) (1, 0) + _ * fderiv ℝ u (ψ v) (0, 1)
    rw [du, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [split (fderiv ℝ ψ v (1, 0)), map_add, map_smul, map_smul]
    simp
  · change fderiv ℝ (fun v => u (ψ v)) v (0, 1) = _ * fderiv ℝ u (ψ v) (0, 1)
    rw [du, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [split (fderiv ℝ ψ v (0, 1)), cut, map_add, map_smul, map_smul]
    simp


end Steklov.Realization.Nonlinear
