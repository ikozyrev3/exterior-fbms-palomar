module

public import SteklovLean.Realization.Nonlinear.CurvatureMap

@[expose] public section

/-! **The initial error in the charts.** `chartCurvature` of the zero height at a point of a chart is `Ω r² H` of the surface there, up to the orientation of the chart; so prop:initialerror, a statement on the surface, can be read in the charts of the broken spaces. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **The mean curvature of the coefficients is the trace of the second form** for the normal of the chart. -/
theorem mean_eq_secondTrace {X : Pl → ExteriorAmbient} {p : Pl} (hX : ContDiffAt ℝ 2 X p) (inj : Injective (fderiv ℝ X p)) : mean (surfaceEntries X p) = secondTrace (chartNormal X p) X p := by
  have g0 := gdet_chart_pos inj
  have gd := gdet_chart X p
  have c0 : 0 < ‖crossOf (fderiv ℝ X p)‖ := norm_pos_iff.mpr (crossOf_ne_zero inj)
  have d (i j : Fin 5) : dot (surfaceEntries X p) i j = ⟪vjet X p i.succ, vjet X p j.succ⟫ := by
    rw [inner_eq_sp]
    simp only [dot, surfaceEntries, entries, Sum.elim_inl, jetOf_eq_vjet, sp]
  have s (i : Fin 5) : sff (surfaceEntries X p) i = ⟪chartNormal X p, vjet X p i.succ⟫ := by
    have t : trip (surfaceEntries X p) i = ⟪vjet X p i.succ, crossOf (fderiv ℝ X p)⟫ := by
      rw [crossOf_sp]
      simp only [trip, surfaceEntries, entries, Sum.elim_inl, jetOf_eq_vjet, tp]
      rfl
    rw [sff, t, gd, Real.sqrt_sq c0.le, chartNormal, unitCross, real_inner_smul_left, real_inner_comm, mul_comm]
  have sym : fderiv ℝ (fderiv ℝ X) p (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ X) p (1, 0) (0, 1) := (hX.isSymmSndFDerivAt (by simp)).eq _ _
  have e : gdet (surfaceEntries X p) = ⟪fderiv ℝ X p (1, 0), fderiv ℝ X p (1, 0)⟫ * ⟪fderiv ℝ X p (0, 1), fderiv ℝ X p (0, 1)⟫ - ⟪fderiv ℝ X p (1, 0), fderiv ℝ X p (0, 1)⟫ ^ 2 := by
    rw [gdet, d, d, d, sq]; rfl
  rw [mean, i11, i12, i22, s, s, s, d, d, d, secondTrace, traceForm, ← e]
  change ⟪fderiv ℝ X p (0, 1), fderiv ℝ X p (0, 1)⟫ * _ * ⟪chartNormal X p, fderiv ℝ (fderiv ℝ X) p (1, 0) (1, 0)⟫ + 2 * (-(⟪fderiv ℝ X p (1, 0), fderiv ℝ X p (0, 1)⟫ * _) * ⟪chartNormal X p, fderiv ℝ (fderiv ℝ X) p (0, 1) (1, 0)⟫) +
    ⟪fderiv ℝ X p (1, 0), fderiv ℝ X p (1, 0)⟫ * _ * ⟪chartNormal X p, fderiv ℝ (fderiv ℝ X) p (0, 1) (0, 1)⟫ = _
  rw [sym]
  field_simp
  ring

/-- The graph of the zero height is the surface. -/
theorem graph_zero {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {X : Pl → ExteriorAmbient} {p : Pl} (h1 : 1 ≤ ‖X p‖) (inj : Injective (fderiv ℝ X p)) :
    auxiliaryChartGraph β X (chartNormal X) (fun _ => 0) p = X p :=
  congrArg Prod.fst (fl.2.2.1 _ (hV _ _ h1 (unitCross_norm inj)))

/-- **`chartCurvature` of the zero height** is `Ω r²` times the trace of the second form of the chart. The hypotheses are needed near `p` in the chart only up to its edge: `X` is smooth and an immersion near `p`, with values in the exterior. -/
theorem chartCurvature_zero {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {X : Pl → ExteriorAmbient} {p : Pl} (r : ℝ) (hX : ContDiffAt ℝ 2 X p)
    (inj : Injective (fderiv ℝ X p)) (h1 : ∀ᶠ q in 𝓝 p, 1 ≤ ‖X q‖) : chartCurvature β X r (fun _ => 0) p = W (X p) * r ^ 2 * secondTrace (chartNormal X p) X p := by
  have cr : ContinuousAt (fun q => crossOf (fderiv ℝ X q)) p := crossOf_contDiff.continuous.continuousAt.comp (hX.fderiv_right (m := 1) (by norm_num)).continuousAt
  have e : auxiliaryChartGraph β X (chartNormal X) (fun _ => 0) =ᶠ[𝓝 p] X := by
    filter_upwards [h1, cr.eventually_ne (crossOf_ne_zero inj)] with q a b using graph_zero fl hV a (injective_of_cross b)
  rw [chartCurvature, surfaceEntries_congr e, mean_eq_secondTrace hX inj]

/-- **An immersion with values in the surface** has the mean curvature of the surface. -/
theorem trace_of_into {M : Set ExteriorAmbient} {X Ψ : Pl → ExteriorAmbient} {E : Set Pl} {p z : Pl} {N : ExteriorAmbient} (hX : ContDiffAt ℝ 2 X p) (inj : Injective (fderiv ℝ X p)) (into : ∀ᶠ q in 𝓝 p, X q ∈ M) (h' : surfaceChart M Ψ E z) (e : X p = Ψ z)
    (hN : normalAt M (X p) N) : (∀ v, ⟪N, fderiv ℝ X p v⟫ = 0) ∧ secondTrace N X p = secondTrace N Ψ z := by
  have t : Tendsto X (𝓝 p) (𝓝[M] (X p)) := tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt, into⟩
  have hd := (hX.differentiableAt (by simp)).hasFDerivAt
  have o (v : Pl) : ⟪N, fderiv ℝ X p v⟫ = 0 := by
    have o1 : (fun z => ⟪X z - X p, N⟫) =o[𝓝 p] fun z => z - p := (hN.comp_tendsto t).trans_isBigO hd.isBigO_sub
    have h1 : HasFDerivAt (fun z => ⟪N, X z⟫) ((innerSL ℝ N).comp (fderiv ℝ X p)) p := (innerSL ℝ N).hasFDerivAt.comp p hd
    have h2 : HasFDerivAt (fun z => ⟪N, X z⟫) (0 : Pl →L[ℝ] ℝ) p := by
      refine HasFDerivAt.of_isLittleO (o1.congr_left fun z => ?_)
      rw [real_inner_comm, inner_sub_right]
      simp
    exact congrArg (fun T : Pl →L[ℝ] ℝ => T v) (h1.unique h2)
  refine ⟨o, ?_⟩
  obtain ⟨Y, hY, hl⟩ := immersion_local_parameters (n := 2) (by norm_num) h'.smooth h'.inj
  let q : Pl → Pl := Y ∘ X
  have q0 : q p = z := by
    change Y (X p) = z
    rw [e]; exact hl.self_of_nhds
  have hq : ContDiffAt ℝ 2 q p := (by rw [e]; exact hY : ContDiffAt ℝ 2 Y (X p)).comp p hX
  have hP : ContDiffAt ℝ 2 Ψ (q p) := by rw [q0]; exact h'.smooth
  have eq : X =ᶠ[𝓝 p] Ψ ∘ q := by
    have h1 : ∀ᶠ x in 𝓝[M] (Ψ z), Ψ (Y x) = x := by
      rw [← h'.nhds]
      change ∀ᶠ w in 𝓝[E] z, Ψ (Y (Ψ w)) = Ψ w
      filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with w hw
      rw [hw]
    rw [← e] at h1
    exact (t.eventually h1).mono fun w hw => hw.symm
  have j1 : fderiv ℝ X p = fderiv ℝ (Ψ ∘ q) p := eq.fderiv_eq
  have j2 : fderiv ℝ (fderiv ℝ X) p = fderiv ℝ (fderiv ℝ (Ψ ∘ q)) p := (Filter.EventuallyEq.fderiv eq).fderiv_eq
  obtain ⟨a, b, hab, ha, hb⟩ := exists_frame inj
  have t1 := trace_reparam (P := X) (q := id) (z := p) (a := a) (b := b) (N := N) (g := 1) hX contDiffAt_id one_ne_zero (gram_ne_zero inj) hab ha hb o
  have o' : ∀ v, ⟪N, fderiv ℝ Ψ (q p) v⟫ = 0 := by rw [q0]; exact h'.orthogonal (by rw [← e]; exact hN)
  have t2 := trace_reparam (P := Ψ) (q := q) (z := p) (a := a) (b := b) (N := N) (g := 1) hP hq one_ne_zero (by rw [q0]; exact gram_ne_zero h'.inj) (by rw [← j1]; exact hab) (by rw [← j1]; exact ha) (by rw [← j1]; exact hb) o'
  rw [one_mul] at t1 t2
  rw [← j2, q0] at t2
  exact t1.symm.trans t2

/-- **The initial error in a chart of the surface**: with the normal field `ν` of `M`, `chartCurvature` is `± Ω r² H`, the sign being `⟨n, ν⟩` for the normal `n` of the chart. -/
theorem chartCurvature_surface {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) {X : Pl → ExteriorAmbient} {p : Pl} (r : ℝ) (hX : ContDiffAt ℝ 2 X p) (inj : Injective (fderiv ℝ X p)) (into : ∀ᶠ q in 𝓝 p, X q ∈ M) (h1 : ∀ᶠ q in 𝓝 p, 1 ≤ ‖X q‖) :
    |⟪chartNormal X p, ν (X p)⟫| = 1 ∧ chartCurvature β X r (fun _ => 0) p = ⟪chartNormal X p, ν (X p)⟫ * (W (X p) * r ^ 2 * H (X p)) := by
  have hM : X p ∈ M := into.self_of_nhds
  obtain ⟨n1, n2⟩ := hν.2 _ hM
  obtain ⟨Φ, D, y, c, hy, hh⟩ := hH _ hM
  obtain ⟨o, tr⟩ := trace_of_into hX inj into c hy.symm n2
  have m : ν (X p) = ⟪chartNormal X p, ν (X p)⟫ • chartNormal X p := by
    have nn : ‖chartNormal X p‖ = 1 := unitCross_norm inj
    have ot (v : Pl) : ⟪chartNormal X p, fderiv ℝ X p v⟫ = 0 := by rw [real_inner_comm]; exact unitCross_orthogonal _ v
    let w := ν (X p) - ⟪chartNormal X p, ν (X p)⟫ • chartNormal X p
    have w0 : ⟪chartNormal X p, w⟫ = 0 := by rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, nn]; ring
    obtain ⟨v, hv⟩ := tangent_of_orthogonal inj nn ot w0
    have z : ⟪w, w⟫ = 0 := by
      nth_rewrite 2 [← hv]
      rw [inner_sub_left, real_inner_smul_left, o, ot, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp z)
  have nn : ‖chartNormal X p‖ = 1 := unitCross_norm inj
  have a : |⟪chartNormal X p, ν (X p)⟫| = 1 := by
    have := congrArg norm m
    rw [n1, norm_smul, nn, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  refine ⟨a, ?_⟩
  have e : H (X p) = ⟪chartNormal X p, ν (X p)⟫ * secondTrace (chartNormal X p) X p := by
    rw [← hh, ← tr]
    conv_lhs => rw [m]
    simp only [secondTrace, traceForm, real_inner_smul_left]
    ring
  have ss : ⟪chartNormal X p, ν (X p)⟫ * ⟪chartNormal X p, ν (X p)⟫ = 1 := by rw [← sq, ← sq_abs, a, one_pow]
  rw [chartCurvature_zero fl hV r hX inj h1, e]
  linear_combination (-(W (X p) * r ^ 2 * secondTrace (chartNormal X p) X p)) * ss

/-- **The Hölder bound of a function on the surface, read in a chart.** `r` is the scale of the surface at `X p`; the chart stretches the segment from `p` to `p'` by at most `L r`. -/
theorem surface_holder_chart {M : Set ExteriorAmbient} {X : Pl → ExteriorAmbient} {r α κ B L : ℝ} {q : ExteriorAmbient → ℝ} {p p' : Pl} (hr : 0 < r) (hα : 0 ≤ α) (hB : 0 ≤ B) (hL : 0 ≤ L) (h : sourceBoundAt M r α κ B q (X p))
    (hM : ∀ y ∈ segment ℝ p p', X y ∈ M) (hc : ContinuousOn X (segment ℝ p p')) (lip : ∀ y ∈ segment ℝ p p', ‖X p - X y‖ ≤ L * r * dist p y) (sm : L * dist p p' ≤ κ) : |q (X p) - q (X p')| ≤ B * (L * dist p p') ^ α := by
  have seg (y : Pl) (hy : y ∈ segment ℝ p p') : dist p y ≤ dist p p' := by
    have := (convex_closedBall p (dist p p')).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hy
    rwa [mem_closedBall, dist_comm] at this
  have im : X '' segment ℝ p p' ⊆ M ∩ closedBall (X p) (κ * r) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hM y hy, ?_⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    calc _ ≤ L * r * dist p y := lip y hy
      _ ≤ L * r * dist p p' := mul_le_mul_of_nonneg_left (seg y hy) (by positivity)
      _ = L * dist p p' * r := by ring
      _ ≤ κ * r := mul_le_mul_of_nonneg_right sm hr.le
  have mem : X p' ∈ surfacePatch M (X p) (κ * r) :=
    ((convex_segment p p').isPreconnected.image X hc).subset_connectedComponentIn (mem_image_of_mem X (left_mem_segment ℝ p p')) im (mem_image_of_mem X (right_mem_segment ℝ p p'))
  refine (h.2 _ mem).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hα) hB)
  rw [div_le_iff₀ hr]
  exact (lip p' (right_mem_segment ℝ p p')).trans_eq (by ring)

/-- **Change of the scale**: `f = σ m² Q` with a sign `σ` and a ratio `m` of two scales. -/
theorem ratio_holder {A K B m m' Q Q' e e' σ : ℝ} (hK : 0 ≤ K) (hσ : |σ| = 1) (m0 : |m| ≤ K) (m1 : |m'| ≤ K) (Q1 : |Q'| ≤ B) (hm : |m - m'| ≤ A * e') (hQ : |Q - Q'| ≤ B * e) (hA : 0 ≤ A) (he' : 0 ≤ e') :
    |σ * (m ^ 2 * Q) - σ * (m' ^ 2 * Q')| ≤ B * (K ^ 2 * e + 2 * K * (A * e')) := by
  have e1 : σ * (m ^ 2 * Q) - σ * (m' ^ 2 * Q') = σ * (m ^ 2 * (Q - Q') + (m + m') * (m - m') * Q') := by ring
  rw [e1, abs_mul, hσ, one_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have a : |m| ^ 2 * |Q - Q'| ≤ K ^ 2 * (B * e) := by gcongr
  have b : |m + m'| * |m - m'| * |Q'| ≤ 2 * K * (A * e') * B := by
    have : |m + m'| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
    gcongr
  linarith


end Steklov.Realization.Nonlinear
