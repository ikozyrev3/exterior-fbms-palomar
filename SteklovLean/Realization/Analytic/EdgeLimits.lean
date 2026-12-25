module

public import SteklovLean.Realization.Analytic.ClosedJets
public import SteklovLean.Realization.Analytic.CutCoefficients
public import SteklovLean.Realization.Analytic.EdgeCoefficients

@[expose] public section

/-! **lem:conormal, the limits at the ends of a half cut.** On a rectangle with one side on the edge of the surface, where the chart is controlled only from inside, `Ω⁻¹ con₂` and the derivative of
`Ω⁻¹ con₁` along the cut tend to zero at the edge, if the chart meets the unit sphere orthogonally there. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section continuity
variable {J : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w : Fin 6 → ℝ × ℝ → ℝ}

theorem continuous_dot (hJ : ∀ k m, Continuous (J k m)) (i j : Fin 5) : Continuous fun p => dot (entries J w p) i j := by
  simp only [dot, entries, Sum.elim_inl]
  have := fun k (m : Fin 5) => hJ k m.succ
  fun_prop

theorem continuous_gdet (hJ : ∀ k m, Continuous (J k m)) : Continuous fun p => gdet (entries J w p) := by
  have := continuous_dot (w := w) hJ
  unfold gdet
  fun_prop

theorem i11_pos {a : Entry → ℝ} (h : 0 < gdet a) : 0 < i11 a := by
  have h0 : 0 ≤ dot a 0 0 := by unfold dot; linarith [mul_self_nonneg (a (.inl (0, 0))), mul_self_nonneg (a (.inl (1, 0))), mul_self_nonneg (a (.inl (2, 0)))]
  have h1 : 0 ≤ dot a 1 1 := by unfold dot; linarith [mul_self_nonneg (a (.inl (0, 1))), mul_self_nonneg (a (.inl (1, 1))), mul_self_nonneg (a (.inl (2, 1)))]
  refine mul_pos (h1.lt_of_ne fun e => ?_) (inv_pos.mpr h)
  rw [gdet, ← e, mul_zero] at h
  linarith [mul_self_nonneg (dot a 0 1)]

/-- The coefficients are continuous where the metric and the factor do not degenerate. -/
theorem continuousAt_aux (hJ : ∀ k m, Continuous (J k m)) (hw : ∀ m, Continuous (w m)) {p : ℝ × ℝ} (h : 0 < gdet (entries J w p)) (h0 : w 0 p ≠ 0) :
    ContinuousAt (fun p => aux2 (entries J w p)) p ∧ ContinuousAt (fun p => daux1 (entries J w p)) p := by
  have cd := fun i j => (continuous_dot (w := w) hJ i j).continuousAt (x := p)
  have cg := (continuous_gdet (w := w) hJ).continuousAt (x := p) |>.inv₀ h.ne'
  have c1 : ContinuousAt (fun p => i11 (entries J w p)) p := (cd 1 1).mul cg
  have c2 : ContinuousAt (fun p => i12 (entries J w p)) p := ((cd 0 1).mul cg).neg
  have s := c1.sqrt
  have si := s.inv₀ (Real.sqrt_pos.mpr (i11_pos h)).ne'
  have w0 : ContinuousAt (fun p => (entries J w p (.inr 0))⁻¹) p := (hw 0).continuousAt.inv₀ h0
  have w2 : ContinuousAt (fun p => entries J w p (.inr 2)) p := (hw 2).continuousAt
  have dE' : ContinuousAt (fun p => dE (entries J w p)) p := continuousAt_const.mul (cd 0 3)
  have dF' : ContinuousAt (fun p => dF (entries J w p)) p := (cd 3 1).add (cd 0 4)
  have dG' : ContinuousAt (fun p => dG (entries J w p)) p := continuousAt_const.mul (cd 1 4)
  have dd : ContinuousAt (fun p => ddet (entries J w p)) p := ((dE'.mul (cd 1 1)).add ((cd 0 0).mul dG')).sub (continuousAt_const.mul ((cd 0 1).mul dF'))
  have di : ContinuousAt (fun p => di11 (entries J w p)) p := (dG'.mul cg).sub ((cd 1 1).mul (dd.mul (cg.mul cg)))
  exact ⟨(c2.mul si).mul w0, ((di.mul (continuousAt_const.mul si)).mul w0).sub (s.mul (w2.mul (w0.mul w0)))⟩
end continuity

theorem edge_limits {δ a b e B m : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} (hδ : 0 < δ) (hab : a < b) (he : e = a ∨ e = b) (hB : 0 ≤ B) (hY : C3Bound (Ioo (-δ) δ ×ˢ Ioo a b) B Y)
    (hO : C3Bound (Ioo (-δ) δ ×ˢ Ioo a b) B fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))) (hm : 0 < m) (hdet : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo a b, m ≤ gdet (chartEntries Y p))
    (hc : ContinuousOn Y (Icc (-δ) δ ×ˢ Icc a b)) (h2 : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo a b, 0 < ‖Y p‖ ∧ ‖Y p‖ ≤ 2)
    (hed : ∀ t ∈ Icc (-δ) δ, ‖Y (t, e)‖ = 1 ∧ ∃ μ : ℝ, HasDerivWithinAt (fun s => Y (t, s)) (μ • Y (t, e)) (Icc a b) e) :
    Tendsto (fun s => aux2 (chartEntries Y (0, s))) (𝓝[Ioo a b] e) (𝓝 0) ∧ Tendsto (fun s => daux1 (chartEntries Y (0, s))) (𝓝[Ioo a b] e) (𝓝 0) := by
  set D : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo a b with hDdef
  have oD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have cD : Convex ℝ D := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have cl : closure D = Icc (-δ) δ ×ˢ Icc a b := by rw [hDdef, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo hab.ne]
  have eI : e ∈ Icc a b := by rcases he with rfl | rfl <;> constructor <;> linarith
  obtain ⟨J, j1, j2, -, j4⟩ := hY.exists_closed_jet oD cD le_rfl zero_le_one hB
  obtain ⟨W, w1, w2, -, w4⟩ := hO.exists_closed_jet oD cD le_rfl zero_le_one hB
  set w := W 0 with hw
  have en (p) (hp : p ∈ D) : chartEntries Y p = entries J w p := by
    funext i
    rcases i with ⟨k, j⟩ | j
    · exact j4 k j.succ hp
    · exact w4 0 j hp
  have val (k) : EqOn (fun p => Y p k) (J k 0) (closure D) := by
    refine EqOn.of_subset_closure (s := D) (fun p hp => j4 k 0 hp) ?_ (j2 k 0).continuousOn subset_closure subset_rfl
    rw [cl]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hc
  have csp : Continuous fun p => sp J 0 0 p := by have := fun k => j2 k 0; unfold sp; fun_prop
  have nrm (p) (hp : p ∈ D) : w 0 p = ‖Y p‖⁻¹ ∧ sp J 0 0 p = ‖Y p‖ ^ 2 := by
    constructor
    · rw [← articleAuxiliaryRadialOmegaProfile_eq_inv (h2 p hp).1 (h2 p hp).2]
      exact (w4 0 0 hp).symm.trans (by simp [jetOf, scalarEmb, articleAuxiliaryRadialOmegaAmbient])
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [sp, ← val _ (subset_closure hp), Real.norm_eq_abs, sq_abs]
      ring
  have hn : ∀ p ∈ closure D, w 0 p ^ 2 * sp J 0 0 p = 1 := by
    refine closure_minimal (fun p hp => ?_) (isClosed_eq (((w2 0 0).pow 2).mul csp) continuous_const)
    obtain ⟨n1, n2⟩ := nrm p hp
    have := (h2 p hp).1.ne'
    change w 0 p ^ 2 * sp J 0 0 p = 1
    rw [n1, n2]; field_simp
  have w0 : ∀ p ∈ closure D, 0 ≤ w 0 p :=
    closure_minimal (fun p hp => by change 0 ≤ w 0 p; rw [(nrm p hp).1]; positivity) (isClosed_le continuous_const (w2 0 0))
  have gd : ∀ p ∈ closure D, m ≤ gdet (entries J w p) :=
    closure_minimal (fun p hp => by change m ≤ gdet (entries J w p); rw [← en p hp]; exact hdet p hp) (isClosed_le continuous_const (continuous_gdet j2))
  have ed (t) (ht : (t, e) ∈ closure D) : t ∈ Icc (-δ) δ := by rw [cl] at ht; exact ht.1
  have hs (t) (ht : (t, e) ∈ closure D) : w 0 (t, e) = 1 := by
    have h1 := hn _ ht
    have h3 : sp J 0 0 (t, e) = 1 := by
      have h4 := (hed t (ed t ht)).1
      have h5 : ‖Y (t, e)‖ ^ 2 = 1 := by rw [h4]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h5
      simp only [Real.norm_eq_abs, sq_abs] at h5
      simp only [sp, ← val _ ht]
      linarith
    rw [h3, mul_one] at h1
    nlinarith [w0 _ ht]
  have hp0 : ((0 : ℝ), e) ∈ closure D := by rw [cl]; exact ⟨⟨by linarith, hδ.le⟩, eI⟩
  have l2 (t) (ht : t ∈ Icc (-δ) δ) : {s | (t, s) ∈ closure D} = Icc a b := by rw [cl]; ext s; exact and_iff_right ht
  have l1 : {t | (t, e) ∈ closure D} = Icc (-δ) δ := by rw [cl]; ext s; exact and_iff_left eI
  have ho (t) (ht : (t, e) ∈ closure D) : ∃ μ : ℝ, ∀ k, J k 2 (t, e) = μ * J k 0 (t, e) := by
    obtain ⟨-, μ, hμ⟩ := hed t (ed t ht)
    refine ⟨μ, fun k => ?_⟩
    have d := (j1 k).d2 _ ht
    dsimp only at d
    rw [l2 t (ed t ht)] at d
    have d' := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivWithinAt e hμ
    have mem (s) (h : s ∈ Icc a b) : (t, s) ∈ closure D := by rw [cl]; exact ⟨ed t ht, h⟩
    have := (uniqueDiffOn_Icc hab e eI).eq_deriv _ (d.congr (fun s hs => val k (mem s hs)) (val k ht)) d'
    rw [this, ← val k ht]
    simp
  have pos : 0 < gdet (entries J w (0, e)) := hm.trans_le (gd _ hp0)
  obtain ⟨z1, z2⟩ := edge_aux j1 (w1 0) hp0 (by rw [l1]; exact uniqueDiffOn_Icc (by linarith) _ ⟨by linarith, hδ.le⟩) (by rw [l2 0 ⟨by linarith, hδ.le⟩]; exact uniqueDiffOn_Icc hab e eI)
    hn hs ho pos (i11_pos pos)
  obtain ⟨c1, c2⟩ := continuousAt_aux j2 (w2 0) pos (ne_of_eq_of_ne (hs 0 hp0) one_ne_zero)
  have line : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝[Ioo a b] e) (𝓝 (0, e)) := (Continuous.tendsto (by fun_prop) e).mono_left nhdsWithin_le_nhds
  have eq (s) (hs : s ∈ Ioo a b) : chartEntries Y (0, s) = entries J w (0, s) := en _ ⟨⟨by linarith, hδ⟩, hs⟩
  constructor
  · have := c1.tendsto.comp line
    rw [z1] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eq s hs]; rfl
  · have := c2.tendsto.comp line
    rw [z2] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eq s hs]; rfl


end Steklov.Realization.Analytic.Jets
