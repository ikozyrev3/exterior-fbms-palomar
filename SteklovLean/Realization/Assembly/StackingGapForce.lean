module

public import SteklovLean.Realization.Analytic.HalfGap

@[expose] public section

/-! # The half gaps of the stacking bridges as functions of finitely many numbers

The half gap `stackGap W` of a bridge is one function `stackGapLift W` of the angles and waists of the bridges of three neighbouring
interfaces, of the difference of the growths and of the point. It has six derivatives jointly in these numbers and the point, up to the
edge, off the centre of the bridge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The half gap at the pole `j` as a function of the lifted data and the point. -/
def stackGapLift {J : Type} [Fintype J] (W : ℝ × ℝ → ℝ × ℝ) (j : J) (y : LiftedData Empty J × ℝ × ℝ) : ℝ :=
  fullBaseDensity (markBase W) y.2 * (nativeBoundaryVerticalDenom (4/5) 0 (W y.2) *
    liftedField (4/5) 1 (y.1, (Real.artanh (4/5) + (W y.2).1, y.1.2.1 j + (W y.2).2)))

theorem fullBaseDensity_contDiffAt_six {P : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : ContDiffAt ℝ 7 P x) : ContDiffAt ℝ 6 (fullBaseDensity P) x := by
  have D : ContDiffAt ℝ 6 (fderiv ℝ P) x := h.fderiv_right (by norm_num)
  have g (v : ℝ × ℝ) : ContDiffAt ℝ 6 (fun z => fderiv ℝ P z v) x := D.clm_apply contDiffAt_const
  exact ((contDiffAt_const.add ((g _).pow 2)).add ((g _).pow 2)).sqrt (by positivity)

/-- **The half gap is a smooth function of its data**, up to the edge and off the centre, and has near every such point an extension across the
edge. The radius depends only on the chart `W` and on the separation `d` of the poles. -/
theorem stackGapLift_germ {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) {d : ℝ} (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ (∀ x : ℝ × ℝ, ‖x‖ ≤ ρ → ContDiffAt ℝ 7 (markBase W) x) ∧
      ∀ {J : Type} [Fintype J] (j : J) (P : LiftedData Empty J), (∀ k, k ≠ j → ∀ t : ℝ, |t| < d → ((P.2.1 j + t - P.2.1 k : ℝ) : Real.Angle) ≠ 0) →
        ∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ ≤ ρ → ∃ G : LiftedData Empty J × ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G (P, x) ∧ ∀ᶠ y in 𝓝 (P, x), 0 ≤ y.2.1 → stackGapLift W j y = G y := by
  have a1 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 7 W x := (hW.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (7 : ℕ∞) ≤ ⊤))).eventually (by simp)
  have a2 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 7 (markBase W) x := ((markBase_jet hW).1.of_le (WithTop.coe_le_coe.mpr (le_top : (7 : ℕ∞) ≤ ⊤))).eventually (by simp)
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp (a1.and a2)
  let ρ := min (min (ε / 2) (δ / 2)) (min (d / 8) (1 / 4))
  have hδ := hW.pos
  have hρ : 0 < ρ := by positivity
  have r1 : ρ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ d / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have nr (x : ℝ × ℝ) (hx : ‖x‖ ≤ ρ) : ContDiffAt ℝ 7 W x ∧ ContDiffAt ℝ 7 (markBase W) x := near (by rw [dist_zero_right]; linarith)
  refine ⟨ρ, hρ, by linarith, fun x hx => (nr x hx).2, fun {J} _ j P sep x hx x0 hs => ?_⟩
  obtain ⟨p3, p1, p4, -⟩ := hW.inverse 0 x (mem_closedBall_zero_iff.mpr (by linarith))
  obtain ⟨cW, cB⟩ := nr x hs
  have hw : ‖W x‖ ≤ 4 * ρ := by linarith
  have w1 : 0 ≤ (W x).1 := p4.mpr hx
  have off (k : J) : Real.artanh (4/5) < Real.artanh (4/5) + (W x).1 ∨ ((P.2.1 j + (W x).2 - P.2.1 k : ℝ) : Real.Angle) ≠ 0 := by
    rcases w1.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · have hw2 : |(W x).2| ≤ 4 * ρ := (norm_snd_le (W x)).trans hw
      refine Or.inr ?_
      by_cases hk : k = j
      · intro e
        rw [hk, add_sub_cancel_left, Real.Angle.coe_eq_zero_iff] at e
        obtain ⟨n, hn⟩ := e
        have n0 : n = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [← hn, zsmul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hw2
          nlinarith [Real.pi_gt_three]
        rw [n0, zero_smul] at hn
        have e0 : W x = 0 := Prod.ext h.symm hn.symm
        have z := (hW.inverse 0 0 (mem_closedBall_self hδ.le)).1
        rw [hW.zero] at z
        rw [e0, z] at p3
        exact x0 p3.symm
      · exact sep k hk _ (by linarith)
  have hcrit : criticality (4/5 : ℝ) ≠ 0 := by unfold criticality; norm_num
  obtain ⟨G, cG, eG⟩ := liftedField_germ (U := Empty) (V := J) 1 (by norm_num : (0:ℝ) < 4/5) (by norm_num) hcrit
    (P, (Real.artanh (4/5) + (W x).1, P.2.1 j + (W x).2)) (by change _ ≤ _ + _; linarith) (fun i => i.elim) (fun i => i.elim) off
  have sn : ContDiffAt ℝ 6 (fun y : LiftedData Empty J × ℝ × ℝ => W y.2) (P, x) :=
    ContDiffAt.comp (P, x) (g := W) (cW.of_le (by norm_num)) contDiffAt_snd
  let q : LiftedData Empty J × ℝ × ℝ → LiftedData Empty J × ℝ × ℝ := fun y => (y.1, (Real.artanh (4/5) + (W y.2).1, y.1.2.1 j + (W y.2).2))
  have cq : ContDiffAt ℝ 6 q (P, x) := contDiffAt_fst.prodMk ((contDiffAt_const.add sn.fst).prodMk
    ((by fun_prop : ContDiff ℝ 6 fun y : LiftedData Empty J × ℝ × ℝ => y.1.2.1 j).contDiffAt.add sn.snd))
  have ne : nativeBoundaryHorizontal (4/5) 0 (W x) ≠ 0 := by rw [p3]; exact x0
  have den : ContDiffAt ℝ 6 (fun y : LiftedData Empty J × ℝ × ℝ => nativeBoundaryVerticalDenom (4/5) 0 (W y.2)) (P, x) :=
    ContDiffAt.comp (P, x) (g := nativeBoundaryVerticalDenom (4/5) 0) (verticalDenom_regular ne) sn
  have dens : ContDiffAt ℝ 6 (fun y : LiftedData Empty J × ℝ × ℝ => fullBaseDensity (markBase W) y.2) (P, x) :=
    ContDiffAt.comp (P, x) (g := fullBaseDensity (markBase W)) (fullBaseDensity_contDiffAt_six cB) contDiffAt_snd
  have reg : ContDiffAt ℝ 6 (fun y : LiftedData Empty J × ℝ × ℝ => fullBaseDensity (markBase W) y.2 * (nativeBoundaryVerticalDenom (4/5) 0 (W y.2) * G (q y))) (P, x) :=
    dens.mul (den.mul (ContDiffAt.comp (P, x) (g := G) (f := q) (cG.of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))) cq))
  have ev : ∀ᶠ y : LiftedData Empty J × ℝ × ℝ in 𝓝 (P, x), ‖y.2‖ < δ :=
    (continuous_snd.norm.continuousAt (x := (P, x))).eventually (gt_mem_nhds (by change ‖x‖ < δ; linarith))
  have key : ∀ᶠ y : LiftedData Empty J × ℝ × ℝ in 𝓝 (P, x), 0 ≤ y.2.1 → stackGapLift W j y =
      fullBaseDensity (markBase W) y.2 * (nativeBoundaryVerticalDenom (4/5) 0 (W y.2) * G (q y)) := by
    filter_upwards [ev, cq.continuousAt.eventually eG] with y h1 h2 h3
    unfold stackGapLift
    rw [h2 (by
      change Real.artanh (4/5) ≤ Real.artanh (4/5) + (W y.2).1
      linarith [(hW.inverse 0 y.2 (mem_closedBall_zero_iff.mpr h1.le)).2.2.1.mpr h3])]
  exact ⟨_, reg, key⟩

/-- `stackGapLift_germ` without the extension. -/
theorem stackGapLift_regular {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) {d : ℝ} (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ (∀ x : ℝ × ℝ, ‖x‖ ≤ ρ → ContDiffAt ℝ 7 (markBase W) x) ∧
      ∀ {J : Type} [Fintype J] (j : J) (P : LiftedData Empty J), (∀ k, k ≠ j → ∀ t : ℝ, |t| < d → ((P.2.1 j + t - P.2.1 k : ℝ) : Real.Angle) ≠ 0) →
        ∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ ≤ ρ → ContDiffWithinAt ℝ 6 (stackGapLift W j) {y | 0 ≤ y.2.1} (P, x) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := stackGapLift_germ hW hd
  refine ⟨ρ, h1, h2, h3, fun j P sep x hx x0 hs => ?_⟩
  obtain ⟨G, cG, key⟩ := h4 j P sep x hx x0 hs
  exact cG.contDiffWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr key) (key.self_of_nhds hx)

/-- The lifted data at the bridge `(i, j)`: the poles are those of the interface `i` and the neighbouring ones. Inactive poles have
weight zero and lie opposite the bridge. -/
def stackGapData {N : ℕ → ℕ} (θ s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (ell i : ℕ) (j : Fin (N i)) : LiftedData Empty (Fin (N i) ⊕ middlePoles N i) :=
  (fun e => e.elim, Sum.elim (θ i) (Sum.elim (fun l => if 0 < i - 1 ∧ i - 1 < ell then θ (i - 1) l else θ i j + Real.pi)
    fun l => if 0 < i + 1 ∧ i + 1 < ell then θ (i + 1) l else θ i j + Real.pi), fun e => e.elim,
    Sum.elim (s i) (Sum.elim (fun l => if 0 < i - 1 ∧ i - 1 < ell then -(s (i - 1) l / 2) else 0)
      fun l => if 0 < i + 1 ∧ i + 1 < ell then -(s (i + 1) l / 2) else 0), stackingHalfGapHeight α i)

/-- **The half gap of the construction is the lifted half gap** at the points of the closed half ball. -/
theorem stackGap_eq_lift {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) {N : ℕ → ℕ} (θ s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) {ell i : ℕ} (hi : 0 < i ∧ i < ell)
    (j : Fin (N i)) {x : ℝ × ℝ} (h0 : 0 ≤ x.1) (hx : ‖x‖ ≤ δ) (hB : DifferentiableAt ℝ (markBase W) x) :
    gapPlane (stackGap W ell (fun r k => (θ r k : Real.Angle)) s α i j) x = stackGapLift W (.inl j) (stackGapData θ s α ell i j, x) := by
  have w1 : 0 ≤ (W x).1 := (hW.inverse 0 x (mem_closedBall_zero_iff.mpr hx)).2.2.1.mpr h0
  have ht : Real.artanh (4/5) ≤ Real.artanh (4/5) + (W x).1 := by linarith
  have eb : boundaryBaseHeight (4/5) (θ i j : Real.Angle).toReal W = fun z : ℂ => markBase W (z.re, z.im) := by
    funext z
    unfold boundaryBaseHeight markBase
    rw [BridgeScale.nativeBoundaryChartHeight_rotate]
  have pole (t : ℝ) : boundaryCylinderPolePullback (4/5) 0 (Real.artanh (4/5) + (W x).1) (θ i j + (W x).2 - t) =
      boundaryCylinderPoleFieldExtension (4/5) (t : Real.Angle) (⟨Real.artanh (4/5) + (W x).1, ht⟩, (θ i j : Real.Angle) + ((W x).2 : Real.Angle)) := by
    rw [← boundaryCylinderPolePullback_rotate (4/5) (t : Real.Angle)]
    unfold boundaryCylinderPolePullback
    rw [dite_eq_left ht]
    congr 1
    refine Prod.ext rfl ?_
    change (t : Real.Angle) + ((θ i j + (W x).2 - t : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]
    congr 1
    ring
  unfold gapPlane stackGap stackGapLift
  rw [eb, heightGraphAreaDensity_eq hB]
  congr 1
  unfold stackingVerticalHalfGapPullback
  rw [dite_eq_left (show 0 ≤ (W ((⟨x.1, x.2⟩ : ℂ).re, (⟨x.1, x.2⟩ : ℂ).im)).1 from w1)]
  simp only [nativeBoundaryVerticalDenom_rotate (4/5) (θ i j : Real.Angle).toReal]
  congr 1
  rw [stackingHalfGap_eq]
  unfold liftedField stackGapData
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, div_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have own : ∑ l, s i l * boundaryCylinderPolePullback (4/5) 0 (Real.artanh (4/5) + (W x).1) (θ i j + (W x).2 - θ i l) =
      stackingInterfaceField ell N (fun r k => (θ r k : Real.Angle)) s i (⟨Real.artanh (4/5) + (W x).1, ht⟩, (θ i j : Real.Angle) + ((W x).2 : Real.Angle)) := by
    unfold stackingInterfaceField
    rw [ite_eq_left hi]
    exact Finset.sum_congr rfl fun l _ => by rw [pole]
  have nb (r : ℕ) : ∑ l, (if 0 < r ∧ r < ell then -(s r l / 2) else 0) * boundaryCylinderPolePullback (4/5) 0 (Real.artanh (4/5) + (W x).1)
      (θ i j + (W x).2 - if 0 < r ∧ r < ell then θ r l else θ i j + Real.pi) =
      -(stackingInterfaceField ell N (fun r k => (θ r k : Real.Angle)) s r (⟨Real.artanh (4/5) + (W x).1, ht⟩, (θ i j : Real.Angle) + ((W x).2 : Real.Angle)) / 2) := by
    unfold stackingInterfaceField
    by_cases h : 0 < r ∧ r < ell
    · simp only [ite_eq_left h, pole]
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp only [ite_eq_right h, zero_mul, Finset.sum_const_zero, zero_div, neg_zero]
  rw [own, nb (i - 1), nb (i + 1)]
  change _ * _ + _ - (_ + _) / 2 = _
  ring


end SteklovLean.Realization.Assembly
