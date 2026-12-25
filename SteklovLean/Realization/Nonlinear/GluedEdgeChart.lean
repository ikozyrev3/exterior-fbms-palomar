module

public import SteklovLean.Realization.Nonlinear.CollarEdgeCharts

@[expose] public section

/-! **lem:nonlinear, first assertion: the glued sheet chart is a chart with edge.** At every point outside the disks of radius `R` around the centres the glued chart is either the chart of one collar or the sheet itself. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- The chart depends only on the germ of the map. -/
theorem EdgeChart.congr {M : Set ExteriorAmbient} {D : Set (ℝ × ℝ)} {w x : ℝ × ℝ} {r : ℝ} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : EdgeChart M D w r Y x) (e' : Y' =ᶠ[𝓝[D] x] Y) : EdgeChart M D w r Y' x := by
  obtain ⟨m, i, E, s, q, l, n⟩ := h
  exact ⟨m, by filter_upwards [i, e'] with y a b; rwa [b], E, s, e'.trans q, l, n⟩

/-- A smaller lower bound of the derivative. -/
theorem EdgeChart.weaken {M : Set ExteriorAmbient} {D : Set (ℝ × ℝ)} {w x : ℝ × ℝ} {r r' : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} (h : EdgeChart M D w r Y x) (hr : r' ≤ r) : EdgeChart M D w r' Y x := by
  obtain ⟨m, i, E, s, q, l, n⟩ := h
  exact ⟨m, i, E, s, q, fun v => (mul_le_mul_of_nonneg_right hr (norm_nonneg v)).trans (l v), n⟩

theorem glued_edgeChart {J : Type} [Finite J] {c ε R m : ℝ} {t θ : J → ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : J → ℂ → ExteriorAmbient} {M : Set ExteriorAmbient} (hc : 1 / 2 ≤ c) (hc1 : c < 1) (hε : ε ≤ 1 / 20) (hR : 0 < R)
    (hO : ∀ a b, O (a, b + 2 * Real.pi) = O (a, b)) (hRl : ∀ j, 2 * R ≤ annulusRadius c (t j)) (apart : CentresApart R t θ fun j => annulusRadius c (t j)) (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (away : ∀ q : ℝ × ℝ, Real.artanh c ≤ q.1 → (∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) → EdgeChart M {q | Real.artanh c ≤ q.1} (1, 0) (m * annulusRadius c q.1) O q)
    (piece : ∀ j, ChartPiece (1 / 20) ε (Real.artanh c) c (t j) (θ j) (annulusRadius c (t j)) R O (Z j))
    (kind : ∀ j, t j = Real.artanh c ∧ EdgeOrthogonal R (Z j) ∧ EdgeSmooth R (Z j) ∨ Real.artanh c + 1 ≤ t j)
    (mem : ∀ j, ∀ y : ℂ, (t j = Real.artanh c → y ∈ side true) → 17 / 20 * R ≤ ‖y‖ → ‖y‖ < 7 / 4 * R → Z j y ∈ M) :
    ∀ q : ℝ × ℝ, Real.artanh c ≤ q.1 → (∀ j, R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) →
      EdgeChart M {q | Real.artanh c ≤ q.1} (1, 0) (min m (1 / 2) * annulusRadius c q.1) (gluedChart R t θ (fun j => annulusRadius c (t j)) O Z) q := by
  intro q hq far
  have c0 : 0 < c := by linarith
  have l0 := annulusRadius_pos c0 hc1 q.1
  have lp (j) : 0 < annulusRadius c (t j) := annulusRadius_pos c0 hc1 _
  have cont (j) : Continuous fun p => ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) p‖ := by
    simp only [norm_centreCoord (lp j)]
    exact continuous_const.mul (holeDist_continuous _ _)
  by_cases near : ∃ j, ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖ < 7 / 4 * R
  · obtain ⟨j, hj⟩ := near
    have fj := far j
    have germ : gluedChart R t θ (fun j => annulusRadius c (t j)) O Z =ᶠ[𝓝 q] fun p => Z j (centreCoord (t j) (θ j) (annulusRadius c (t j)) p) := by
      filter_upwards [(cont j).continuousAt.eventually (gt_mem_nhds hj)] with p hp
      rw [gluedChart_near apart (j := j) (by linarith)]
    have into : ∀ᶠ p in 𝓝[{p | Real.artanh c ≤ p.1}] q, Z j (centreCoord (t j) (θ j) (annulusRadius c (t j)) p) ∈ M := by
      filter_upwards [((cont j).continuousAt.eventually (gt_mem_nhds hj)).filter_mono nhdsWithin_le_nhds, ((cont j).continuousAt.eventually (lt_mem_nhds (show 17 / 20 * R < _ by linarith))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p p1 p2 p3
      refine mem j _ (fun h => ?_) p2.le p1
      change 0 ≤ annulusRadius c (t j) * (p.1 - t j)
      rw [h]
      exact mul_nonneg (by rw [← h]; exact (lp j).le) (sub_nonneg.mpr p3)
    refine EdgeChart.congr (EdgeChart.weaken ?_ (mul_le_mul_of_nonneg_right (min_le_right m (1 / 2)) l0.le)) (germ.filter_mono nhdsWithin_le_nhds)
    rcases hq.lt_or_eq with h | h
    · exact collar_interior_edgeChart (piece j) hc hc1 (lp j) hR (by linarith [hRl j]) hε h (by linarith) hj ext into
    · rcases kind j with ⟨k1, k2, k3⟩ | k
      · have lj : annulusRadius c (t j) = c := by rw [k1]; exact annulusRadius_boundary c0 hc1
        have pj := piece j
        have rj := hRl j
        rw [lj] at pj rj hj fj into ⊢
        rw [k1] at pj hj fj into ⊢
        exact collar_edge_edgeChart pj k2 k3 hc hc1 hR (by linarith) hε h.symm (by linarith) hj into
      · exfalso
        have a := (Complex.abs_re_le_norm (centreCoord (t j) (θ j) (annulusRadius c (t j)) q)).trans_lt hj
        change |annulusRadius c (t j) * (q.1 - t j)| < _ at a
        rw [abs_mul, abs_of_pos (lp j), abs_sub_comm, abs_of_nonneg (show 0 ≤ t j - q.1 by linarith)] at a
        have := mul_le_mul_of_nonneg_left (show 1 ≤ t j - q.1 by linarith) (lp j).le
        linarith [hRl j]
  · push Not at near
    have germ : gluedChart R t θ (fun j => annulusRadius c (t j)) O Z =ᶠ[𝓝[{q | Real.artanh c ≤ q.1}] q] O := by
      filter_upwards [(eventually_all.mpr fun j => (cont j).continuousAt.eventually (lt_mem_nhds (show 33 / 20 * R < ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖ by linarith [near j]))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp'
      exact gluedChart_away lp hO piece hp' fun j => (hp j).le
    exact ((away q hq fun j => by linarith [near j]).weaken (mul_le_mul_of_nonneg_right (min_le_left m (1 / 2)) l0.le)).congr germ


end Steklov.Realization.Nonlinear
