module

public import SteklovLean.Realization.Analytic.BlendedHeight
public import SteklovLean.Realization.Analytic.HalfBase

@[expose] public section

/-! **The edge condition of normal graphs in a half tube.** The tube of a half centre preserves the edge and carries the conormal direction of the edge to a multiple of itself. Hence the height
of a surface over the catenoid has vanishing normal derivative on the edge if and only if the surface, as a graph in the chart, has (`flat_down`, `flat_up`). The quotient of a field with the Robin
condition by the length of the position has the Neumann condition (`quotient_flat`). -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The function has a derivative at `x` up to the edge, and its derivative in the direction normal to the edge vanishes. -/
def EdgeFlat (f : ℂ → ℝ) (x : ℂ) : Prop := ∃ D : ℂ →L[ℝ] ℝ, HasFDerivWithinAt f D (side true) x ∧ D 1 = 0

theorem EdgeFlat.congr {f g : ℂ → ℝ} {x : ℂ} (h : EdgeFlat f x) (e : g =ᶠ[𝓝[side true] x] f) (hx : x ∈ side true) : EdgeFlat g x := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1.congr_of_eventuallyEq e (e.self_of_nhdsWithin hx), h2⟩

theorem EdgeFlat.scale {f : ℂ → ℝ} {R : ℝ} (hR : 0 ≤ R) {x : ℂ} (h : EdgeFlat f (R • x)) : EdgeFlat (fun w => f (R • w)) x := by
  obtain ⟨D, h1, h2⟩ := h
  have l : HasFDerivWithinAt (fun w : ℂ => R • w) (R • ContinuousLinearMap.id ℝ ℂ) (side true) x := (hasFDerivWithinAt_id x _).const_smul R
  refine ⟨_, HasFDerivWithinAt.comp x (g := f) (f := fun w : ℂ => R • w) h1 l fun w hw => ?_, ?_⟩
  · change 0 ≤ (R • w).re
    rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg hR hw
  · change D (R • (1 : ℂ)) = 0
    rw [map_smul, h2, smul_zero]

theorem tube_deriv {half : Bool} {T : V → V} {r : ℝ} {M : ℕ → ℝ} (h : TubeBounds half T r M) (hr : 0 < r) {y : V} (hy : y ∈ tube half r) :
    ‖fderivWithin ℝ T (tube half r) y - ContinuousLinearMap.id ℝ V‖ ≤ M 2 * ‖y‖ := by
  have u := tube_unique half r
  have z0 : (0 : V) ∈ tube half r := ⟨⟨by cases half <;> simp [side], mem_univ _⟩, mem_ball_self hr⟩
  have s1 : ContDiffOn ℝ 1 (fderivWithin ℝ T (tube half r)) (tube half r) := (contDiffOn_infty.mp h.smooth 2).fderivWithin u (by norm_num)
  have := (tube_convex half r).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ T (tube half r)) (C := M 2) (s1.differentiableOn (by norm_num)) (fun w hw => by
    rw [← norm_iteratedFDerivWithin_one _ (u w hw), norm_iteratedFDerivWithin_fderivWithin u hw]
    exact h.bound 2 2 le_rfl w hw) z0 hy
  rwa [h.deriv, sub_zero] at this

/-- The conormal direction of the edge is preserved by the tubes of the half centres. -/
theorem half_tube_conormal {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ s : ℝ, s ≤ r → ∀ y ∈ tube true s, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ (halfTube p.1 p.2) (tube true s) y (1, 0) = k • ((1, 0) : V) := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  obtain ⟨r₀, hr₀, mO, -⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (hK1 p hp).1 (hK1 p hp).2
  refine ⟨r₀, hr₀, fun p hp s hs y hy h0 => ?_⟩
  obtain ⟨-, -, -, -, f5⟩ := half_tube_on (hK1 p hp).1 (hK1 p hp).2 p.2 hη oU sβ β0 flow hr₀ fun y hy => gO _ (mO p hp y hy)
  have e1 : tube true s = tube true r₀ ∩ ball 0 s := by
    rw [tube, tube, inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball hs)]
  rw [e1, fderivWithin_inter (isOpen_ball.mem_nhds hy.2)]
  exact f5 y (tube_mono true hs hy) h0

/-- A point of the tube over the edge lies on a normal of the edge. -/
theorem tube_edge_back {T : V → V} {r : ℝ} {M : ℕ → ℝ} (h : TubeBounds true T r M) (hr : 0 < r) (hM : 0 ≤ M 2) (small : M 2 * r ≤ 1 / 8) {y : V} (hy : y ∈ tube true r)
    (h0 : (T y).1.re = 0) : y.1.re = 0 := by
  have y0 : 0 ≤ y.1.re := hy.1.1
  let q : V := (⟨0, y.1.im⟩, y.2)
  have hq : q ∈ tube true r := by
    refine ⟨⟨le_refl (0 : ℝ), mem_univ _⟩, mem_ball_zero_iff.mpr (lt_of_le_of_lt ?_ (mem_ball_zero_iff.mp hy.2))⟩
    refine max_le_max ?_ le_rfl
    have : (⟨0, y.1.im⟩ : ℂ) = (y.1.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    change ‖(⟨0, y.1.im⟩ : ℂ)‖ ≤ _
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact Complex.abs_im_le_norm _
  have := (tube_convex true r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => T x - x)
    (f' := fun x => fderivWithin ℝ T (tube true r) x - ContinuousLinearMap.id ℝ V) (C := 1 / 8)
    (fun x hx => ((h.smooth.differentiableOn (by simp)) x hx).hasFDerivWithinAt.sub (hasFDerivWithinAt_id x _))
    (fun x hx => (tube_deriv h hr hx).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx.2).le hM).trans small)) hq hy
  have d : ‖y - q‖ = y.1.re := by
    have e : y - q = ((y.1.re : ℂ), 0) := by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [q]
    rw [e, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_of_nonneg y0]; exact max_eq_left y0
  rw [d] at this
  have e := h.edge rfl q hq rfl
  have b := ((Complex.abs_re_le_norm _).trans (norm_fst_le _)).trans this
  have e2 : ((T y - y - (T q - q)).1).re = -y.1.re := by
    simp only [Prod.fst_sub, Complex.sub_re, h0, e]; simp [q]
  rw [e2, abs_neg, abs_of_nonneg y0] at b
  linarith

/-- The derivatives of a graph over the base of the tube and of the same surface as a graph in the chart. -/
theorem graph_chain {T : V → V} {r : ℝ} {h f : ℂ → ℝ} {x : ℂ} {L D : ℂ →L[ℝ] ℝ} (hx : x ∈ side true) (hT : DifferentiableWithinAt ℝ T (tube true r) (x, h x))
    (hL : HasFDerivWithinAt h L (side true) x) (hD : HasFDerivWithinAt f D (side true) (T (x, h x)).1)
    (ev : ∀ᶠ y in 𝓝[side true] x, (y, h y) ∈ tube true r ∧ (T (y, h y)).1 ∈ side true ∧ (T (y, h y)).2 = f (T (y, h y)).1) (v : ℂ) :
    D (fderivWithin ℝ T (tube true r) (x, h x) (v, L v)).1 = (fderivWithin ℝ T (tube true r) (x, h x) (v, L v)).2 := by
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  let S := side true ∩ ball x δ
  have xS : x ∈ S := ⟨hx, mem_ball_self hδ⟩
  have uS : UniqueDiffWithinAt ℝ S x := (side_unique true).inter isOpen_ball x xS
  have d1 : HasFDerivWithinAt (fun y => (y, h y)) ((ContinuousLinearMap.id ℝ ℂ).prod L) S x := ((hasFDerivWithinAt_id x _).prodMk hL).mono inter_subset_left
  have d2 := HasFDerivWithinAt.comp x (g := T) (f := fun y => (y, h y)) hT.hasFDerivWithinAt d1 fun y hy => (sub ⟨hy.2, hy.1⟩).1
  have d3 := HasFDerivWithinAt.comp x (g := f) (f := fun y => (T (y, h y)).1) hD d2.fst fun y hy => (sub ⟨hy.2, hy.1⟩).2.1
  have d4 := d3.congr (f₁ := fun y => (T (y, h y)).2) (fun y hy => (sub ⟨hy.2, hy.1⟩).2.2) (sub ⟨mem_ball_self hδ, hx⟩).2.2
  exact (DFunLike.congr_fun (uS.eq d2.snd d4) v).symm

theorem near_id {A : V →L[ℝ] V} (hA : ‖A - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 8) {v : V} (hv : ‖v‖ ≤ 1) : ‖(A v).1 - v.1‖ ≤ 1 / 8 ∧ |(A v).2 - v.2| ≤ 1 / 8 := by
  have h : ‖A v - v‖ ≤ 1 / 8 := by
    have := (A - ContinuousLinearMap.id ℝ V).le_of_opNorm_le hA v
    exact this.trans (by linarith)
  exact ⟨(norm_fst_le (A v - v)).trans h, (norm_snd_le (A v - v)).trans h⟩

/-- From the graph in the chart to the height. -/
theorem edge_down {A : V →L[ℝ] V} {L D : ℂ →L[ℝ] ℝ} {k : ℝ} (hA : ‖A - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 8) (hk : A (1, 0) = k • ((1, 0) : V)) (hL : ‖L‖ ≤ 1 / 8)
    (rel : ∀ v, D (A (v, L v)).1 = (A (v, L v)).2) (hD : D 1 = 0) : L 1 = 0 := by
  have dec (z : ℂ) : D z = z.im * D Complex.I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, hD, smul_zero, zero_add, smul_eq_mul]
  have im_le (z : ℂ) := Complex.abs_im_le_norm z
  -- the tangential derivative
  have LI : |L Complex.I| ≤ 1 / 8 := by simpa using L.le_of_opNorm_le hL Complex.I
  obtain ⟨a1, a2⟩ := near_id hA (v := (Complex.I, L Complex.I)) (max_le (by simp) (by rw [Real.norm_eq_abs]; linarith))
  have DI : |D Complex.I| ≤ 1 / 2 := by
    have e := rel Complex.I
    rw [dec] at e
    have i1 := (im_le _).trans a1
    rw [Complex.sub_im, Complex.I_im] at i1
    have i2 : 7 / 8 ≤ |(A (Complex.I, L Complex.I)).1.im| := by rw [abs_of_nonneg] <;> linarith [(abs_le.mp i1).1]
    have i3 : |(A (Complex.I, L Complex.I)).2| ≤ 1 / 4 := by
      rw [abs_le] at a2 LI ⊢; constructor <;> linarith [a2.1, a2.2, LI.1, LI.2]
    rw [← e, abs_mul] at i3
    nlinarith [abs_nonneg (D Complex.I)]
  -- the vertical direction
  obtain ⟨b1, b2⟩ := near_id hA (v := ((0, 1) : V)) (by simp [Prod.norm_def])
  have e := rel 1
  have sp : ((1 : ℂ), L 1) = ((1, 0) : V) + L 1 • ((0, 1) : V) := by ext <;> simp
  rw [sp, map_add, map_smul, hk] at e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, hD, smul_zero, zero_add, smul_eq_mul, mul_zero] at e
  have c1 : |D (A (0, 1)).1| ≤ 1 / 16 := by
    rw [dec, abs_mul]
    have := (im_le _).trans b1
    rw [Complex.sub_im, Complex.zero_im, sub_zero] at this
    nlinarith [abs_nonneg (D Complex.I), abs_nonneg (A (0, 1)).1.im]
  have c2 : 0 < (A (0, 1)).2 - D (A (0, 1)).1 := by linarith [(abs_le.mp b2).1, (abs_le.mp c1).2]
  have : L 1 * ((A (0, 1)).2 - D (A (0, 1)).1) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right c2.ne'

/-- From the height to the graph in the chart. -/
theorem edge_up {A : V →L[ℝ] V} {L D : ℂ →L[ℝ] ℝ} {k : ℝ} (hA : ‖A - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 8) (hk : A (1, 0) = k • ((1, 0) : V))
    (rel : ∀ v, D (A (v, L v)).1 = (A (v, L v)).2) (hL : L 1 = 0) : D 1 = 0 := by
  have a := (near_id hA (v := ((1, 0) : V)) (by simp [Prod.norm_def])).1
  have e := rel 1
  rw [hL, hk] at e
  rw [hk] at a
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_zero] at e
  refine (mul_eq_zero.mp e).resolve_left fun h0 => ?_
  rw [h0] at a
  simp at a
  norm_num at a

/-- The properties of a chart near the edge that are used for the edge condition: it is close to the identity, preserves the edge and the half space and carries the conormal direction of the edge
to a multiple of itself. -/
structure EdgeMap (T : V → V) (r : ℝ) : Prop where
  diff : DifferentiableOn ℝ T (tube true r)
  deriv : ∀ y ∈ tube true r, ‖fderivWithin ℝ T (tube true r) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 8
  edge : ∀ y ∈ tube true r, y.1.re = 0 → (T y).1.re = 0
  back : ∀ y ∈ tube true r, (T y).1.re = 0 → y.1.re = 0
  con : ∀ y ∈ tube true r, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ T (tube true r) y (1, 0) = k • ((1, 0) : V)
  maps : MapsTo (fun y => (T y).1) (tube true r) (side true)

theorem EdgeMap.of_bounds {T : V → V} {r : ℝ} {M : ℕ → ℝ} (hT : TubeBounds true T r M) (hr : 0 < r) (hM : 0 ≤ M 2) (small : M 2 * r ≤ 1 / 8)
    (con : ∀ y ∈ tube true r, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ T (tube true r) y (1, 0) = k • ((1, 0) : V)) (mT : MapsTo (fun y => (T y).1) (tube true r) (side true)) : EdgeMap T r :=
  ⟨hT.smooth.differentiableOn (by simp), fun y hy => (tube_deriv hT hr hy).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le hM).trans small), hT.edge rfl,
    fun y hy => tube_edge_back hT hr hM small hy, con, mT⟩

/-- **The edge condition passes from the graph in the chart to the height.** -/
theorem flat_down {T : V → V} {r : ℝ} (hT : EdgeMap T r) {h f : ℂ → ℝ} {x : ℂ} {L : ℂ →L[ℝ] ℝ} (x0 : x.re = 0)
    (hL : HasFDerivWithinAt h L (side true) x) (nL : ‖L‖ ≤ 1 / 8) (hf : EdgeFlat f (T (x, h x)).1)
    (ev : ∀ᶠ y in 𝓝[side true] x, (y, h y) ∈ tube true r ∧ (T (y, h y)).1 ∈ side true ∧ (T (y, h y)).2 = f (T (y, h y)).1) : L 1 = 0 := by
  have hx : x ∈ side true := x0.ge
  obtain ⟨D, d1, d2⟩ := hf
  have hy := (ev.self_of_nhdsWithin hx).1
  obtain ⟨k, hk⟩ := hT.con _ hy x0
  exact edge_down (hT.deriv _ hy) hk nL (graph_chain hx (hT.diff _ hy) hL d1 ev) d2

/-- **The edge condition passes from the height to the graph in the chart.** -/
theorem flat_up {T : V → V} {r : ℝ} (hT : EdgeMap T r) {h f : ℂ → ℝ} {x : ℂ} (x0 : x.re = 0)
    (hh : EdgeFlat h x) (hf : DifferentiableWithinAt ℝ f (side true) (T (x, h x)).1)
    (ev : ∀ᶠ y in 𝓝[side true] x, (y, h y) ∈ tube true r ∧ (T (y, h y)).1 ∈ side true ∧ (T (y, h y)).2 = f (T (y, h y)).1) : EdgeFlat f (T (x, h x)).1 := by
  have hx : x ∈ side true := x0.ge
  obtain ⟨L, d1, d2⟩ := hh
  have hy := (ev.self_of_nhdsWithin hx).1
  obtain ⟨k, hk⟩ := hT.con _ hy x0
  exact ⟨_, hf.hasFDerivWithinAt, edge_up (hT.deriv _ hy) hk (graph_chain hx (hT.diff _ hy) d1 hf.hasFDerivWithinAt ev) d2⟩

/-- A field with the Robin condition divided by the length of the position has the Neumann condition. -/
theorem quotient_flat {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) {u : ℝ × ℝ → ℝ} {x : ℂ} (x0 : x.re = 0)
    (rob : HasDerivWithinAt (fun t => u (t, θ + x.im / c)) (c * u (Real.artanh c, θ + x.im / c)) (Ici (Real.artanh c)) (Real.artanh c))
    (hd : DifferentiableWithinAt ℝ (fun y => u (markPoint c θ y) / halfLength c θ y) (side true) x) : EdgeFlat (fun y => u (markPoint c θ y) / halfLength c θ y) x := by
  refine ⟨_, hd.hasFDerivWithinAt, ?_⟩
  let φ := θ + x.im / c
  let t₀ := Real.artanh c
  -- the length
  have n1 := (boundary_phase hc hc1 φ).1
  have ne : annulusPosition c t₀ φ ≠ 0 := norm_pos_iff.mp (by rw [n1]; exact one_pos)
  have p1 : HasDerivAt (fun t => annulusPosition c t φ) (c • annulusPosition c t₀ φ) t₀ := by
    rw [← annulusTimeVector_boundary c hc hc1 φ]; exact annulus_time_derivative c t₀ φ
  have p2 : HasDerivAt (fun t => ‖annulusPosition c t φ‖) c t₀ := by
    have h := p1.norm_sq.sqrt (by rw [n1]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, n1]; ring
  have q := rob.div p2.hasDerivWithinAt (by rw [n1]; exact one_ne_zero)
  -- the curve
  let γ : ℝ → ℂ := fun s => x + (s : ℂ)
  have g1 : HasDerivWithinAt γ 1 (Ici 0) 0 := (Complex.ofRealCLM.hasDerivAt.const_add x).hasDerivWithinAt
  have g0 : γ 0 = x := by simp [γ]
  have F1 : HasDerivWithinAt (fun s => u (markPoint c θ (γ s)) / halfLength c θ (γ s)) (fderivWithin ℝ (fun y => u (markPoint c θ y) / halfLength c θ y) (side true) x 1) (Ici 0) 0 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hd.hasFDerivWithinAt g1 (fun s (hs : 0 ≤ s) => by
      change 0 ≤ (x + (s : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re, x0, zero_add]; exact hs) g0.symm
  have l1 : HasDerivWithinAt (fun s : ℝ => t₀ + s / c) (1 / c) (Ici 0) 0 := (((hasDerivAt_id (0 : ℝ)).div_const c).const_add t₀).hasDerivWithinAt
  have F2 := HasDerivWithinAt.scomp_of_eq (0 : ℝ) (h := fun s : ℝ => t₀ + s / c) q l1 (fun s (hs : 0 ≤ s) => le_add_of_nonneg_right (div_nonneg hs hc.le)) (by simp [t₀])
  have eq (s : ℝ) : markPoint c θ (γ s) = (t₀ + s / c, φ) := by simp [markPoint, γ, x0, t₀, φ]
  have F3 : (fun s => u (markPoint c θ (γ s)) / halfLength c θ (γ s)) = (fun t => u (t, φ) / ‖annulusPosition c t φ‖) ∘ fun s : ℝ => t₀ + s / c := by
    funext s
    simp only [halfLength, eq]
    rfl
  rw [F3] at F1
  rw [(uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ F1 F2]
  have : c * u (t₀, φ) * ‖annulusPosition c t₀ φ‖ - u (t₀, φ) * c = 0 := by rw [n1]; ring
  simp only [t₀, φ] at this
  rw [this, zero_div, smul_zero]

/-- The length of the position has the derivative one in the conormal direction of the edge, where it equals one. -/
theorem length_edge {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) {x : ℂ} (x0 : x.re = 0) : halfLength c θ x = 1 ∧ ∃ E : ℂ →L[ℝ] ℝ, HasFDerivAt (halfLength c θ) E x ∧ E 1 = 1 := by
  let φ := θ + x.im / c
  let t₀ := Real.artanh c
  have n1 := (boundary_phase hc hc1 φ).1
  have ne : annulusPosition c t₀ φ ≠ 0 := norm_pos_iff.mp (by rw [n1]; exact one_pos)
  have em : (normalPhase c (markPoint c θ x)).1 = annulusPosition c t₀ φ := by rw [markPoint_edge c θ x0]; rfl
  have hd : DifferentiableAt ℝ (halfLength c θ) x :=
    ((markPhase_smooth hc hc1 θ x).fst.norm ℝ (by rw [em]; exact ne)).differentiableAt (by simp)
  refine ⟨by unfold halfLength; rw [em]; exact n1, _, hd.hasFDerivAt, ?_⟩
  have p1 : HasDerivAt (fun t => annulusPosition c t φ) (c • annulusPosition c t₀ φ) t₀ := by
    rw [← annulusTimeVector_boundary c hc hc1 φ]; exact annulus_time_derivative c t₀ φ
  have p2 : HasDerivAt (fun t => ‖annulusPosition c t φ‖) c t₀ := by
    have h := p1.norm_sq.sqrt (by rw [n1]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, n1]; ring
  have g1 : HasDerivAt (fun s : ℝ => x + (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt.const_add x
  have F1 : HasDerivAt (fun s : ℝ => halfLength c θ (x + (s : ℂ))) (fderiv ℝ (halfLength c θ) x 1) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt g1 (by simp)
  have l1 : HasDerivAt (fun s : ℝ => t₀ + s / c) (1 / c) 0 := ((hasDerivAt_id (0 : ℝ)).div_const c).const_add t₀
  have F2 := HasDerivAt.scomp_of_eq (0 : ℝ) (h := fun s : ℝ => t₀ + s / c) p2 l1 (by simp)
  have F3 : (fun s : ℝ => halfLength c θ (x + (s : ℂ))) = (fun t => ‖annulusPosition c t φ‖) ∘ fun s : ℝ => t₀ + s / c := by
    funext s
    have : markPoint c θ (x + (s : ℂ)) = (t₀ + s / c, φ) := by simp [markPoint, x0, t₀, φ]
    simp only [halfLength, this]
    rfl
  rw [F3] at F1
  rw [F1.unique F2, smul_eq_mul, one_div, inv_mul_cancel₀ hc.ne']

theorem unitRing_nhds {w : ℂ} (hw : w ∈ unitRing true) : 𝓝[unitRing true] w = 𝓝[side true] w := nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ring_open.mem_nhds hw.2))

theorem outerRing_nhds {w : ℂ} (hw : w ∈ outerRing true) : 𝓝[outerRing true] w = 𝓝[side true] w := nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (outerRing_open.mem_nhds hw.2))

theorem midRing_nhds {w : ℂ} (hw : w ∈ midRing true) : 𝓝[midRing true] w = 𝓝[side true] w :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds hw.2))

/-- **The edge condition for the height of the interpolated surface.** The surface is the graph of `χ a + (1 - χ) o` over the tangent plane; `a` satisfies the edge condition where `χ ≠ 0`, and the
outer sheet `o` has a height `F` over the catenoid that satisfies it. Then the height `H` of the interpolated surface over the catenoid satisfies the edge condition. -/
theorem height_edge {T : V → V} {r : ℝ} (hT : EdgeMap T r) {R : ℝ} (hR : 0 < R) (Rr : 5 * R ≤ r) (near' : ∀ y ∈ tube true r, ‖y‖ ≤ 11 / 5 * R → ‖T y - y‖ ≤ R / 10) {χ : ℂ → ℝ} (sχ : Differentiable ℝ χ) (nχ : ∀ w : ℂ, w.re = 0 → fderiv ℝ χ w 1 = 0)
    (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) (χ0 : ∀ w, 8 / 5 ≤ ‖w‖ → χ w = 0) {a o F H : ℂ → ℝ} {ξ : ℂ → ℂ} (da : DifferentiableOn ℝ a (unitRing true))
    (fa : ∀ w ∈ unitRing true, w.re = 0 → ‖w‖ < 8 / 5 → EdgeFlat a w) (dO : DifferentiableOn ℝ o (outerRing true))
    (ho : ∀ w ∈ outerRing true, (∃ x ∈ side true, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) ∧
      ∀ x ∈ side true, ‖x - R • w‖ ≤ R / 10 → (T (x, F x)).1 = R • w → (T (x, F x)).2 = o w)
    (fF : ∀ y : ℂ, y.re = 0 → 9 / 10 * R < ‖y‖ → ‖y‖ < 11 / 5 * R → EdgeFlat F y) (bF : ∀ y ∈ side true, 9 / 10 * R < ‖y‖ → ‖y‖ < 11 / 5 * R → |F y| ≤ R)
    (hH : ∀ p ∈ midRing true, p + ξ p ∈ unitRing true ∧ T (R • p, H p) = (R • (p + ξ p), χ (p + ξ p) * a (p + ξ p) + (1 - χ (p + ξ p)) * o (p + ξ p)))
    (dH : DifferentiableOn ℝ H (midRing true)) (bH : ∀ p ∈ midRing true, |H p| ≤ R) (bH' : ∀ p ∈ midRing true, ‖fderivWithin ℝ H (midRing true) p‖ ≤ R / 8)
    {p : ℂ} (hp : p ∈ midRing true) (p0 : p.re = 0) : EdgeFlat H p := by
  have scale (x : ℂ) : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have unscale (x : ℂ) : R⁻¹ • (R • x) = x := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have nR (x : ℂ) : ‖R • x‖ = R * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  have up {x : ℂ} (hx : x ∈ side true) : R • x ∈ side true := by
    change 0 ≤ (R • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg hR.le hx
  have re0 {x : ℂ} (h : (R • x).re = 0) : x.re = 0 := by
    rw [Complex.smul_re, smul_eq_mul] at h; exact (mul_eq_zero.mp h).resolve_left hR.ne'
  have mem {y : ℂ} {s : ℝ} (y0 : y ∈ side true) (y1 : ‖y‖ < 11 / 5 * R) (hs : |s| ≤ R) : ((y, s) : V) ∈ tube true r :=
    ⟨⟨y0, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt (by linarith) (by rw [Real.norm_eq_abs]; linarith))⟩
  -- the outer sheet
  have fo (w : ℂ) (hw : w ∈ outerRing true) (w0 : w.re = 0) : EdgeFlat o w := by
    obtain ⟨⟨x, x1, x2, x3⟩, -⟩ := ho w hw
    have w1 := hw.2.1
    have w2 := hw.2.2
    have nw := nR w
    have b1 : ‖x‖ < 21 / 10 * R := by have h := norm_sub_norm_le x (R • w); have h' := mul_lt_mul_of_pos_left w2 hR; linarith
    have b2 : R ≤ ‖x‖ := by have h := norm_sub_norm_le (R • w) x; rw [norm_sub_rev] at h; have h' := mul_lt_mul_of_pos_left w1 hR; linarith
    have m := mem x1 (by linarith) (bF x x1 (by linarith) (by linarith))
    have x0 : x.re = 0 := hT.back _ m (by rw [x3, Complex.smul_re, w0, smul_zero])
    have fl := fF x x0 (by linarith) (by linarith)
    obtain ⟨L, l1, -⟩ := id fl
    have near : ∀ᶠ y in 𝓝[side true] x, y ∈ side true ∧ ‖y‖ < 11 / 5 * R ∧ 9 / 10 * R < ‖y‖ :=
      (eventually_mem_nhdsWithin).and (((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
        (⟨by linarith, by linarith⟩ : ‖x‖ < 11 / 5 * R ∧ 9 / 10 * R < ‖x‖) |> mem_nhdsWithin_of_mem_nhds)
    have cont : ContinuousWithinAt (fun y => R⁻¹ • (T (y, F y)).1) (side true) x := by
      have c1 : Tendsto (fun y => ((y, F y) : V)) (𝓝[side true] x) (𝓝[tube true r] (x, F x)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(continuousWithinAt_id.prodMk l1.continuousWithinAt), near.mono fun y hy => mem hy.1 hy.2.1 (bF y hy.1 hy.2.2 hy.2.1)⟩
      have c2 : ContinuousWithinAt (fun y => T (y, F y)) (side true) x := (hT.diff.continuousOn _ m).tendsto.comp c1
      have c3 : ContinuousWithinAt (fun y => (T (y, F y)).1) (side true) x := c2.fst
      exact ContinuousWithinAt.const_smul c3 R⁻¹
    have cv : R⁻¹ • (T (x, F x)).1 = w := by rw [x3]; exact unscale w
    have ring : ∀ᶠ y in 𝓝[side true] x, R⁻¹ • (T (y, F y)).1 ∈ {w : ℂ | 11 / 10 < ‖w‖ ∧ ‖w‖ < 2} := cont.eventually_mem (by change _ ∈ 𝓝 (R⁻¹ • (T (x, F x)).1); rw [cv]; exact outerRing_open.mem_nhds hw.2)
    have down {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := by
      change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
    have do' : DifferentiableWithinAt ℝ (fun z => o (R⁻¹ • z)) (side true) (T (x, F x)).1 := by
      have d1 : DifferentiableWithinAt ℝ o (side true) (R⁻¹ • (T (x, F x)).1) := by
        rw [cv]; exact (dO w hw).mono_of_mem_nhdsWithin (by rw [← outerRing_nhds hw]; exact self_mem_nhdsWithin)
      exact DifferentiableWithinAt.comp _ (g := o) (f := fun z : ℂ => R⁻¹ • z) d1 ((differentiableWithinAt_id (𝕜 := ℝ)).const_smul R⁻¹ : DifferentiableWithinAt ℝ (fun z : ℂ => R⁻¹ • z) _ _) fun z hz => down hz
    have := flat_up hT (h := F) (f := fun z => o (R⁻¹ • z)) x0 fl do' (by
      filter_upwards [near, ring] with y hy hy'
      have my := mem hy.1 hy.2.1 (bF y hy.1 hy.2.2 hy.2.1)
      have sy : (T (y, F y)).1 ∈ side true := hT.maps my
      refine ⟨my, sy, ?_⟩
      have ny : ‖((y, F y) : V)‖ ≤ 11 / 5 * R := max_le hy.2.1.le ((bF y hy.1 hy.2.2 hy.2.1).trans (by linarith))
      refine (ho _ ⟨down sy, hy'⟩).2 y hy.1 ?_ (scale _).symm
      rw [scale, norm_sub_rev]
      exact (norm_fst_le (T (y, F y) - (y, F y))).trans (near' _ my ny))
    rw [x3] at this
    exact (EdgeFlat.scale hR.le this).congr (Eventually.of_forall fun w => by simp only [unscale]) hw.1
  -- the interpolation
  have fg (w : ℂ) (hw : w ∈ unitRing true) (w0 : w.re = 0) : EdgeFlat (fun w => χ w * a w + (1 - χ w) * o w) w := by
    rcases lt_or_ge ‖w‖ (6 / 5) with h | h
    · refine (fa w hw w0 (by linarith)).congr ?_ hw.1
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds h)] with y hy
      rw [χ1 y (le_of_lt hy)]; ring
    · have hw' : w ∈ outerRing true := ⟨hw.1, by linarith, hw.2.2⟩
      obtain ⟨D, d1, d2⟩ := fo w hw' w0
      have d3 : HasFDerivWithinAt χ (fderiv ℝ χ w) (side true) w := (sχ w).hasFDerivAt.hasFDerivWithinAt
      have d4 : DifferentiableWithinAt ℝ a (side true) w := (da w hw).mono_of_mem_nhdsWithin (by rw [← unitRing_nhds hw]; exact self_mem_nhdsWithin)
      refine ⟨_, (d3.mul d4.hasFDerivWithinAt).add ((d3.const_sub 1).mul d1), ?_⟩
      have z : χ w * fderivWithin ℝ a (side true) w 1 = 0 := by
        rcases lt_or_ge ‖w‖ (8 / 5) with h' | h'
        · obtain ⟨E, e1, e2⟩ := fa w hw w0 h'
          rw [e1.fderivWithin (side_unique true w hw.1), e2, mul_zero]
        · rw [χ0 w h', zero_mul]
      simp [nχ w w0, d2, z]
  -- the height
  have hd : DifferentiableWithinAt ℝ H (side true) p := (dH p hp).mono_of_mem_nhdsWithin (by rw [← midRing_nhds hp]; exact self_mem_nhdsWithin)
  have eD : fderivWithin ℝ H (side true) p = fderivWithin ℝ H (midRing true) p := by
    unfold midRing
    exact (fderivWithin_inter (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds hp.2)).symm
  have down {x : ℂ} (hx : x ∈ side true) : R⁻¹ • x ∈ side true := by
    change 0 ≤ (R⁻¹ • x).re; rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (by positivity) hx
  have hL : HasFDerivWithinAt (fun y => H (R⁻¹ • y)) ((fderivWithin ℝ H (side true) p).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) (side true) (R • p) := by
    refine HasFDerivWithinAt.comp _ (g := H) (f := fun y : ℂ => R⁻¹ • y) (t := side true) ?_ ((hasFDerivWithinAt_id (𝕜 := ℝ) (R • p) (side true)).const_smul R⁻¹ : HasFDerivWithinAt (fun y : ℂ => R⁻¹ • y) _ _ _) fun y hy => down hy
    rw [unscale]; exact hd.hasFDerivWithinAt
  obtain ⟨h1, h2⟩ := hH p hp
  have mp := mem (up hp.1) (by rw [nR]; have := hp.2.2; nlinarith) (bH p hp)
  have w0 : (p + ξ p).re = 0 := by
    have := hT.edge _ mp (by change (R • p).re = 0; rw [Complex.smul_re, p0, smul_zero])
    rw [h2] at this
    exact re0 this
  have key := flat_down hT (h := fun y => H (R⁻¹ • y)) (f := fun z => (fun w => χ w * a w + (1 - χ w) * o w) (R⁻¹ • z)) (x := R • p)
    (by rw [Complex.smul_re, p0, smul_zero]) hL (by
      rw [eD, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
      exact (bH' p hp).trans (by linarith)) (by
      simp only [unscale]
      rw [h2]
      refine EdgeFlat.scale (f := fun w => χ w * a w + (1 - χ w) * o w) (R := R⁻¹) (by positivity) ?_
      simp only [unscale]
      exact fg _ h1 w0) (by
      have c : ContinuousWithinAt (fun y : ℂ => R⁻¹ • y) (side true) (R • p) := (continuous_const_smul _).continuousWithinAt
      filter_upwards [eventually_mem_nhdsWithin, c.eventually_mem (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        (by rw [unscale]; exact hp.2 : R⁻¹ • R • p ∈ {w : ℂ | 13 / 20 < ‖w‖} ∩ {w | ‖w‖ < 37 / 20}))] with y y0 y1
      have my : R⁻¹ • y ∈ midRing true := ⟨down y0, y1⟩
      obtain ⟨e1, e2⟩ := hH _ my
      rw [scale] at e2
      have ny : ‖y‖ < 11 / 5 * R := by rw [← scale y, nR]; have := my.2.2; nlinarith
      refine ⟨mem y0 ny (bH _ my), ?_, ?_⟩
      · rw [e2]; exact up e1.1
      · simp only [e2, unscale])
  refine ⟨_, hd.hasFDerivWithinAt, ?_⟩
  change fderivWithin ℝ H (side true) p (R⁻¹ • (1 : ℂ)) = 0 at key
  rw [map_smul, smul_eq_mul] at key
  exact (mul_eq_zero.mp key).resolve_left (inv_ne_zero hR.ne')


end Steklov.Realization.Analytic.Collar
