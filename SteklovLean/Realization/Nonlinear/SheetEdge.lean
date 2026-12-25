module

public import SteklovLean.Realization.Analytic.StackingSheetChart
public import SteklovLean.Realization.Nonlinear.CutCorner

@[expose] public section

/-! **The heights on the sheets are `C²` up to the free boundary**: `sheetHeight_contDiffWithinAt`. At the points where the edge meets the boundary of an annulus of the height norm the two parts are glued in log-polar coordinates. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_26d08ec5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- A function with the `C^{2,α}` bound on a set is `C²` within the set, for every set. -/
theorem contDiffWithinAt_of_patch {α : ℝ≥0} (hα : 0 < (α : ℝ)) {D : Set Pl} {g : Pl → ℝ} {M : ℝ} (h : PatchC2Bound α D g M) {x : Pl} (hx : x ∈ D) : ContDiffWithinAt ℝ 2 g D x := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, -, hol⟩ := h
  have c (i : Fin 6) (hi : 3 ≤ i.val) : ContDiffWithinAt ℝ 0 (G i) D x := by
    refine contDiffWithinAt_zero hx |>.mpr ⟨D, self_mem_nhdsWithin, fun z hz => ?_⟩
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun w => M * dist w z ^ (α : ℝ)) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hol i hi w hw.1 z hz.1
    · have k : Tendsto (fun w : Pl => M * dist w z ^ (α : ℝ)) (𝓝 z) (𝓝 (M * dist z z ^ (α : ℝ))) := (((continuous_id.dist continuous_const).rpow_const fun _ => .inr hα.le).const_mul M |>.tendsto z)
      rw [dist_self, Real.zero_rpow hα.ne', mul_zero] at k
      exact k.mono_left nhdsWithin_le_nhds
  have dif {n : ℕ∞} {a b : Pl → ℝ} (ha : ContDiffWithinAt ℝ n a D x) (hb : ContDiffWithinAt ℝ n b D x) : ContDiffWithinAt ℝ n (fun z => realCoordinateDifferential (a z) (b z)) D x :=
    (ha.smul contDiffWithinAt_const).add (hb.smul contDiffWithinAt_const)
  have nx : D ∈ 𝓝[insert x D] x := by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin
  have one {a b e : Pl → ℝ} (ha : ContDiffWithinAt ℝ 0 a D x) (hb : ContDiffWithinAt ℝ 0 b D x) (he : ∀ z ∈ D, HasFDerivWithinAt e (realCoordinateDifferential (a z) (b z)) D z) : ContDiffWithinAt ℝ 1 e D x :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).mpr ⟨D, nx, by simp, _, he, dif (n := 0) ha hb⟩
  have two : ContDiffWithinAt ℝ 2 (G 0) D x :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 1) (by simp)).mpr ⟨D, nx, by simp, _, g1, dif (n := 1) (one (c 3 le_rfl) (c 4 (by decide)) g2) (one (c 4 (by decide)) (c 5 (by decide)) g3)⟩
  exact two.congr (fun z hz => (g0 z hz).symm) (g0 x hx).symm

/-- Polar coordinates around a point of the edge, with the circle of radius `ρ` at `x.1 = 0`. -/
def edgePolar (a θ ρ : ℝ) (x : Pl) : Pl := (a + ρ * Real.exp x.1 * Real.cos x.2, θ + ρ * Real.exp x.1 * Real.sin x.2)

theorem edgePolar_contDiff (a θ ρ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (edgePolar a θ ρ) := by unfold edgePolar; fun_prop

theorem edgePolar_eq {a θ ρ : ℝ} (hρ : 0 < ρ) (x : Pl) : edgePolar a θ ρ x = centrePolar a θ (-Real.log ρ - x.1, x.2) := by
  unfold edgePolar centrePolar
  rw [show -((-Real.log ρ - x.1, x.2) : Pl).1 = Real.log ρ + x.1 by change -(-Real.log ρ - x.1) = _; ring, Real.exp_add, Real.exp_log hρ]

/-- From the polar coordinates to the half plane, at the two points of the circle on the edge. -/
theorem contDiffWithinAt_of_edgePolar {a θ ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| = Real.pi / 2) {u : Pl → ℝ} (h : ContDiffWithinAt ℝ 2 (fun x => u (edgePolar a θ ρ x)) {x | |x.2| ≤ Real.pi / 2} (0, φ)) :
    ContDiffWithinAt ℝ 2 u {p | a ≤ p.1} (edgePolar a θ ρ (0, φ)) := by
  have pi := Real.pi_pos
  let ζ : Pl → ℂ := fun p => ((p.1 - a : ℝ) : ℂ) + ((p.2 - θ : ℝ) : ℂ) * Complex.I
  let Q : Pl → Pl := fun p => ((Complex.log (ζ p)).re - Real.log ρ, (Complex.log (ζ p)).im)
  have ζre (p) : (ζ p).re = p.1 - a := by simp [ζ]
  have ζim (p) : (ζ p).im = p.2 - θ := by simp [ζ]
  have sζ : ContDiff ℝ 2 ζ := (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul contDiff_const)
  set q := edgePolar a θ ρ (0, φ) with hq
  have cs : Real.cos φ = 0 := by
    rcases (abs_eq (by positivity)).mp hφ with e | e <;> rw [e] <;> simp
  have q1 : q.1 = a := by simp [hq, edgePolar, cs]
  have ζq : ζ q = (ρ : ℂ) * Complex.exp (φ * Complex.I) := by
    apply Complex.ext
    · rw [ζre, q1, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, cs]
    · rw [ζim, Complex.exp_mul_I]; simp [hq, edgePolar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have lq : Complex.log (ζ q) = Real.log ρ + φ * Complex.I := by
    rw [ζq, Complex.log_ofReal_mul hρ (Complex.exp_ne_zero _), Complex.log_exp] <;> simp <;> [skip; skip]
    · linarith [(abs_le.mp hφ.le).1]
    · linarith [(abs_le.mp hφ.le).2]
  have Qq : Q q = (0, φ) := by simp [Q, lq]
  have sl : ζ q ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (.inr ?_)
    rw [ζq, Complex.exp_mul_I]
    have : Real.sin φ ≠ 0 := by rcases (abs_eq (by positivity)).mp hφ with e | e <;> rw [e] <;> simp
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin, hρ.ne'] using this
  have sL : ContDiffAt ℝ 2 (fun p => Complex.log (ζ p)) q := ((Complex.contDiffAt_log (n := 2) sl).restrict_scalars ℝ).comp q sζ.contDiffAt
  have sQ : ContDiffAt ℝ 2 Q q := ((Complex.reCLM.contDiff.contDiffAt.comp q sL).sub contDiffAt_const).prodMk (Complex.imCLM.contDiff.contDiffAt.comp q sL)
  have back : ∀ᶠ p in 𝓝 q, edgePolar a θ ρ (Q p) = p := by
    filter_upwards [sζ.continuous.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds sl)] with p hp
    have e := Complex.exp_log (Complex.slitPlane_ne_zero hp)
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [Complex.exp_re, ζre] at e1
    rw [Complex.exp_im, ζim] at e2
    have k : ρ * Real.exp ((Complex.log (ζ p)).re - Real.log ρ) = Real.exp (Complex.log (ζ p)).re := by rw [Real.exp_sub, Real.exp_log hρ]; field_simp
    change (a + ρ * Real.exp ((Complex.log (ζ p)).re - Real.log ρ) * _, θ + ρ * Real.exp ((Complex.log (ζ p)).re - Real.log ρ) * _) = p
    rw [k, e1, e2]; exact Prod.ext (by simp) (by simp)
  have k := ContDiffWithinAt.comp (s := {p : Pl | a ≤ p.1}) (g := fun x => u (edgePolar a θ ρ x)) q (by rw [Qq]; exact h) sQ.contDiffWithinAt fun p (hp : a ≤ p.1) => by
    change |(Complex.log (ζ p)).im| ≤ _
    rw [Complex.log_im, Complex.abs_arg_le_pi_div_two_iff, ζre]; linarith
  refine k.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds back] with p hp
    exact (congrArg u hp).symm
  · exact (congrArg u back.self_of_nhds).symm

/-- A function which is `C²` within the inner half strip extends. -/
theorem strip_extension_inner {f : Pl → ℝ} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (hf : ContDiffWithinAt ℝ 2 f ({x | x.1 ≤ 0} ∩ {x | |x.2| ≤ Real.pi / 2}) (0, φ)) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x : Pl, x.1 ≤ 0 → |x.2| ≤ Real.pi / 2 → E x = f x := by
  let σ : Pl → Pl := fun x => (-x.1, x.2)
  have sσ : ContDiff ℝ 2 σ := by fun_prop
  have σ0 : σ (0, φ) = (0, φ) := by simp [σ]
  obtain ⟨E, sE, eE⟩ := strip_extension (f := fun x => f (σ x)) hφ (ContDiffWithinAt.comp (g := f) (0, φ) (by rw [σ0]; exact hf) sσ.contDiffAt.contDiffWithinAt (by
    rintro x ⟨h1, h2⟩
    exact ⟨by change -x.1 ≤ 0; linarith [show 0 ≤ x.1 from h1], h2⟩))
  refine ⟨fun x => E (σ x), ContDiffAt.comp (g := E) (0, φ) (by rw [σ0]; exact sE) sσ.contDiffAt, fun x h1 h2 => ?_⟩
  refine (eE (σ x) ⟨by change 0 ≤ -x.1; linarith, h2⟩).trans ?_
  simp [σ]

/-- **A height on a sheet with half centres only is `C²` on the closed sheet outside the closed holes.** -/
theorem sheetHeight_contDiffWithinAt (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (noFull : IsEmpty (Fin H.T.γ)) (hκ : ∀ j, H.T.κ j ≤ 1) (hSκ : ∀ j, sheetHole H.R H.T.tF j < H.T.κ j)
    (dis : ∀ i j, i ≠ j → ∀ p, holeDist (sheetTau H.T.tF i) (mixAngle H.T.θF H.T.θH i) p ≤ H.T.κ i → H.T.κ j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) p) (big : H.a < filledDoublingT H.T.d + 12) (v : H.Space) {q : Pl} (hq : H.T.outside H.R q) :
    ContDiffWithinAt ℝ 2 (H.toFun v) {p | H.a ≤ p.1} q := by
  have hu := H.isHeight v
  have hb := H.bound_of_lt (lt_add_one ‖v‖)
  have hole := H.hole_pos
  generalize H.toFun v = u at hu hb ⊢
  obtain ⟨q1, q2⟩ := hq
  rcases (show H.a ≤ q.1 from q1).lt_or_eq with lt | eq
  · exact ((hu.regular q ⟨q1, q2⟩).interior lt).contDiffWithinAt
  have cd (j) : ContinuousAt (holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j)) q := (continuous_holeDist _ _).continuousAt
  have top : ∀ᶠ p : Pl in 𝓝 q, p.1 ≤ filledDoublingT H.T.d + 12 := (continuous_fst.continuousAt.eventually (gt_mem_nhds (show q.1 < _ by rw [← eq]; exact big))).mono fun p hp => le_of_lt hp
  by_cases near : ∃ j, holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q ≤ H.T.κ j
  swap
  · push Not at near
    refine (contDiffWithinAt_of_patch hα hb.2.1 ⟨q1, top.self_of_nhds, fun j => (near j).le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds top, nhdsWithin_le_nhds (eventually_all.mpr fun j => (cd j).eventually (lt_mem_nhds (near j)))] with p h1 h2 h3 using ⟨h1, h2, fun j => (h3 j).le⟩
  obtain ⟨j, hj⟩ := near
  have ej : sheetTau H.T.tF j = H.a := by
    rcases j with j | j
    · exact noFull.elim j
    · rfl
  obtain ⟨n, -, hn⟩ := exists_centre_image (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q
  set c := mixAngle H.T.θF H.T.θH j with hc
  set θ := c + n * (2 * Real.pi) with hθ
  set ρ := holeDist (sheetTau H.T.tF j) c q with hρd
  have hρ : 0 < ρ := (hole j).trans (q2 j)
  have ρ1 : ρ ≤ 1 := hj.trans (hκ j)
  rw [ej, ← eq, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs] at hn
  -- the angle
  obtain ⟨φ, hφ, eq'⟩ : ∃ φ : ℝ, |φ| = Real.pi / 2 ∧ edgePolar H.a θ ρ (0, φ) = q := by
    have pi := Real.pi_pos
    rcases abs_cases (q.2 - θ) with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine ⟨Real.pi / 2, abs_of_pos (by positivity), Prod.ext (by simp [edgePolar, eq]) ?_⟩
      simp only [edgePolar, Real.exp_zero, Real.sin_pi_div_two, mul_one]; linarith
    · refine ⟨-(Real.pi / 2), by rw [abs_neg, abs_of_pos (by positivity)], Prod.ext (by simp [edgePolar, eq]) ?_⟩
      simp only [edgePolar, Real.exp_zero, Real.sin_neg, Real.sin_pi_div_two, mul_one]; linarith
  have per (p : Pl) : u (p.1, p.2 + n * (2 * Real.pi)) = u p := by
    have k : Function.Periodic (fun t => u (p.1, t)) (2 * Real.pi) := fun t => hu.periodic p.1 t
    exact k.int_mul n p.2
  let w : Pl → ℝ := fun x => u (edgePolar H.a θ ρ x)
  have ew (x : Pl) : w x = u (centrePolar (sheetTau H.T.tF j) c (-Real.log ρ - x.1, x.2)) := by
    rw [← per, ej]
    change u (edgePolar H.a θ ρ x) = _
    rw [edgePolar_eq hρ]
    congr 1
    exact Prod.ext rfl (by simp only [centrePolar, hθ]; ring)
  have distP (x : Pl) (hx : ρ * Real.exp x.1 < Real.pi) : holeDist (sheetTau H.T.tF j) c (edgePolar H.a θ ρ x) = ρ * Real.exp x.1 := by
    have r0 : 0 ≤ ρ * Real.exp x.1 := mul_nonneg hρ.le (Real.exp_pos _).le
    have e1 : (edgePolar H.a θ ρ x).1 - sheetTau H.T.tF j = ρ * Real.exp x.1 * Real.cos x.2 := by rw [ej]; simp [edgePolar]
    have e2 : (edgePolar H.a θ ρ x).2 - c = ρ * Real.exp x.1 * Real.sin x.2 + 2 * Real.pi * n := by simp only [edgePolar, hθ]; ring
    have b : |ρ * Real.exp x.1 * Real.sin x.2| < Real.pi := by
      rw [abs_mul, abs_of_nonneg r0]
      exact (mul_le_of_le_one_right r0 (Real.abs_sin_le_one _)).trans_lt hx
    have k := holeDist_of_abs_lt (a := 0) (c := 0) (p := (ρ * Real.exp x.1 * Real.cos x.2, ρ * Real.exp x.1 * Real.sin x.2)) (by simpa using b)
    unfold holeDist at k ⊢
    rw [e1, e2, wrap_add_int]
    simp only [sub_zero] at k
    rw [k, polar_radius r0]
  have posP (x : Pl) (hx : |x.2| ≤ Real.pi / 2) : H.a ≤ (edgePolar H.a θ ρ x).1 :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hρ.le (Real.exp_pos _).le) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hx).1 (abs_le.mp hx).2))
  have hφ' := hφ.le
  -- the inner patch
  let m : Pl → Pl := fun x => (-Real.log ρ - x.1, x.2)
  have sm : ContDiff ℝ 2 m := by fun_prop
  have expm (x : Pl) : Real.exp (-(m x).1) = ρ * Real.exp x.1 := by
    rw [show -(m x).1 = Real.log ρ + x.1 by change -(-Real.log ρ - x.1) = _; ring, Real.exp_add, Real.exp_log hρ]
  have large : ∀ᶠ x : Pl in 𝓝 (0, φ), sheetHole H.R H.T.tF j < ρ * Real.exp x.1 := (by fun_prop : ContinuousAt (fun x : Pl => ρ * Real.exp x.1) (0, φ)).eventually (lt_mem_nhds (by simpa using q2 j))
  have mk {x : Pl} (h1 : |x.2| ≤ Real.pi / 2) (h2 : sheetHole H.R H.T.tF j ≤ ρ * Real.exp x.1) (h3 : ρ * Real.exp x.1 ≤ H.T.κ j) :
      m x ∈ {z : Pl | H.a ≤ (centrePolar (sheetTau H.T.tF j) c z).1 ∧ sheetHole H.R H.T.tF j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ H.T.κ j} := by
    refine ⟨?_, by rw [expm]; exact h2, by rw [expm]; exact h3⟩
    have k := posP x h1
    rw [edgePolar_eq hρ] at k
    rw [ej]; exact k
  have m0 : m (0, φ) ∈ {z : Pl | H.a ≤ (centrePolar (sheetTau H.T.tF j) c z).1 ∧ sheetHole H.R H.T.tF j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ H.T.κ j} := mk hφ' (by simpa using (q2 j).le) (by simpa using hj)
  have inner := contDiffWithinAt_of_patch hα (hb.1 j) m0
  have pull {A : Set Pl} (hA : ∀ᶠ x in 𝓝[A] ((0, φ) : Pl), |x.2| ≤ Real.pi / 2 ∧ ρ * Real.exp x.1 ≤ H.T.κ j) : ContDiffWithinAt ℝ 2 w A (0, φ) := by
    have k := ContDiffWithinAt.comp (g := fun z => u (centrePolar (sheetTau H.T.tF j) c z)) (0, φ) inner (sm.contDiffAt.contDiffWithinAt (s := m ⁻¹' {z : Pl | H.a ≤ (centrePolar (sheetTau H.T.tF j) c z).1 ∧ sheetHole H.R H.T.tF j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ H.T.κ j})) fun x hx => hx
    refine (k.congr (fun x _ => ew x) (ew _)).mono_of_mem_nhdsWithin ?_
    filter_upwards [hA, nhdsWithin_le_nhds large] with x h1 h2 using mk h1.1 h2.le h1.2
  rw [← eq']
  refine contDiffWithinAt_of_edgePolar hρ hφ (u := u) ?_
  rcases hj.lt_or_eq with hlt | heq
  · refine pull ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun x : Pl => ρ * Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (show ρ * Real.exp ((0, φ) : Pl).1 < H.T.κ j by simpa using hlt)))] with x h1 h2 using ⟨h1, h2.le⟩
  -- on the circle of radius `κ j`
  have hpi := Real.pi_pos
  have other : ∀ i, i ≠ j → H.T.κ i < holeDist (sheetTau H.T.tF i) (mixAngle H.T.θF H.T.θH i) q := fun i hi => dis j i hi.symm q hj
  have sP : ContDiff ℝ 2 (edgePolar H.a θ ρ) := edgePolar_contDiff _ _ _
  obtain ⟨F, sF, eF⟩ := strip_extension_inner hφ' (f := w) (pull (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨hx.2, by rw [← heq]; exact mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.mpr hx.1)⟩))
  obtain ⟨E, sE, eE⟩ := strip_extension hφ' (f := w) (by
    have at' : edgePolar H.a θ ρ (0, φ) ∈ {p : Pl | H.a ≤ p.1 ∧ p.1 ≤ filledDoublingT H.T.d + 12 ∧ ∀ j, H.T.κ j ≤ holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) p} := by
      rw [eq']
      refine ⟨q1, top.self_of_nhds, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; exact heq.symm.le
      · exact (other i hi).le
    refine (ContDiffWithinAt.comp (g := u) (0, φ) (contDiffWithinAt_of_patch hα hb.2.1 at') sP.contDiffAt.contDiffWithinAt fun x hx => hx).mono_of_mem_nhdsWithin ?_
    have cP : Tendsto (edgePolar H.a θ ρ) (𝓝 (0, φ)) (𝓝 q) := by rw [← eq']; exact sP.continuous.tendsto _
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (cP.eventually top), nhdsWithin_le_nhds (cP.eventually (eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hi : i ≠ j => (cd i).eventually (lt_mem_nhds (other i hi)))),
      nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun x : Pl => ρ * Real.exp x.1) (0, φ)).eventually (gt_mem_nhds (show ρ * Real.exp ((0, φ) : Pl).1 < Real.pi by simp; linarith [Real.pi_gt_three])))] with x h1 h2 h3 h4
    refine ⟨posP x h1.2, h2, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      change _ ≤ holeDist _ c _
      rw [distP x h4, ← heq]
      exact le_mul_of_one_le_right hρ.le (Real.one_le_exp h1.1)
    · exact (h3 i hi).le)
  refine contDiffWithinAt_cut_end hφ' sF sE (Eventually.of_forall fun x h1 h2 => (eF x h2 h1).symm) (Eventually.of_forall fun x h1 h2 => (eE x ⟨h2, h1⟩).symm) fun ψ hψ => ?_
  have k0 : ρ * Real.exp ((0, ψ) : Pl).1 = ρ := by simp
  have dj := distP (0, ψ) (by rw [k0]; linarith [Real.pi_gt_three])
  rw [k0] at dj
  have a1 : H.a < (edgePolar H.a θ ρ (0, ψ)).1 := by
    refine lt_add_of_pos_right _ ?_
    rw [k0]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ))
  have o1 : H.T.outside H.R (edgePolar H.a θ ρ (0, ψ)) := by
    refine ⟨a1.le, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      change _ < holeDist _ c _
      rw [dj]; exact q2 _
    · exact (hSκ i).trans (dis j i (Ne.symm hi) _ (by change holeDist _ c _ ≤ _; rw [dj]; exact hj))
  exact ContDiffAt.comp (g := u) (0, ψ) ((hu.regular _ o1).interior a1) sP.contDiffAt


end Steklov.Realization.Nonlinear
