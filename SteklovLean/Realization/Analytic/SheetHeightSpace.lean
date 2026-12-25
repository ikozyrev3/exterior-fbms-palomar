module

public import SteklovLean.Realization.Analytic.BoundNorm
public import SteklovLean.Realization.Analytic.ReferenceGluing
public import SteklovLean.Realization.Analytic.SheetMiddleLaplacian

@[expose] public section

/-! **The space of heights on a reference sheet with holes**: the functions on the closed sheet outside the open holes that are periodic,
regular outside the closed holes, satisfy the Neumann condition on the flat side and have finite height norm. They are extended by zero, so
that the norm separates. This is the sheet factor of the height space of def:broken. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_c1aa908a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `RegularAt` depends only on the values for `t ≥ a`. -/
theorem RegularAt.congr_right {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : a ≤ p.1) (h : RegularAt a u p)
    (he : ∀ᶠ q in 𝓝 p, a ≤ q.1 → v q = u q) : RegularAt a v p ∧ radialD a v p = radialD a u p := by
  have line_t (q : ℝ × ℝ) : Tendsto (fun t : ℝ => (t, q.2)) (𝓝 q.1) (𝓝 q) := (Continuous.prodMk continuous_id continuous_const).tendsto q.1
  have line_θ (q : ℝ × ℝ) : Tendsto (fun t : ℝ => (q.1, t)) (𝓝 q.2) (𝓝 q) := (Continuous.prodMk continuous_const continuous_id).tendsto q.2
  have ht {q : ℝ × ℝ} (hq : ∀ᶠ y in 𝓝 q, a ≤ y.1 → v y = u y) : (fun t => v (t, q.2)) =ᶠ[𝓝[Ici a] q.1] fun t => u (t, q.2) := by
    filter_upwards [nhdsWithin_le_nhds ((line_t q).eventually hq), self_mem_nhdsWithin] with t h1 h2 using h1 h2
  have hθ {q : ℝ × ℝ} (hqa : a ≤ q.1) (hq : ∀ᶠ y in 𝓝 q, a ≤ y.1 → v y = u y) : (fun θ => v (q.1, θ)) =ᶠ[𝓝 q.2] fun θ => u (q.1, θ) :=
    ((line_θ q).eventually hq).mono fun θ h1 => h1 hqa
  have hr {q : ℝ × ℝ} (hqa : a ≤ q.1) (hq : ∀ᶠ y in 𝓝 q, a ≤ y.1 → v y = u y) : radialD a v q = radialD a u q :=
    (ht hq).derivWithin_eq (hq.self_of_nhds hqa)
  have hev : ∀ᶠ q in 𝓝[{q : ℝ × ℝ | a ≤ q.1}] p, ∀ᶠ y in 𝓝 q, a ≤ y.1 → v y = u y := nhdsWithin_le_nhds he.eventually_nhds
  have h0 : v =ᶠ[𝓝[{q : ℝ × ℝ | a ≤ q.1}] p] u := by
    filter_upwards [hev, self_mem_nhdsWithin] with q h1 h2 using h1.self_of_nhds h2
  have h1 : radialD a v =ᶠ[𝓝[{q : ℝ × ℝ | a ≤ q.1}] p] radialD a u := by
    filter_upwards [hev, self_mem_nhdsWithin] with q h1 h2 using hr h2 h1
  have h2 : angularD v =ᶠ[𝓝[{q : ℝ × ℝ | a ≤ q.1}] p] angularD u := by
    filter_upwards [hev, self_mem_nhdsWithin] with q h1 h2 using (hθ h2 h1).deriv_eq
  refine ⟨⟨h.value.congr_of_eventuallyEq h0 (he.self_of_nhds hp), h.radial.congr_of_eventuallyEq h1 (hr hp he),
    h.angular.congr_of_eventuallyEq h2 (hθ hp he).deriv_eq, fun hpa => ?_, ?_⟩, hr hp he⟩
  · refine (h.interior hpa).congr_of_eventuallyEq ?_
    filter_upwards [he, continuousAt_fst.eventually (lt_mem_nhds hpa)] with q h1 h2 using h1 h2.le
  · filter_upwards [h.lines, hev, self_mem_nhdsWithin] with q h1 h2 h3
    exact ⟨h1.1.congr_of_eventuallyEq (ht h2) (h2.self_of_nhds h3), h1.2.congr_of_eventuallyEq (hθ h3 h2)⟩

theorem regularAt_zero {a : ℝ} {p : ℝ × ℝ} (hp : a ≤ p.1) : RegularAt a (fun _ => 0) p := regularAt_of_contDiffAt' hp contDiffAt_const

/-- The points of the closed sheet outside the open holes. -/
def closedSheet {ι : Type*} (a : ℝ) (τ c Sh : ι → ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ ∀ j, Sh j ≤ holeDist (τ j) (c j) p}

/-- **The height norm bounds the values** on the closed sheet. -/
theorem SheetHeightBound.value_le {ι : Type*} {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} {M : ℝ}
    (h : SheetHeightBound α δ a τ c Sh κ S u M) (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (hSh : ∀ j, 0 < Sh j) {p : ℝ × ℝ}
    (hp : p ∈ closedSheet a τ c Sh) : |u p| ≤ (1 + Real.exp (-δ * p.1)) * M := by
  have hE := Real.exp_pos (-δ * p.1)
  have patch {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : PatchC2Bound α D g M) {z : ℝ × ℝ} (hz : z ∈ D) : |g z| ≤ M := by
    obtain ⟨G, hG, h1, -⟩ := hg
    rw [← hG.1 z hz]
    exact h1 z hz 0
  have fin {x : ℝ} (hx : |x| ≤ M) : |x| ≤ (1 + Real.exp (-δ * p.1)) * M := by nlinarith [(abs_nonneg x).trans hx]
  by_cases hj : ∃ j, holeDist (τ j) (c j) p ≤ κ j
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨n, -, hn⟩ := exists_centre_image (τ j) (c j) p
    set w : ℝ × ℝ := (p.1 - τ j, p.2 - (c j + n * (2 * Real.pi))) with hw
    have hpos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := by
      change 0 < √((p.1 - τ j) ^ 2 + (p.2 - (c j + n * (2 * Real.pi))) ^ 2)
      rw [← hn]
      exact (hSh j).trans_le (hp.2 j)
    have h1 := centrePolar_logPolar (τ j) (c j) hpos
    have h2 : Real.exp (-(logPolar w).1) = holeDist (τ j) (c j) p := by rw [exp_logPolar hpos, hn]
    have h3 : u (centrePolar (τ j) (c j) (logPolar w)) = u p := by
      have hq : Function.Periodic (fun θ => u (p.1, θ)) (2 * Real.pi) := fun θ => hper p.1 θ
      have h4 := hq.int_mul n (c j + w.2)
      rw [h1, show τ j + w.1 = p.1 by simp [hw]]
      refine h4.symm.trans (congrArg (fun θ => u (p.1, θ)) ?_)
      simp only [hw]
      ring
    have h5 := patch (h.1 j) (z := logPolar w) ⟨by rw [h1]; simpa [hw] using hp.1, by rw [h2]; exact hp.2 j, by rw [h2]; exact hj⟩
    rw [h3] at h5
    exact fin h5
  · push Not at hj
    rcases le_total p.1 S with hS | hS
    · exact fin (patch h.2.1 ⟨hp.1, hS, fun j => (hj j).le⟩)
    · obtain ⟨l, w, hl, hw, hbw⟩ := h.2.2
      rw [hw p hS]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hE]
      linarith [mul_le_mul_of_nonneg_left (patch hbw hS) hE.le]

/-- The height norm depends only on the values on the closed sheet. -/
theorem SheetHeightBound.congr_closed {ι : Type*} {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ : ι → ℝ} {u v : ℝ × ℝ → ℝ} {M : ℝ}
    (h : SheetHeightBound α δ a τ c Sh κ S u M) (hSκ : ∀ j, Sh j < κ j) (hκ : ∀ j, κ j < Real.pi)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p)
    (htop : ∀ j, τ j + κ j < S) (ha : a ≤ S) (he : ∀ p ∈ closedSheet a τ c Sh, v p = u p) : SheetHeightBound α δ a τ c Sh κ S v M := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  refine ⟨fun j => (h1 j).congr fun z hz => (he _ ⟨hz.1, fun i => ?_⟩).symm,
    h2.congr fun p hp => (he p ⟨hp.1, fun j => (hSκ j).le.trans (hp.2.2 j)⟩).symm, l, w, h3, fun p hp => ?_, h5⟩
  · have hE := Real.exp_pos (-z.1)
    have e : holeDist (τ j) (c j) (centrePolar (τ j) (c j) z) = Real.exp (-z.1) := by
      have e1 : (centrePolar (τ j) (c j) z).1 - τ j = Real.exp (-z.1) * Real.cos z.2 := by simp [centrePolar]
      have e2 : (centrePolar (τ j) (c j) z).2 - c j = Real.exp (-z.1) * Real.sin z.2 := by simp [centrePolar]
      rw [holeDist_of_abs_lt, e1, e2, polar_radius hE.le]
      rw [e2, abs_mul, abs_of_pos hE]
      exact (mul_le_of_le_one_right hE.le (Real.abs_sin_le_one _)).trans_lt (hz.2.2.trans_lt (hκ j))
    by_cases hij : j = i
    · subst hij
      rw [e]
      exact hz.2.1
    · exact (hSκ i).le.trans (hdis j i hij _ (by rw [e]; exact hz.2.2)).le
  · rw [he p ⟨ha.trans hp, fun j => ?_⟩, h4 p hp]
    have := (le_abs_self _).trans (height_le_holeDist (τ j) (c j) p)
    linarith [htop j, hSκ j]

/-- A reference sheet with the parameters of its height norm. -/
structure SheetHeightData where
  T : ReferenceSheet
  R : ℝ
  pos : 0 < R
  α : ℝ≥0
  δ : ℝ

namespace SheetHeightData
variable (H : SheetHeightData)

abbrev a : ℝ := filledDoublingA H.T.d
/-- The closed sheet outside the open holes. -/
def closed : Set (ℝ × ℝ) := closedSheet H.a (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF)
/-- `‖u‖ ≤ M`. -/
def Bound (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  SheetHeightBound H.α H.δ H.a (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ (filledDoublingT H.T.d + 12) u M

theorem hole_pos (j : Fin H.T.γ ⊕ Fin H.T.β) : 0 < sheetHole H.R H.T.tF j :=
  div_pos H.pos (filledDoublingScale_pos_all H.T.pole.le H.T.le_half _)

/-- The conditions on a height apart from the norm. -/
structure IsHeight (u : ℝ × ℝ → ℝ) : Prop where
  off : ∀ p, p ∉ H.closed → u p = 0
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  regular : ∀ p, H.T.outside H.R p → RegularAt H.a u p
  neumann : ∀ θ, H.T.outside H.R (H.a, θ) → radialD H.a u (H.a, θ) = 0

variable {H} in
theorem IsHeight.combination {u v : ℝ × ℝ → ℝ} (hu : H.IsHeight u) (hv : H.IsHeight v) (k : ℝ) : H.IsHeight fun p => k * u p + v p := by
  refine ⟨fun p hp => by rw [hu.off p hp, hv.off p hp]; ring, fun t θ => by rw [hu.periodic, hv.periodic],
    fun p hp => (hu.regular p hp).combination hp.1 k (hv.regular p hp), fun θ hp => ?_⟩
  have h1 := (hu.regular _ hp).lines.self_of_nhdsWithin (show H.a ≤ H.a from le_rfl)
  have h2 := (hv.regular _ hp).lines.self_of_nhdsWithin (show H.a ≤ H.a from le_rfl)
  rw [radialD_combination (q := (H.a, θ)) le_rfl k h1.1 h2.1, hu.neumann θ hp, hv.neumann θ hp]
  ring

theorem isHeight_zero : H.IsHeight fun _ => 0 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ hp => regularAt_zero hp.1, fun θ _ => by simp [radialD]⟩

/-- Heights of finite norm. -/
def submodule : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {u | H.IsHeight u ∧ ∃ M, 0 ≤ M ∧ H.Bound u M}
  zero_mem' := ⟨H.isHeight_zero, 0, le_rfl, sheetHeightBound_zero⟩
  add_mem' := by
    rintro u v ⟨h, M, hM, hb⟩ ⟨h', M', hM', hb'⟩
    refine ⟨?_, M + M', add_nonneg hM hM', hb.add hb'⟩
    have := h.combination h' 1
    simp only [one_mul] at this
    exact this
  smul_mem' := by
    rintro k u ⟨h, M, hM, hb⟩
    refine ⟨?_, |k| * M, mul_nonneg (abs_nonneg k) hM, hb.smul k⟩
    have := h.combination H.isHeight_zero k
    simp only [add_zero] at this
    exact this

/-- **The height space of a sheet with holes.** -/
def Space : Type := H.submodule
instance : AddCommGroup H.Space := inferInstanceAs (AddCommGroup H.submodule)
instance : Module ℝ H.Space := inferInstanceAs (Module ℝ H.submodule)

/-- The height as a function. -/
def toFun : H.Space →ₗ[ℝ] (ℝ × ℝ → ℝ) := H.submodule.subtype
theorem toFun_injective : Function.Injective H.toFun := Subtype.val_injective
theorem isHeight (u : H.Space) : H.IsHeight (H.toFun u) := u.2.1
/-- A height of finite norm as an element of the space. -/
def ofFun (u : ℝ × ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : H.IsHeight u) (hb : H.Bound u M) : H.Space := ⟨u, h, M, hM, hb⟩
@[simp] theorem toFun_ofFun (u : ℝ × ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : H.IsHeight u) (hb : H.Bound u M) : H.toFun (H.ofFun u hM h hb) = u := rfl

theorem isNormBound : IsNormBound (fun (u : H.Space) M => H.Bound (H.toFun u) M) where
  finite u := u.2.2
  mono h hM := SheetHeightBound.mono h hM
  add h h' := by rw [map_add]; exact SheetHeightBound.add h h'
  smul k _ _ h := by rw [map_smul]; exact SheetHeightBound.smul h k
  separating {u} h := by
    refine H.toFun_injective (funext fun p => ?_)
    rw [map_zero, Pi.zero_apply]
    by_cases hp : p ∈ H.closed
    · have hE : 0 < 1 + Real.exp (-H.δ * p.1) := by positivity
      refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
      have := (h (ε / (1 + Real.exp (-H.δ * p.1))) (by positivity)).value_le (H.isHeight u).periodic H.hole_pos hp
      rwa [mul_div_cancel₀ _ hE.ne', ← zero_add ε] at this
    · exact (H.isHeight u).off p hp

instance : Norm H.Space := ⟨boundNorm fun (u : H.Space) M => H.Bound (H.toFun u) M⟩
instance : NormedAddCommGroup H.Space := NormedAddCommGroup.ofCore (𝕜 := ℝ) (H.isNormBound.core fun _ => rfl)
instance : NormedSpace ℝ H.Space := NormedSpace.ofCore (H.isNormBound.core fun _ => rfl)

theorem norm_le {u : H.Space} {M : ℝ} (hM : 0 ≤ M) (h : H.Bound (H.toFun u) M) : ‖u‖ ≤ M :=
  IsNormBound.norm_le (B := fun (u : H.Space) M => H.Bound (H.toFun u) M) hM h
theorem bound_of_lt {u : H.Space} {M : ℝ} (h : ‖u‖ < M) : H.Bound (H.toFun u) M := H.isNormBound.bound_of_lt h

/-- The open sheet lies in the closed one, and near its points the two agree for `t ≥ a`. -/
theorem eventually_closed {p : ℝ × ℝ} (hp : H.T.outside H.R p) : ∀ᶠ q in 𝓝 p, H.a ≤ q.1 → q ∈ H.closed := by
  have h : ∀ᶠ q in 𝓝 p, ∀ j, sheetHole H.R H.T.tF j < holeDist (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) q :=
    eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (hp.2 j))
  exact h.mono fun q hq ha => ⟨ha, fun j => (hq j).le⟩

/-- **Normalization**: a function with the properties of a height becomes a height when it is replaced by zero off the closed sheet. -/
theorem isHeight_indicator {u : ℝ × ℝ → ℝ} (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (hreg : ∀ p, H.T.outside H.R p → RegularAt H.a u p)
    (hN : ∀ θ, H.T.outside H.R (H.a, θ) → radialD H.a u (H.a, θ) = 0) : H.IsHeight (H.closed.indicator u) := by
  classical
  have hev {p : ℝ × ℝ} (hp : H.T.outside H.R p) : ∀ᶠ q in 𝓝 p, H.a ≤ q.1 → H.closed.indicator u q = u q :=
    (H.eventually_closed hp).mono fun q hq ha => indicator_of_mem (hq ha) u
  refine ⟨fun p hp => indicator_of_notMem hp u, fun t θ => ?_, fun p hp => ((hreg p hp).congr_right hp.1 (hev hp)).1,
    fun θ hp => ((hreg _ hp).congr_right hp.1 (hev hp)).2.trans (hN θ hp)⟩
  have h1 : (t, θ + 2 * Real.pi) ∈ H.closed ↔ (t, θ) ∈ H.closed := by
    have h2 (j) := holeDist_shift (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) t θ 1
    simp only [Int.cast_one, one_mul] at h2
    simp only [closed, closedSheet, mem_ofPred_eq, h2]
  rw [indicator_apply, indicator_apply, hper]
  simp only [h1]
end SheetHeightData


end Steklov.Realization.Analytic
