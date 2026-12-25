module

public import SteklovLean.Realization.Analytic.AnnulusLaplacian
public import SteklovLean.Realization.Analytic.SheetCutGreen
public import SteklovLean.Realization.Analytic.SheetZeroTraces

@[expose] public section

/-! Second derivatives of a height on the middle part of the sheet, away from the centres, and on the end. On the middle part the patch jet
gives the derivatives of `u` up to the circles `|·| = κ_j`; on the end `u = l + e^{-δt} w`, and the derivatives of `u` decay like `e^{-δt}`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_89578573_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem holeDist_centre_shift (a c : ℝ) (n : ℤ) (p : ℝ × ℝ) : holeDist a (c + n * (2 * Real.pi)) p = holeDist a c p := by
  have h := holeDist_shift a c p.1 (p.2 - n * (2 * Real.pi)) n
  rw [sub_add_cancel] at h
  rw [show p = (p.1, p.2) from rfl, h]
  unfold holeDist
  dsimp only
  rw [show p.2 - (c + n * (2 * Real.pi)) = p.2 - n * (2 * Real.pi) - c by ring]

/-- The nearest image of a centre. -/
theorem exists_centre_image (a c : ℝ) (p : ℝ × ℝ) : ∃ n : ℤ, |p.2 - (c + n * (2 * Real.pi))| ≤ holeDist a c p ∧
    holeDist a c p = √((p.1 - a) ^ 2 + (p.2 - (c + n * (2 * Real.pi))) ^ 2) := by
  refine ⟨round ((p.2 - c) / (2 * Real.pi)), ?_, ?_⟩
  · refine Real.abs_le_sqrt ?_
    have : wrap (p.2 - c) = p.2 - (c + round ((p.2 - c) / (2 * Real.pi)) * (2 * Real.pi)) := by unfold wrap; ring
    rw [this]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have : wrap (p.2 - c) = p.2 - (c + round ((p.2 - c) / (2 * Real.pi)) * (2 * Real.pi)) := by unfold wrap; ring
    unfold holeDist
    rw [this]

section middle
variable {ι : Type*} {a S : ℝ} {τ c κ : ι → ℝ} {u : ℝ × ℝ → ℝ}

/-- The middle part of the sheet. -/
def middlePart (a S : ℝ) (τ c κ : ι → ℝ) : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p}
def middleInterior (a S : ℝ) (τ c κ : ι → ℝ) : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < S ∧ ∀ j, κ j < holeDist (τ j) (c j) p}

theorem isOpen_middleInterior [Finite ι] : IsOpen (middleInterior a S τ c κ) := by
  have e : middleInterior a S τ c κ = {p | a < p.1} ∩ ({p | p.1 < S} ∩ ⋂ j, {p | κ j < holeDist (τ j) (c j) p}) := by
    ext p
    simp [middleInterior]
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_holeDist _ _)))

theorem height_le_holeDist (t0 c : ℝ) (p : ℝ × ℝ) : |p.1 - t0| ≤ holeDist t0 c p :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem mem_closure_middleInterior [Finite ι] (hκ0 : ∀ j, 0 < κ j) (hκ1 : ∀ j, κ j ≤ 1) (hS : ∀ j, τ j + 1 < S)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p) {p : ℝ × ℝ}
    (hp : p ∈ middlePart a S τ c κ) (ha : a < p.1) : p ∈ closure (middleInterior a S τ c κ) := by
  obtain ⟨-, h2, h3⟩ := hp
  -- moving in a direction `w` that increases the distances that are critical
  have go (w : ℝ × ℝ) (hw : p.1 = S → w.1 < 0) (hj : ∀ j, holeDist (τ j) (c j) p = κ j →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, κ j < holeDist (τ j) (c j) (p + ε • w)) : p ∈ closure (middleInterior a S τ c κ) := by
    have hc : Continuous fun ε : ℝ => p + ε • w := by fun_prop
    have ht : Tendsto (fun ε : ℝ => p + ε • w) (𝓝[>] 0) (𝓝 p) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    have e1 := ht.eventually ((isOpen_lt continuous_const continuous_fst).mem_nhds ha)
    have e2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (p + ε • w).1 < S := by
      rcases h2.eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : ε * w.1 < 0 := mul_neg_of_pos_of_neg hε (hw h)
        change p.1 + ε * w.1 < S
        linarith
      · exact ht.eventually ((isOpen_lt continuous_fst continuous_const).mem_nhds h)
    have e3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, κ j < holeDist (τ j) (c j) (p + ε • w) := by
      refine eventually_all.mpr fun j => ?_
      rcases (h3 j).eq_or_lt with h | h
      · exact hj j h.symm
      · exact ht.eventually ((isOpen_lt continuous_const (continuous_holeDist _ _)).mem_nhds h)
    filter_upwards [e1, e2, e3] with ε h4 h5 h6 using ⟨h4, h5, h6⟩
  by_cases hi : ∃ i, holeDist (τ i) (c i) p = κ i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨n, hn1, hn2⟩ := exists_centre_image (τ i) (c i) p
    set c' := c i + n * (2 * Real.pi)
    have ht := height_le_holeDist (τ i) (c i) p
    refine go (p.1 - τ i, p.2 - c') (fun h => ?_) fun j hj => ?_
    · have := (abs_le.mp ht).2
      linarith [hS i, hκ1 i]
    · have hij : i = j := by
        by_contra hne
        exact (hdis i j hne p hi.le).ne hj.symm
      subst hij
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos))] with ε hε hε1
      have hε0 : 0 < ε := hε
      have hε1' : ε < 1 := hε1
      have hlt : |(p + ε • (p.1 - τ i, p.2 - c')).2 - c'| < Real.pi := by
        have e : (p + ε • (p.1 - τ i, p.2 - c')).2 - c' = (1 + ε) * (p.2 - c') := by
          change p.2 + ε * (p.2 - c') - c' = _
          ring
        rw [e, abs_mul, abs_of_pos (by linarith)]
        have : |p.2 - c'| ≤ 1 := hn1.trans (hi.le.trans (hκ1 i))
        nlinarith [Real.pi_gt_three, abs_nonneg (p.2 - c')]
      rw [← holeDist_centre_shift (τ i) (c i) n, holeDist_of_abs_lt hlt]
      have e : ((p + ε • (p.1 - τ i, p.2 - c')).1 - τ i) ^ 2 + ((p + ε • (p.1 - τ i, p.2 - c')).2 - c') ^ 2 =
          (1 + ε) ^ 2 * ((p.1 - τ i) ^ 2 + (p.2 - c') ^ 2) := by
        change (p.1 + ε * (p.1 - τ i) - τ i) ^ 2 + (p.2 + ε * (p.2 - c') - c') ^ 2 = _
        ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), ← hn2, hi]
      nlinarith [hκ0 i]
  · push Not at hi
    exact go (-1, 0) (fun _ => by norm_num) fun j hj => absurd hj (hi j)

/-- **On the middle part the patch jet consists of the derivatives of `u`**, also on the circles `|·| = κ_j` and on `t = S`. -/
theorem middle_jet_eq [Finite ι] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hκ0 : ∀ j, 0 < κ j) (hκ1 : ∀ j, κ j ≤ 1) (hS : ∀ j, τ j + 1 < S)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p) {G : Fin 6 → ℝ × ℝ → ℝ} {M : ℝ}
    (hG : IsPatchJet (middlePart a S τ c κ) u G)
    (hh : ∀ i : Fin 6, 3 ≤ i.val → ∀ z ∈ middlePart a S τ c κ, ∀ w ∈ middlePart a S τ c κ, |G i z - G i w| ≤ M * dist z w ^ (α : ℝ))
    {p : ℝ × ℝ} (hp : p ∈ middlePart a S τ c κ) (ha : a < p.1) (h : ContDiffAt ℝ 2 u p) (i : Fin 6) : G i p = smoothJet u i p := by
  have hsub : middleInterior a S τ c κ ⊆ middlePart a S τ c κ := fun q hq => ⟨hq.1.le, hq.2.1.le, fun j => (hq.2.2 j).le⟩
  have hcl := mem_closure_middleInterior hκ0 hκ1 hS hdis hp ha
  have : (𝓝[middleInterior a S τ c κ] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hcG : Tendsto (G i) (𝓝[middleInterior a S τ c κ] p) (𝓝 (G i p)) := by
    have h1 : ContinuousWithinAt (G i) (middlePart a S τ c κ) p := by
      by_cases hi : 3 ≤ i.val
      · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
          (g := fun q => M * dist q p ^ (α : ℝ)) ?_ ?_)
        · filter_upwards [self_mem_nhdsWithin] with q hq
          exact hh i hi q hq p hp
        · have h2 : Continuous fun q : ℝ × ℝ => M * dist q p ^ (α : ℝ) :=
            continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr hα.le)
          have h3 := (h2.tendsto p).mono_left (nhdsWithin_le_nhds (s := middlePart a S τ c κ))
          simpa [Real.zero_rpow hα.ne'] using h3
      · obtain ⟨-, g1, g2, g3⟩ := hG
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact (g1 p hp).continuousWithinAt
        · exact (g2 p hp).continuousWithinAt
        · exact (g3 p hp).continuousWithinAt
    exact h1.mono hsub
  have hcJ : Tendsto (smoothJet u i) (𝓝[middleInterior a S τ c κ] p) (𝓝 (smoothJet u i p)) :=
    (smoothJet_continuousAt h i).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hcG (hcJ.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_contDiffAt_two h)] with q hq hq2
  exact ((hG.restrict hsub).eq_smoothJet isOpen_middleInterior.uniqueDiffOn hq hq2 i).symm

theorem middle_laplacian_holder [Finite ι] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hκ0 : ∀ j, 0 < κ j) (hκ1 : ∀ j, κ j ≤ 1) (hS : ∀ j, τ j + 1 < S)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p) {M : ℝ}
    (hb : PatchC2Bound α (middlePart a S τ c κ) u M) {p : ℝ × ℝ} (hp : p ∈ middlePart a S τ c κ) (ha : a < p.1) (h : ContDiffAt ℝ 2 u p) :
    (∀ i, |smoothJet u i p| ≤ M) ∧ ∀ p' ∈ middlePart a S τ c κ, a < p'.1 → ContDiffAt ℝ 2 u p' →
      |laplacian2 u p - laplacian2 u p'| ≤ 2 * M * dist p p' ^ (α : ℝ) := by
  obtain ⟨G, hG, h1, h2⟩ := hb
  have k {p : ℝ × ℝ} (hp : p ∈ middlePart a S τ c κ) (ha : a < p.1) (h : ContDiffAt ℝ 2 u p) :=
    middle_jet_eq hα hκ0 hκ1 hS hdis hG h2 hp ha h
  refine ⟨fun i => by rw [← k hp ha h]; exact h1 p hp i, fun p' hp' ha' h' => ?_⟩
  unfold laplacian2
  rw [← k hp ha h, ← k hp ha h, ← k hp' ha' h', ← k hp' ha' h',
    show G 3 p + G 5 p - (G 3 p' + G 5 p') = (G 3 p - G 3 p') + (G 5 p - G 5 p') by ring]
  refine (abs_add_le _ _).trans ?_
  linarith [h2 3 (by decide) p hp p' hp', h2 5 (by decide) p hp p' hp']

/-- The same for the second derivatives. -/
theorem middle_second_holder [Finite ι] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hκ0 : ∀ j, 0 < κ j) (hκ1 : ∀ j, κ j ≤ 1) (hS : ∀ j, τ j + 1 < S)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p) {M : ℝ}
    (hb : PatchC2Bound α (middlePart a S τ c κ) u M) {p p' : ℝ × ℝ} (hp : p ∈ middlePart a S τ c κ) (ha : a < p.1) (h : ContDiffAt ℝ 2 u p)
    (hp' : p' ∈ middlePart a S τ c κ) (ha' : a < p'.1) (h' : ContDiffAt ℝ 2 u p') {i : Fin 6} (hi : 3 ≤ i.val) :
    |smoothJet u i p - smoothJet u i p'| ≤ M * dist p p' ^ (α : ℝ) := by
  obtain ⟨G, hG, -, h2⟩ := hb
  rw [← middle_jet_eq hα hκ0 hκ1 hS hdis hG h2 hp ha h, ← middle_jet_eq hα hκ0 hκ1 hS hdis hG h2 hp' ha' h']
  exact h2 i hi p hp p' hp'
end middle

section ends
variable {u v : ℝ × ℝ → ℝ} {δ l : ℝ} {p : ℝ × ℝ}

/-- The derivatives of `u = l + e^{-δt} v`. -/
theorem smoothJet_weighted (hu : ∀ p : ℝ × ℝ, u p = l + Real.exp (-δ * p.1) * v p) (h : ContDiffAt ℝ 2 v p) :
    let e := Real.exp (-δ * p.1)
    smoothJet u 1 p = e * (smoothJet v 1 p - δ * v p) ∧ smoothJet u 2 p = e * smoothJet v 2 p ∧
    smoothJet u 3 p = e * (smoothJet v 3 p - 2 * δ * smoothJet v 1 p + δ ^ 2 * v p) ∧
    smoothJet u 4 p = e * (smoothJet v 4 p - δ * smoothJet v 2 p) ∧ smoothJet u 5 p = e * smoothJet v 5 p := by
  intro e
  have hu' : u = fun p => l + Real.exp (-δ * p.1) * v p := funext hu
  have hE (y : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-δ * p.1)) (realCoordinateDifferential (-δ * Real.exp (-δ * y.1)) 0) y := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => -δ * p.1) (-δ • ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst.const_mul (-δ)
    refine h1.exp.congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, mul_comm]
  have k1 (y : ℝ × ℝ) (hy : ContDiffAt ℝ 2 v y) : HasFDerivAt u (realCoordinateDifferential
      (Real.exp (-δ * y.1) * (smoothJet v 1 y - δ * v y)) (Real.exp (-δ * y.1) * smoothJet v 2 y)) y := by
    rw [hu']
    refine (((hE y).mul (smoothJet_hasFDerivAt hy).1).const_add l).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential] <;> ring
  have hev := eventually_contDiffAt_two h
  obtain ⟨d0, d1, d2⟩ := smoothJet_hasFDerivAt h
  have f1 : HasFDerivAt (smoothJet u 1) (realCoordinateDifferential (e * (smoothJet v 3 p - 2 * δ * smoothJet v 1 p + δ ^ 2 * v p))
      (e * (smoothJet v 4 p - δ * smoothJet v 2 p))) p := by
    refine (((hE p).mul (d1.sub (d0.const_mul δ))).congr_of_eventuallyEq
      (hev.mono fun y hy => (partialD_of_hasFDerivAt (k1 y hy)).1)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, e] <;> ring
  have f2 : HasFDerivAt (smoothJet u 2) (realCoordinateDifferential (e * (smoothJet v 4 p - δ * smoothJet v 2 p)) (e * smoothJet v 5 p)) p := by
    refine (((hE p).mul d2).congr_of_eventuallyEq (hev.mono fun y hy => (partialD_of_hasFDerivAt (k1 y hy)).2)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, e] <;> ring
  exact ⟨(partialD_of_hasFDerivAt (k1 p h)).1, (partialD_of_hasFDerivAt (k1 p h)).2, (partialD_of_hasFDerivAt f1).1,
    (partialD_of_hasFDerivAt f1).2, (partialD_of_hasFDerivAt f2).2⟩

/-- **The derivatives of a height on the end.** -/
theorem end_bounds {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {S M : ℝ} (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ}
    (hw : ∀ p : ℝ × ℝ, S ≤ p.1 → u p = l + Real.exp (-δ * p.1) * w p) (hb : PatchC2Bound α {p | S ≤ p.1} w M)
    (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) :
    |u p - l| ≤ Real.exp (-δ * p.1) * M ∧ (∀ i : Fin 6, 1 ≤ i.val → |smoothJet u i p| ≤ Real.exp (-δ * p.1) * (4 * M)) ∧
    ∀ p' : ℝ × ℝ, S ≤ p'.1 → ContDiffAt ℝ 2 u p' → dist p p' ≤ 1 →
      |laplacian2 u p - laplacian2 u p'| ≤ Real.exp (-δ * p.1) * (20 * M) * dist p p' ^ (α : ℝ) := by
  set v : ℝ × ℝ → ℝ := fun p => Real.exp (δ * p.1) * (u p - l) with hv
  have huv (p : ℝ × ℝ) : u p = l + Real.exp (-δ * p.1) * v p := by
    simp only [v]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    ring
  have hwv (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | S ≤ p.1}) : w p = v p := by
    have h1 := (hw p hp).symm.trans (huv p)
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (add_left_cancel h1)
  have hconv : Convex ℝ {p : ℝ × ℝ | S ≤ p.1} := (convex_Ici S).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have huniq : UniqueDiffOn ℝ {p : ℝ × ℝ | S ≤ p.1} := by
    have e : {p : ℝ × ℝ | S ≤ p.1} = Ici S ×ˢ univ := by ext z; simp
    rw [e]
    exact (uniqueDiffOn_Ici S).prod uniqueDiffOn_univ
  have hvC {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) : ContDiffAt ℝ 2 v p :=
    ((contDiffAt_const.mul contDiffAt_fst).exp).mul (h.sub contDiffAt_const)
  have hbv := hb.congr hwv
  obtain ⟨G, hG, h1, h2⟩ := hbv.full hα1 hconv hM
  obtain ⟨G', hG', h1', -⟩ := hbv
  have k {p : ℝ × ℝ} (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) := hG.eq_smoothJet huniq hp (hvC h)
  have b {p : ℝ × ℝ} (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) (i) : |smoothJet v i p| ≤ M := by
    rw [← hG'.eq_smoothJet huniq hp (hvC h)]
    exact h1' p hp i
  have hsm {x y : ℝ} (hx : |x| ≤ y) : |δ * x| ≤ y := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans hx
  have hE := Real.exp_pos (-δ * p.1)
  obtain ⟨j1, j2, j3, j4, j5⟩ := smoothJet_weighted huv (hvC h)
  have b' := b hp h
  have b0 : |v p| ≤ M := b' 0
  refine ⟨?_, fun i hi => ?_, fun p' hp' h' hd => ?_⟩
  · rw [huv p, add_sub_cancel_left, abs_mul, abs_of_pos hE]
    exact mul_le_mul_of_nonneg_left b0 hE.le
  · obtain rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · rw [j1, abs_mul, abs_of_pos hE]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [b' 1, hsm b0])) hE.le
    · rw [j2, abs_mul, abs_of_pos hE]
      exact mul_le_mul_of_nonneg_left (by linarith [b' 2]) hE.le
    · rw [j3, abs_mul, abs_of_pos hE]
      refine mul_le_mul_of_nonneg_left ?_ hE.le
      rw [show smoothJet v 3 p - 2 * δ * smoothJet v 1 p + δ ^ 2 * v p = smoothJet v 3 p - (δ * smoothJet v 1 p + δ * smoothJet v 1 p) + δ * (δ * v p) by ring]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl).trans ?_)
      linarith [b' 3, hsm (b' 1), hsm (hsm b0)]
    · rw [j4, abs_mul, abs_of_pos hE]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [b' 4, hsm (b' 2)])) hE.le
    · rw [j5, abs_mul, abs_of_pos hE]
      exact mul_le_mul_of_nonneg_left (by linarith [b' 5]) hE.le
  · obtain ⟨-, -, j3', -, j5'⟩ := smoothJet_weighted huv (hvC h')
    have d0 : 0 ≤ dist p p' := dist_nonneg
    have hle := le_rpow_of_le_one d0 hd hα1
    have ho (i) := h2 i p hp p' hp'
    simp only [k hp h, k hp' h'] at ho
    set P := dist p p' ^ (α : ℝ)
    have hP : 0 ≤ P := d0.trans hle
    let T : ℝ × ℝ → ℝ := fun p => smoothJet v 3 p - 2 * δ * smoothJet v 1 p + δ ^ 2 * v p + smoothJet v 5 p
    have e : laplacian2 u p = Real.exp (-δ * p.1) * T p := by simp only [laplacian2, T]; rw [j3, j5]; ring
    have e' : laplacian2 u p' = Real.exp (-δ * p'.1) * T p' := by simp only [laplacian2, T]; rw [j3', j5']; ring
    have hT : |T p - T p'| ≤ 10 * M * P := by
      have e3 : T p - T p' = (smoothJet v 3 p - smoothJet v 3 p') + -(δ * (smoothJet v 1 p - smoothJet v 1 p')) + -(δ * (smoothJet v 1 p - smoothJet v 1 p')) +
          δ * (δ * (smoothJet v 0 p - smoothJet v 0 p')) + (smoothJet v 5 p - smoothJet v 5 p') := by
        simp only [T, show smoothJet v 0 = v from rfl]
        ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl).trans ?_
      rw [abs_neg]
      linarith [ho 3, ho 5, hsm (ho 1), hsm (hsm (ho 0))]
    have hT' : |T p'| ≤ 5 * M := by
      have b2 := b hp' h'
      have b20 : |v p'| ≤ M := b2 0
      have e3 : T p' = smoothJet v 3 p' + -(δ * smoothJet v 1 p') + -(δ * smoothJet v 1 p') + δ * (δ * v p') + smoothJet v 5 p' := by
        simp only [T]
        ring
      rw [e3]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl).trans ?_)
      rw [abs_neg]
      linarith [b2 3, b2 5, hsm (b2 1), hsm (hsm b20)]
    have hx : |δ * (p.1 - p'.1)| ≤ dist p p' := hsm (by rw [← Real.dist_eq]; exact le_max_left _ _)
    have h3 := Real.abs_exp_sub_one_le (hx.trans hd)
    have e2 : Real.exp (-δ * p'.1) = Real.exp (-δ * p.1) * Real.exp (δ * (p.1 - p'.1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, e', e2, show Real.exp (-δ * p.1) * T p - Real.exp (-δ * p.1) * Real.exp (δ * (p.1 - p'.1)) * T p' =
      Real.exp (-δ * p.1) * ((T p - T p') - (Real.exp (δ * (p.1 - p'.1)) - 1) * T p') by ring, abs_mul, abs_of_pos hE, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hE.le
    have h5 : |(Real.exp (δ * (p.1 - p'.1)) - 1) * T p'| ≤ 2 * P * (5 * M) := by
      rw [abs_mul]
      exact mul_le_mul (h3.trans (by linarith)) hT' (abs_nonneg _) (by linarith)
    linarith
/-- **The second derivatives on the end.** -/
theorem end_second_holder {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {S M : ℝ} (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ}
    (hw : ∀ p : ℝ × ℝ, S ≤ p.1 → u p = l + Real.exp (-δ * p.1) * w p) (hb : PatchC2Bound α {p | S ≤ p.1} w M)
    (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) {p' : ℝ × ℝ} (hp' : S ≤ p'.1) (h' : ContDiffAt ℝ 2 u p') (hd : dist p p' ≤ 1) {i : Fin 6} (hi : 3 ≤ i.val) :
    |smoothJet u i p - smoothJet u i p'| ≤ Real.exp (-δ * p.1) * (20 * M) * dist p p' ^ (α : ℝ) := by
  set v : ℝ × ℝ → ℝ := fun p => Real.exp (δ * p.1) * (u p - l) with hv
  have huv (p : ℝ × ℝ) : u p = l + Real.exp (-δ * p.1) * v p := by
    simp only [v]
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    ring
  have hwv (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | S ≤ p.1}) : w p = v p := by
    have h1 := (hw p hp).symm.trans (huv p)
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (add_left_cancel h1)
  have hconv : Convex ℝ {p : ℝ × ℝ | S ≤ p.1} := (convex_Ici S).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have huniq : UniqueDiffOn ℝ {p : ℝ × ℝ | S ≤ p.1} := by
    have e : {p : ℝ × ℝ | S ≤ p.1} = Ici S ×ˢ univ := by ext z; simp
    rw [e]
    exact (uniqueDiffOn_Ici S).prod uniqueDiffOn_univ
  have hvC {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) : ContDiffAt ℝ 2 v p :=
    ((contDiffAt_const.mul contDiffAt_fst).exp).mul (h.sub contDiffAt_const)
  have hbv := hb.congr hwv
  obtain ⟨G, hG, h1, h2⟩ := hbv.full hα1 hconv hM
  obtain ⟨G', hG', h1', -⟩ := hbv
  have k {p : ℝ × ℝ} (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) := hG.eq_smoothJet huniq hp (hvC h)
  have b {p : ℝ × ℝ} (hp : S ≤ p.1) (h : ContDiffAt ℝ 2 u p) (i) : |smoothJet v i p| ≤ M := by
    rw [← hG'.eq_smoothJet huniq hp (hvC h)]
    exact h1' p hp i
  have hsm {x y : ℝ} (hx : |x| ≤ y) : |δ * x| ≤ y := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans hx
  have hE := Real.exp_pos (-δ * p.1)
  obtain ⟨-, -, j3, j4, j5⟩ := smoothJet_weighted huv (hvC h)
  obtain ⟨-, -, j3', j4', j5'⟩ := smoothJet_weighted huv (hvC h')
  have d0 : 0 ≤ dist p p' := dist_nonneg
  have hle := le_rpow_of_le_one d0 hd hα1
  have ho (i) := h2 i p hp p' hp'
  simp only [k hp h, k hp' h'] at ho
  have b2 := b hp' h'
  have b20 : |v p'| ≤ M := b2 0
  set P := dist p p' ^ (α : ℝ)
  have hP : 0 ≤ P := d0.trans hle
  have hMP := mul_nonneg hM hP
  have hx : |δ * (p.1 - p'.1)| ≤ dist p p' := hsm (by rw [← Real.dist_eq]; exact le_max_left _ _)
  have h3 := Real.abs_exp_sub_one_le (hx.trans hd)
  have e2 : Real.exp (-δ * p'.1) = Real.exp (-δ * p.1) * Real.exp (δ * (p.1 - p'.1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have key {x x' : ℝ} (hx : |x - x'| ≤ 10 * M * P) (hx' : |x'| ≤ 5 * M) :
      |Real.exp (-δ * p.1) * x - Real.exp (-δ * p'.1) * x'| ≤ Real.exp (-δ * p.1) * (20 * M) * P := by
    rw [e2, show Real.exp (-δ * p.1) * x - Real.exp (-δ * p.1) * Real.exp (δ * (p.1 - p'.1)) * x' =
      Real.exp (-δ * p.1) * ((x - x') - (Real.exp (δ * (p.1 - p'.1)) - 1) * x') by ring, abs_mul, abs_of_pos hE, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hE.le
    have h5 : |(Real.exp (δ * (p.1 - p'.1)) - 1) * x'| ≤ 2 * P * (5 * M) := by
      rw [abs_mul]
      exact mul_le_mul (h3.trans (by linarith)) hx' (abs_nonneg _) (by linarith)
    linarith
  obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by omega
  · rw [j3, j3']
    refine key ?_ ?_
    · rw [show smoothJet v 3 p - 2 * δ * smoothJet v 1 p + δ ^ 2 * v p - (smoothJet v 3 p' - 2 * δ * smoothJet v 1 p' + δ ^ 2 * v p') =
        (smoothJet v 3 p - smoothJet v 3 p') + -(δ * (smoothJet v 1 p - smoothJet v 1 p')) + -(δ * (smoothJet v 1 p - smoothJet v 1 p')) +
          δ * (δ * (smoothJet v 0 p - smoothJet v 0 p')) by simp only [show smoothJet v 0 = v from rfl]; ring]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
      rw [abs_neg]
      linarith [ho 3, hsm (ho 1), hsm (hsm (ho 0))]
    · rw [show smoothJet v 3 p' - 2 * δ * smoothJet v 1 p' + δ ^ 2 * v p' = smoothJet v 3 p' + -(δ * smoothJet v 1 p') + -(δ * smoothJet v 1 p') +
        δ * (δ * v p') by ring]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
      rw [abs_neg]
      linarith [b2 3, hsm (b2 1), hsm (hsm b20)]
  · rw [j4, j4']
    refine key ?_ ((abs_sub _ _).trans (by linarith [b2 4, hsm (b2 2)]))
    rw [show smoothJet v 4 p - δ * smoothJet v 2 p - (smoothJet v 4 p' - δ * smoothJet v 2 p') =
      (smoothJet v 4 p - smoothJet v 4 p') - δ * (smoothJet v 2 p - smoothJet v 2 p') by ring]
    exact (abs_sub _ _).trans (by linarith [ho 4, hsm (ho 2)])
  · rw [j5, j5']
    exact key ((ho 5).trans (by linarith)) (by linarith [b2 5])
end ends


end Steklov.Realization.Analytic
