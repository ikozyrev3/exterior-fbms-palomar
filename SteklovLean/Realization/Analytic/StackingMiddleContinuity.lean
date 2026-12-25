module

public import SteklovLean.Realization.Analytic.JointGraph
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields
public import SteklovLean.Realization.Analytic.StackingForceNumbers
public import SteklovLean.Realization.Analytic.StackingSurface
public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth

@[expose] public section

/-! **lem:continuity: the middle graphs of the stacking bridges depend continuously on the force.** The middle graph of a bridge is the graph of the surface `middleSurface W` with a frame of finitely many parameters: the middle height and
slope, the growth coefficient, the weights and the lifted angles of the neighbouring poles. These parameters are continuous in the force and the graph is a smooth function of them. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic
open Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {n : ℕ → ℕ} {m : ℕ}

/-- The representative in `(0, 2π]` of a difference of angles is the lift in `(0, 2π)`. -/
theorem lift_eq_toIocMod {ψ s t : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) (2 * Real.pi)) (h : (s : Real.Angle) + (ψ : Real.Angle) = (t : Real.Angle)) : ψ = toIocMod Real.two_pi_pos 0 (t - s) := by
  have e : ((t - s : ℝ) : Real.Angle) = (ψ : Real.Angle) := by
    rw [Real.Angle.coe_sub, ← h, add_sub_cancel_left]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp e
  have e' : t - s = ψ + k • (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    linarith
  rw [e', toIocMod_add_zsmul]
  exact ((toIocMod_eq_self Real.two_pi_pos).mpr ⟨hψ.1, by rw [zero_add]; exact hψ.2.le⟩).symm

/-- The canonical lifts of the neighbouring poles; inactive poles have weight zero and get the lift `π`. -/
def poleLifts {N : ℕ → ℕ} (θ : (i : ℕ) → Fin (N i) → ℝ) (i ell : ℕ) (j : Fin (N i)) : middlePoles N i → ℝ
  | .inl l => if 0 < i - 1 ∧ i - 1 < ell then toIocMod Real.two_pi_pos 0 (θ i j - θ (i - 1) l) else Real.pi
  | .inr l => if 0 < i + 1 ∧ i + 1 < ell then toIocMod Real.two_pi_pos 0 (θ i j - θ (i + 1) l) else Real.pi

/-- Compatible lifts are the canonical ones at the active poles. -/
theorem poleLifts_eq {N : ℕ → ℕ} {θ : (i : ℕ) → Fin (N i) → ℝ} {i ell : ℕ} {j : Fin (N i)} {ψ : middlePoles N i → ℝ} (w : (i : ℕ) → Fin (N i) → ℝ)
    (h : middleLifts (fun r k => (θ r k : Real.Angle)) i ell (show AddCircle (2 * Real.pi) from (θ i j : Real.Angle)) ψ) (hψ : ∀ l, ψ l ∈ Ioo (0 : ℝ) (2 * Real.pi)) (l : middlePoles N i) :
    middleWeight w i ell l = 0 ∨ ψ l = poleLifts θ i ell j l := by
  rcases l with l | l
  · by_cases hi : 0 < i - 1 ∧ i - 1 < ell
    · right
      simp only [poleLifts, ite_eq_left hi]
      exact lift_eq_toIocMod (hψ _) (h.1 hi l)
    · left
      simp only [middleWeight, ite_eq_right hi]
  · by_cases hi : 0 < i + 1 ∧ i + 1 < ell
    · right
      simp only [poleLifts, ite_eq_left hi]
      exact lift_eq_toIocMod (hψ _) (h.2 hi l)
    · left
      simp only [middleWeight, ite_eq_right hi]

/-- A pole of weight zero does not enter the middle surface. -/
theorem middleSurface_congr {J : Type} [Fintype J] (W : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ) (β : ℝ) {w ψ ψ' : J → ℝ} (h : ∀ l, w l = 0 ∨ ψ l = ψ' l) (x : ℝ × ℝ) :
    middleSurface W ((g, (β, (w, ψ))), x) = middleSurface W ((g, (β, (w, ψ'))), x) := by
  have e (y : ℝ × ℝ) : middleField ((β, (w, ψ)), y) = middleField ((β, (w, ψ')), y) := by
    unfold middleField
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h l with h | h
    · simp only [h, zero_mul]
    · simp only [h]
  unfold middleSurface
  congr 1
  funext y
  simp only [BridgeScale.middleHeight, e]

/-- The frame of the middle graph at a bridge. -/
def middleFrame {N : ℕ → ℕ} (θ s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (ell : ℕ) (g : ℝ × ℝ) (i : ℕ) (j : Fin (N i)) : MiddleFrame (middlePoles N i) :=
  (g, ((α i + α (i + 1)) / 2, (middleWeight s i ell, poleLifts θ i ell j)))

theorem poleLifts_continuousOn {N : ℕ → ℕ} {X : Type*} [TopologicalSpace X] {s : Set X} {θ : X → (i : ℕ) → Fin (N i) → ℝ} (hθ : ∀ i j, ContinuousOn (fun x => θ x i j) s) (i ell : ℕ) (j : Fin (N i))
    (hp : ∀ x ∈ s, 0 < i - 1 ∧ i - 1 < ell → ∀ k, (θ x i j : Real.Angle) ≠ (θ x (i - 1) k : Real.Angle)) (hn : ∀ x ∈ s, 0 < i + 1 ∧ i + 1 < ell → ∀ k, (θ x i j : Real.Angle) ≠ (θ x (i + 1) k : Real.Angle)) :
    ContinuousOn (fun x => poleLifts (θ x) i ell j) s := by
  have key {t : X → ℝ} (ht : ContinuousOn t s) (h : ∀ x ∈ s, (t x : Real.Angle) ≠ 0) : ContinuousOn (fun x => toIocMod Real.two_pi_pos 0 (t x)) s := fun x hx => by
    refine (continuousAt_toIocMod Real.two_pi_pos 0 fun hm => h x hx ?_).comp_continuousWithinAt (f := t) (ht x hx)
    obtain ⟨k, hk⟩ := (AddCommGroup.modEq_iff_eq_add_zsmul).mp hm.symm
    rw [← Real.Angle.coe_zero]
    refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨k, ?_⟩
    rw [hk, zsmul_eq_mul]
    ring
  refine continuousOn_pi.mpr fun l => ?_
  rcases l with l | l
  · by_cases hi : 0 < i - 1 ∧ i - 1 < ell
    · simp only [poleLifts, ite_eq_left hi]
      exact key ((hθ _ _).sub (hθ _ _)) fun x hx => by rw [Real.Angle.coe_sub]; exact sub_ne_zero.mpr (hp x hx hi l)
    · simp only [poleLifts, ite_eq_right hi]
      exact continuousOn_const
  · by_cases hi : 0 < i + 1 ∧ i + 1 < ell
    · simp only [poleLifts, ite_eq_left hi]
      exact key ((hθ _ _).sub (hθ _ _)) fun x hx => by rw [Real.Angle.coe_sub]; exact sub_ne_zero.mpr (hn x hx hi l)
    · simp only [poleLifts, ite_eq_right hi]
      exact continuousOn_const

/-- **The middle graph of a half bridge is a fixed smooth function of its frame**: `κ, r` depend only on the chart `W`, on the separation `d` and on the number of poles. -/
theorem exists_middleGraph {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) (J : Type) [Fintype J] {l u : ℝ} (hl : 0 < l) (hu : u < 2 * Real.pi) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < r → |p| < r → |β| < r → (∀ j, |w j| < r) → (∀ j, ψ j ∈ Icc l u) →
      (∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface (J := J) W) κ) (((b, p), (β, (w, ψ))), y)) ∧
      ∀ (X : ℝ × ℝ → ℝ × ℝ) (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ), ‖X y‖ < κ → middleSurface W (((b, p), (β, (w, ψ))), X y) = (y, B y) →
        B y = jointGraph (middleSurface (J := J) W) κ (((b, p), (β, (w, ψ))), y) := by
  let K : Set (MiddleFrame J) := (fun ψ : J → ℝ => ((0, 0), (0, (0, ψ)))) '' Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  have cube {ψ : J → ℝ} (hψ : ψ ∈ Set.pi univ fun _ => Icc l u) (j : J) : ψ j ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨hl.trans_le (hψ j (mem_univ j)).1, (hψ j (mem_univ j)).2.trans_lt hu⟩
  obtain ⟨κ, r, hκ, hr, H⟩ := exists_jointGraph (S := middleSurface (J := J) W) hK (by rintro _ ⟨ψ, hψ, rfl⟩; exact middleSurface_near hW ψ (cube hψ))
    (by rintro _ ⟨ψ, _, rfl⟩; exact congrArg Prod.fst (middleSurface_trivial (J := J) hW ψ).self_of_nhds)
    (by
      rintro _ ⟨ψ, _, rfl⟩
      refine (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [middleSurface_trivial (J := J) hW ψ] with x hx
      exact congrArg Prod.fst hx)
  refine ⟨κ, r, hκ, hr, fun b p β w ψ hb hp hβ hw hψ => H _ (mem_thickening_iff.mpr ⟨((0, 0), (0, (0, ψ))), ⟨ψ, fun j _ => hψ j, rfl⟩, ?_⟩)⟩
  have hw' : ‖w‖ < r := (pi_norm_lt_iff hr).mpr hw
  simp only [Prod.dist_eq, dist_zero_right, dist_self, Real.norm_eq_abs]
  exact max_lt (max_lt hb hp) (max_lt hβ (max_lt hw' hr))

/-- **The middle graphs of the bridges of the stacking**: the frame is continuous in the force, and every middle graph `stackMiddleGraph` with small base points is the fixed smooth function `jointGraph` of the frame. -/
theorem stacking_middleGraph {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : 0 < i ∧ i < m + 2) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m), ContinuousOn z s → (∀ x ∈ s, stackingPhaseMetricSeparated n m v (z x).2.1 d) →
      let α := fun x => stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z x)) |Real.log τ|
      let a := fun x => stackingPhysicalAngle n m v (z x)
      let w := fun x => stackingPhysicalWaist n m v q τ (z x)
      let u := fun x => stackingSheetField (m + 2) (stackingHeightSourceCount n) (a x) (w x) (α x)
      ∀ j, let π : X → MiddleFrame (middlePoles (stackingHeightSourceCount n) i) := fun x =>
          middleFrame (fun r k => stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v (z x))) (w x) (α x) (m + 2) (stackMiddle (a x) (u x) i j, stackMiddleSlope (a x) (u x) i j) i j
        ContinuousOn π s ∧ ∀ x ∈ s, |stackMiddle (a x) (u x) i j| < r → |stackMiddleSlope (a x) (u x) i j| < r → |(α x i + α x (i + 1)) / 2| < r → (∀ l, |middleWeight (w x) i (m + 2) l| < r) →
          (∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface W) κ) (π x, y)) ∧
          ∀ (κ' r₀ : ℝ) (B : ℝ → ℝ → ℝ), κ' ≤ κ → smallMiddleGraph κ' d W (m + 2) r₀ (a x) (w x) (α x) (stackMiddle (a x) (u x) i j) (stackMiddleSlope (a x) (u x) i j) i j B →
            ∀ y ∈ ball (0 : ℝ × ℝ) r₀, uncurry B y = jointGraph (middleSurface W) κ (π x, y) := by
  have hπ := Real.pi_gt_three
  have l0 : 0 < min d 3 := lt_min hd (by norm_num)
  have l3 : min d 3 ≤ 3 := min_le_right _ _
  obtain ⟨κ, r, hκ, hr, H⟩ := exists_middleGraph hW (middlePoles (stackingHeightSourceCount n) i) l0 (show 2 * Real.pi - min d 3 < 2 * Real.pi by linarith)
  refine ⟨κ, r, hκ, hr, ?_⟩
  intro v q τ X _ s z hz sep α a w u j π
  refine ⟨?_, fun x hx hb hp hβ hw => ?_⟩
  · have hθ (r) (k : Fin (stackingHeightSourceCount n r)) : ContinuousOn (fun x => stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v (z x))) s := (stackingHeightChartAngle_continuous v r k).comp_continuousOn hz
    have hα (k : ℕ) : ContinuousOn (fun x => α x k) s := (stackingPhysicalRadialGrowth_continuous v (m + 2) _ _ k).comp_continuousOn hz
    have hw (r) (k : Fin (stackingHeightSourceCount n r)) : ContinuousOn (fun x => w x r k) s := (stackingPhysicalWaist_continuous v q τ r k).comp_continuousOn hz
    obtain ⟨c1, c2⟩ := stackMiddle_continuousOn v (q := q) (τ := τ) hd hz sep i hi j
    refine (c1.prodMk c2).prodMk ((((hα i).add (hα (i + 1))).div_const 2).prodMk (ContinuousOn.prodMk (continuousOn_pi.mpr fun l => ?_) ?_))
    · rcases l with l | l <;> simp only [middleWeight] <;> split
      · exact (hw _ _).div_const 2
      · exact continuousOn_const
      · exact ((hw _ _).div_const 2).neg
      · exact continuousOn_const
    · exact poleLifts_continuousOn hθ i (m + 2) j (fun x hx h k => stackingPhysicalAngle_prev_ne n m v (z x) d hd (sep x hx) i hi h j k) fun x hx h k => stackingPhysicalAngle_next_ne n m v (z x) d hd (sep x hx) i hi h j k
  · have range (ψ : middlePoles (stackingHeightSourceCount n) i → ℝ) (hψ : ∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) (l) : ψ l ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨l0.trans_le (hψ l).1, (hψ l).2.trans_lt (by linarith)⟩
    have sep' : stackingPhaseMetricSeparated n m v (z x).2.1 (min d 3) := ⟨fun i j k h => (min_le_left _ _).trans_lt ((sep x hx).1 i j k h), fun i j k => (min_le_left _ _).trans_lt ((sep x hx).2 i j k)⟩
    obtain ⟨ψ₀, li₀, r₀⟩ := exists_middleLifts l0 (by linarith) sep' i hi j
    have mem (l) : poleLifts (fun r k => stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v (z x))) i (m + 2) j l ∈ Icc (min d 3) (2 * Real.pi - min d 3) := by
      rcases l with l | l
      · by_cases h : 0 < i - 1 ∧ i - 1 < m + 2
        · have e := lift_eq_toIocMod (range ψ₀ r₀ (.inl l)) (li₀.1 h l)
          simp only [poleLifts, ite_eq_left h]
          exact e ▸ r₀ (.inl l)
        · simp only [poleLifts, ite_eq_right h]
          constructor <;> linarith
      · by_cases h : 0 < i + 1 ∧ i + 1 < m + 2
        · have e := lift_eq_toIocMod (range ψ₀ r₀ (.inr l)) (li₀.2 h l)
          simp only [poleLifts, ite_eq_left h]
          exact e ▸ r₀ (.inr l)
        · simp only [poleLifts, ite_eq_right h]
          constructor <;> linarith
    obtain ⟨h1, h2⟩ := H _ _ _ _ _ hb hp hβ hw mem
    refine ⟨h1, fun κ' r₀ B hκ' hB y hy => ?_⟩
    obtain ⟨ψ, Y, li, gr, -⟩ := hB
    refine h2 Y (uncurry B) y ((gr y hy).1.trans_le hκ') ?_
    rw [← (gr y hy).2]
    exact (middleSurface_congr W _ _ (poleLifts_eq (w x) li.1 (range ψ li.2)) _).symm

/-- The trace-free coefficient of a graph that depends smoothly on parameters is continuous in them. -/
theorem traceFree_continuousAt_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P × ℝ × ℝ → ℝ} {t : P} (hf : ContDiffAt ℝ ∞ f (t, 0)) : ContinuousAt (fun t => articleBridgeMiddleGraphTraceFreeCoefficient fun x y => f (t, (x, y))) t := by
  have h1 : ContDiffAt ℝ 2 (fun y : P × ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => f (y.1, x)) y.2) (t, 0) := by
    have g : ContDiffAt ℝ 3 (uncurry fun (y : P × ℝ × ℝ) (x : ℝ × ℝ) => f (y.1, x)) ((t, 0), 0) :=
      ContDiffAt.comp ((t, 0), 0) (g := f) (f := fun q : (P × ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.2)) (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) (by fun_prop)
    exact ContDiffAt.fderiv (n := 3) (m := 2) g contDiffAt_snd (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s : P => fderiv ℝ (fun x : ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => f (s, x)) x) 0) t :=
    ContDiffAt.fderiv (n := 2) (m := 1) (f := fun (s : P) (x : ℝ × ℝ) => fderiv ℝ (fun x : ℝ × ℝ => f (s, x)) x) (g := fun _ => 0) h1 contDiffAt_const (by norm_num)
  have h3 : ContinuousAt (fun s : P => articleBridgeMiddleGraphHessian fun x y => f (s, (x, y))) t := h2.continuousAt
  unfold articleBridgeMiddleGraphTraceFreeCoefficient
  exact (((h3.clm_apply continuousAt_const).clm_apply continuousAt_const).sub ((h3.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 2


end Steklov.Realization.Analytic
