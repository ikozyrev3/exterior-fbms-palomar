module

public import SteklovLean.Realization.Assembly.SheetReads
public import SteklovLean.Realization.Nonlinear.SheetPatchError

@[expose] public section

/-! **The scale near the centres of a sheet.** A function on the sheet that is locally Lipschitz with the constant `Λ λ(t)` and at most `K₀ h λ` on the cut circles of radius `h` is at most `K ϱ λ(t)` at the distance `ϱ` from the centre. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_b0f4f12b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ


/-- A continuous function with local slope at most `L` grows at most with the slope `L`. -/
theorem le_of_local_slope {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b) (cont : ContinuousOn f (Icc a b)) (loc : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] x, f y ≤ f x + L * (y - x)) : f b ≤ f a + L * (b - a) := by
  have inner : ∀ a' ∈ Ioo a b, f b ≤ f a' + L * (b - a') := by
    intro a' ha
    let s : Set ℝ := {y | f y ≤ f a' + L * (y - a')}
    have cont' : ContinuousOn f (Icc a' b) := cont.mono (Icc_subset_Icc_left ha.1.le)
    have cl : IsClosed (s ∩ Icc a' b) := by
      have c2 : ContinuousOn (fun y => f a' + L * (y - a')) (Icc a' b) := by fun_prop
      have k := isClosed_Icc.isClosed_le cont' c2
      convert k using 1
      ext y; exact and_comm
    refine cl.Icc_subset_of_forall_exists_gt (show f a' ≤ f a' + L * (a' - a') by simp) (fun x hx y hy => ?_) (right_mem_Icc.mpr ha.2.le)
    have x1 : x ∈ Ioo a b := ⟨ha.1.trans_le hx.2.1, hx.2.2⟩
    obtain ⟨z, z1, z2⟩ := ((loc x x1).and (Ioc_mem_nhdsGT hy)).exists
    refine ⟨z, ?_, z2⟩
    have h1 : f x ≤ f a' + L * (x - a') := hx.1
    change f z ≤ f a' + L * (z - a')
    linarith
  have t1 : Tendsto (fun a' => f a' + L * (b - a')) (𝓝[>] a) (𝓝 (f a + L * (b - a))) := by
    have k : ContinuousWithinAt (fun a' => f a' + L * (b - a')) (Icc a b) a := (cont a (left_mem_Icc.mpr hab.le)).add (by fun_prop)
    exact k.tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))
  exact ge_of_tendsto t1 (by filter_upwards [Ioo_mem_nhdsGT hab] with a' h using inner a' h)

/-- The Lipschitz bound of `SheetError` for a function `f` on the sheet. -/
def SheetLipschitz (T : ReferenceSheet) (R Λ : ℝ) (f : Pl → ℝ) : Prop :=
  let O := openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF)
  ∀ p ∈ O, ∀ p' ∈ O, segment ℝ p p' ⊆ O → ∀ s, IsScaleAt (sheetTau T.tF) (mixAngle T.θF T.θH) s p → 400 * dist p p' ≤ s → |f p - f p'| ≤ Λ * (filledDoublingScale T.d p.1 * dist p p')

/-- **Integration along a segment** in the closed sheet with open interior part. -/
theorem SheetLipschitz.along {T : ReferenceSheet} {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ) {f : Pl → ℝ} (h : SheetLipschitz T R Λ f) (cont : ContinuousOn f (closedOutside T R)) {x y : Pl} {l : ℝ} (hx : x ∈ closedOutside T R) (hy : y ∈ closedOutside T R)
    (op : ∀ s ∈ Ioo (0 : ℝ) 1, x + s • (y - x) ∈ openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF)) (hl : ∀ s ∈ Ioo (0 : ℝ) 1, filledDoublingScale T.d (x + s • (y - x)).1 ≤ l) : f y ≤ f x + Λ * (l * dist x y) := by
  let O := openSheet (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF)
  let γ : ℝ → Pl := fun s => x + s • (y - x)
  have γ0 : γ 0 = x := by simp [γ]
  have γ1 : γ 1 = y := by simp [γ]
  have cγ : Continuous γ := by fun_prop
  have d (s t : ℝ) : dist (γ s) (γ t) = |s - t| * dist x y := by
    rw [dist_eq_norm, show γ s - γ t = (s - t) • (y - x) by simp only [γ]; module, norm_smul, Real.norm_eq_abs, dist_comm x y, dist_eq_norm]
  have mem : MapsTo γ (Icc 0 1) (closedOutside T R) := by
    intro s hs
    rcases hs.1.lt_or_eq with a | a
    · rcases hs.2.lt_or_eq with b | b
      · have k := op s ⟨a, b⟩
        exact ⟨le_of_lt k.1, fun j => le_of_lt (k.2 j)⟩
      · rw [b, γ1]; exact hy
    · rw [← a, γ0]; exact hx
  have k := le_of_local_slope (f := fun s => f (γ s)) (L := Λ * (l * dist x y)) one_pos (cont.comp cγ.continuousOn mem) fun s hs => ?_
  · simpa [γ0, γ1] using k
  obtain ⟨r, hr, -⟩ := exists_scaleAt (fun j => (div_pos hR (sheetScale_pos T _)).le) (op s hs)
  have near : ∀ᶠ t in 𝓝[>] s, 400 * dist (γ s) (γ t) ≤ r := by
    have c : ContinuousAt (fun t => 400 * dist (γ s) (γ t)) s := by fun_prop
    exact nhdsWithin_le_nhds ((c.eventually (gt_mem_nhds (show 400 * dist (γ s) (γ s) < r by rw [dist_self, mul_zero]; exact hr.pos))).mono fun _ h => le_of_lt h)
  filter_upwards [near, Ioo_mem_nhdsGT hs.2] with t t1 t2
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans t2.1, t2.2⟩
  have sg : segment ℝ (γ s) (γ t) ⊆ O := by
    rintro z ⟨p, q, hp, hq, pq, rfl⟩
    have e : p • γ s + q • γ t = γ (p * s + q * t) := by
      simp only [γ]
      rw [show x + (p * s + q * t) • (y - x) = (p + q) • x + (p * s + q * t) • (y - x) by rw [pq, one_smul]]
      module
    rw [e]
    exact op _ ((convex_Ioo (0 : ℝ) 1) hs ht hp hq pq)
  have b := (abs_le.mp (h (γ s) (op s hs) (γ t) (op t ht) sg r hr t1)).1
  rw [d, abs_sub_comm, abs_of_pos (show 0 < t - s by linarith [t2.1])] at b
  have m : Λ * (filledDoublingScale T.d (γ s).1 * ((t - s) * dist x y)) ≤ Λ * (l * ((t - s) * dist x y)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl s hs) (mul_nonneg (by linarith [t2.1]) dist_nonneg)) hΛ
  change f (γ t) ≤ f (γ s) + Λ * (l * dist x y) * (t - s)
  linarith

/-- The point at the distance `r` from the centre number `j` in the direction `φ`. -/
def rayPoint (T : ReferenceSheet) (j : Fin T.γ ⊕ Fin T.β) (r φ : ℝ) : Pl := (sheetTau T.tF j + r * Real.cos φ, mixAngle T.θF T.θH j + r * Real.sin φ)

theorem rayPoint_hole (T : ReferenceSheet) (j : Fin T.γ ⊕ Fin T.β) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (φ : ℝ) : holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) (rayPoint T j r φ) = r := by
  rw [holeDist_of_abs_lt]
  · change √((sheetTau T.tF j + r * Real.cos φ - sheetTau T.tF j) ^ 2 + (mixAngle T.θF T.θH j + r * Real.sin φ - mixAngle T.θF T.θH j) ^ 2) = r
    rw [add_sub_cancel_left, add_sub_cancel_left, show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq r0]
  · change |mixAngle T.θF T.θH j + r * Real.sin φ - mixAngle T.θF T.θH j| < Real.pi
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg r0]
    have := Real.abs_sin_le_one φ
    have := Real.pi_gt_three
    nlinarith [abs_nonneg (Real.sin φ)]

/-- Every point at the distance at most `1` from a centre lies on a ray, up to a turn. -/
theorem exists_ray (T : ReferenceSheet) (j : Fin T.γ ⊕ Fin T.β) (q : Pl) : ∃ (n : ℤ) (φ : ℝ), q = rayPoint T j (holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q) φ + (0, n * (2 * Real.pi)) := by
  obtain ⟨n, -, e⟩ := exists_centre_image (sheetTau T.tF j) (mixAngle T.θF T.θH j) q
  set r := holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q
  let z : ℂ := ⟨q.1 - sheetTau T.tF j, q.2 - (mixAngle T.θF T.θH j + n * (2 * Real.pi))⟩
  have nz : ‖z‖ = r := by rw [e, Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  refine ⟨n, z.arg, Prod.ext ?_ ?_⟩
  · have k := Complex.norm_mul_cos_arg z
    rw [nz] at k
    change q.1 = sheetTau T.tF j + r * Real.cos z.arg + 0
    rw [k]; change _ = _ + (q.1 - _) + 0; ring
  · have k := Complex.norm_mul_sin_arg z
    rw [nz] at k
    change q.2 = mixAngle T.θF T.θH j + r * Real.sin z.arg + n * (2 * Real.pi)
    rw [k]; change _ = _ + (q.2 - _) + _; ring

theorem scale_near (T : ReferenceSheet) {s t : ℝ} (hs : filledDoublingA T.d ≤ s) (ht : filledDoublingA T.d ≤ t) (h : s ≤ t + 1) : filledDoublingScale T.d s ≤ Real.exp 1 * filledDoublingScale T.d t := by
  have m : filledDoublingScale T.d s ≤ filledDoublingScale T.d (t + 1) := scale_mono T.pole.le T.le_half hs h
  exact m.trans (scale_add_le T.pole.le T.le_half t zero_le_one)

/-- **The scale on a ray.** -/
theorem SheetLipschitz.ray {T : ReferenceSheet} {R Λ K₀ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ) (hK₀ : 0 ≤ K₀) (H : SheetRadii T R) {f : Pl → ℝ} (h : SheetLipschitz T R Λ f) (cont : ContinuousOn f (closedOutside T R)) (j : Fin T.γ ⊕ Fin T.β)
    (cut : ∀ p ∈ closedOutside T R, holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p = sheetHole R T.tF j → f p ≤ K₀ * R) {r φ : ℝ} (r0 : sheetHole R T.tF j ≤ r) (r1 : r ≤ T.κ j)
    (up : ∀ s, 0 < s → s ≤ T.κ j → filledDoublingA T.d < (rayPoint T j s φ).1) : f (rayPoint T j r φ) ≤ Real.exp 1 * (K₀ + Λ) * (r * filledDoublingScale T.d (rayPoint T j r φ).1) := by
  have κ1 := H.one j
  have lt : 0 < filledDoublingScale T.d (sheetTau T.tF j) := sheetScale_pos T _
  have h0 : 0 < sheetHole R T.tF j := div_pos hR lt
  have rp : 0 < r := h0.trans_le r0
  have hole (s : ℝ) (s0 : 0 < s) (s1 : s ≤ T.κ j) := rayPoint_hole T j s0.le (s1.trans κ1) φ
  have tl : filledDoublingA T.d ≤ sheetTau T.tF j := by
    rcases j with j | j
    · exact (T.tF j).2
    · exact le_rfl
  have near (s t : ℝ) (s0 : 0 < s) (s1 : s ≤ T.κ j) (t0 : 0 < t) (t1 : t ≤ T.κ j) : filledDoublingScale T.d (rayPoint T j s φ).1 ≤ Real.exp 1 * filledDoublingScale T.d (rayPoint T j t φ).1 := by
    refine scale_near T (up s s0 s1).le (up t t0 t1).le ?_
    change sheetTau T.tF j + s * Real.cos φ ≤ sheetTau T.tF j + t * Real.cos φ + 1
    have := abs_le.mp (Real.abs_cos_le_one φ)
    nlinarith
  have base : filledDoublingScale T.d (sheetTau T.tF j) ≤ Real.exp 1 * filledDoublingScale T.d (rayPoint T j r φ).1 := by
    refine scale_near T tl (up r rp r1).le ?_
    change sheetTau T.tF j ≤ sheetTau T.tF j + r * Real.cos φ + 1
    have := abs_le.mp (Real.abs_cos_le_one φ)
    nlinarith
  have mem (s : ℝ) (s0 : sheetHole R T.tF j ≤ s) (s1 : s ≤ T.κ j) : rayPoint T j s φ ∈ closedOutside T R := by
    refine ⟨(up s (h0.trans_le s0) s1).le, fun k => ?_⟩
    by_cases e : k = j
    · rw [e, hole s (h0.trans_le s0) s1]; exact s0
    · exact ((H.above k).trans (H.sep j k (Ne.symm e) _ (by rw [hole s (h0.trans_le s0) s1]; exact s1))).le
  have c := cut _ (mem _ le_rfl (r0.trans r1)) (hole _ h0 (r0.trans r1))
  have R1 : R ≤ Real.exp 1 * (r * filledDoublingScale T.d (rayPoint T j r φ).1) := by
    have e : R = sheetHole R T.tF j * filledDoublingScale T.d (sheetTau T.tF j) := (div_mul_cancel₀ R lt.ne').symm
    calc R = sheetHole R T.tF j * filledDoublingScale T.d (sheetTau T.tF j) := e
      _ ≤ r * (Real.exp 1 * filledDoublingScale T.d (rayPoint T j r φ).1) := mul_le_mul r0 base lt.le rp.le
      _ = _ := by ring
  have d : dist (rayPoint T j (sheetHole R T.tF j) φ) (rayPoint T j r φ) ≤ r := by
    rw [Prod.dist_eq]
    have key (a x : ℝ) (hx : |x| ≤ 1) : dist (a + sheetHole R T.tF j * x) (a + r * x) ≤ r := by
      rw [Real.dist_eq, show a + sheetHole R T.tF j * x - (a + r * x) = -((r - sheetHole R T.tF j) * x) by ring, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg x]
    exact max_le (key _ _ (Real.abs_cos_le_one φ)) (key _ _ (Real.abs_sin_le_one φ))
  have pt (s : ℝ) : rayPoint T j (sheetHole R T.tF j) φ + s • (rayPoint T j r φ - rayPoint T j (sheetHole R T.tF j) φ) = rayPoint T j (sheetHole R T.tF j + s * (r - sheetHole R T.tF j)) φ := by
    refine Prod.ext ?_ ?_
    · change sheetTau T.tF j + sheetHole R T.tF j * Real.cos φ + s * (sheetTau T.tF j + r * Real.cos φ - (sheetTau T.tF j + sheetHole R T.tF j * Real.cos φ)) = sheetTau T.tF j + (sheetHole R T.tF j + s * (r - sheetHole R T.tF j)) * Real.cos φ
      ring
    · change mixAngle T.θF T.θH j + sheetHole R T.tF j * Real.sin φ + s * (mixAngle T.θF T.θH j + r * Real.sin φ - (mixAngle T.θF T.θH j + sheetHole R T.tF j * Real.sin φ)) = mixAngle T.θF T.θH j + (sheetHole R T.tF j + s * (r - sheetHole R T.tF j)) * Real.sin φ
      ring
  rcases r0.eq_or_lt with e | r0'
  · rw [← e]
    rw [← e] at R1
    refine c.trans ?_
    have l0 : 0 ≤ sheetHole R T.tF j * filledDoublingScale T.d (rayPoint T j (sheetHole R T.tF j) φ).1 := mul_nonneg h0.le (sheetScale_pos T _).le
    calc K₀ * R ≤ K₀ * (Real.exp 1 * (sheetHole R T.tF j * filledDoublingScale T.d (rayPoint T j (sheetHole R T.tF j) φ).1)) := mul_le_mul_of_nonneg_left R1 hK₀
      _ ≤ _ := by have := mul_nonneg (mul_nonneg (Real.exp_pos 1).le hΛ) l0; linarith
  have inn (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : sheetHole R T.tF j < sheetHole R T.tF j + s * (r - sheetHole R T.tF j) ∧ sheetHole R T.tF j + s * (r - sheetHole R T.tF j) ≤ T.κ j := by
    have := mul_pos hs.1 (sub_pos.mpr r0')
    have := mul_le_mul_of_nonneg_right hs.2.le (sub_pos.mpr r0').le
    constructor <;> linarith
  have a := h.along hR hΛ cont (mem _ le_rfl (r0.trans r1)) (mem r r0 r1) (l := Real.exp 1 * filledDoublingScale T.d (rayPoint T j r φ).1) (fun s hs => by
    rw [pt]
    obtain ⟨i1, i2⟩ := inn s hs
    refine ⟨up _ (h0.trans i1) i2, fun k => ?_⟩
    by_cases e : k = j
    · rw [e, hole _ (h0.trans i1) i2]; exact i1
    · exact (H.above k).trans (H.sep j k (Ne.symm e) _ (by rw [hole _ (h0.trans i1) i2]; exact i2))) (fun s hs => by
    rw [pt]
    obtain ⟨i1, i2⟩ := inn s hs
    exact near _ _ (h0.trans i1) i2 rp r1)
  have l1 : 0 ≤ Real.exp 1 * filledDoublingScale T.d (rayPoint T j r φ).1 := mul_nonneg (Real.exp_pos 1).le (sheetScale_pos T _).le
  calc f (rayPoint T j r φ) ≤ K₀ * (Real.exp 1 * (r * filledDoublingScale T.d (rayPoint T j r φ).1)) + Λ * (Real.exp 1 * filledDoublingScale T.d (rayPoint T j r φ).1 * r) :=
        a.trans (add_le_add (c.trans (mul_le_mul_of_nonneg_left R1 hK₀)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d l1) hΛ))
    _ = _ := by ring

/-- **The scale near a centre of the sheet**, at every point of the closed sheet. -/
theorem SheetLipschitz.centre {T : ReferenceSheet} {R Λ K₀ : ℝ} (hR : 0 < R) (hΛ : 0 ≤ Λ) (hK₀ : 0 ≤ K₀) (H : SheetRadii T R) {f : Pl → ℝ} (h : SheetLipschitz T R Λ f) (cont : ContinuousOn f (closedOutside T R)) (per : ∀ (q : Pl) (n : ℤ), f (q + (0, n * (2 * Real.pi))) = f q) (j : Fin T.γ ⊕ Fin T.β)
    (cut : ∀ p ∈ closedOutside T R, holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p = sheetHole R T.tF j → f p ≤ K₀ * R) {q : Pl} (hq : q ∈ closedOutside T R) (hj : holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q ≤ T.κ j) :
    f q ≤ Real.exp 1 * (K₀ + Λ) * (holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q * filledDoublingScale T.d q.1) := by
  have r0 := hq.2 j
  obtain ⟨n, φ, e⟩ := exists_ray T j q
  have q1 := hq.1
  set r := holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q
  have h0 : 0 < sheetHole R T.tF j := div_pos hR (sheetScale_pos T _)
  have rp : 0 < r := h0.trans_le r0
  have e1 : q.1 = (rayPoint T j r φ).1 := by rw [e]; exact add_zero _
  have ef : f q = f (rayPoint T j r φ) := by rw [e]; exact per _ n
  rw [ef, e1]
  rw [e1] at q1
  have full : (∀ s, 0 < s → s ≤ T.κ j → filledDoublingA T.d < (rayPoint T j s φ).1) → f (rayPoint T j r φ) ≤ Real.exp 1 * (K₀ + Λ) * (r * filledDoublingScale T.d (rayPoint T j r φ).1) := fun up => h.ray hR hΛ hK₀ H cont j cut r0 hj up
  rcases j with j | j
  · refine full fun s s0 s1 => ?_
    change _ < (T.tF j).val + s * Real.cos φ
    have := H.far j
    have := abs_le.mp (Real.abs_cos_le_one φ)
    nlinarith
  have q1' : filledDoublingA T.d ≤ filledDoublingA T.d + r * Real.cos φ := q1
  have cn : 0 ≤ Real.cos φ := by
    by_contra k
    nlinarith [not_le.mp k]
  rcases cn.eq_or_lt with c0 | c0
  swap
  · refine full fun s s0 s1 => ?_
    change _ < filledDoublingA T.d + s * Real.cos φ
    have := mul_pos s0 c0
    linarith
  have sn : Real.sin φ ≠ 0 := fun k => by have := Real.cos_sq_add_sin_sq φ; rw [k, ← c0] at this; norm_num at this
  obtain ⟨σ, hσ, σp⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * Real.sin φ < 0 := by
    rcases lt_or_gt_of_ne sn with k | k
    · exact ⟨1, abs_one, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  have cos_pos : ∀ ε ∈ Ioo (0 : ℝ) 1, 0 < Real.cos (φ + σ * ε) := by
    intro ε hε
    rw [Real.cos_add, ← c0, zero_mul, zero_sub]
    have sε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_gt_three])
    have : Real.sin (σ * ε) = σ * Real.sin ε := by
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, Real.sin_neg]
    rw [this]
    nlinarith
  have cr : Continuous fun ε : ℝ => rayPoint T (.inr j) r (φ + σ * ε) := by unfold rayPoint; fun_prop
  have z0 : rayPoint T (.inr j) r (φ + σ * 0) = rayPoint T (.inr j) r φ := by rw [mul_zero, add_zero]
  have mem0 : rayPoint T (.inr j) r φ ∈ closedOutside T R := by
    refine ⟨q1, fun k => ?_⟩
    have hh := rayPoint_hole T (.inr j) rp.le (hj.trans (H.one _)) φ
    by_cases ee : k = .inr j
    · rw [ee, hh]; exact r0
    · exact ((H.above k).trans (H.sep _ k (Ne.symm ee) _ (by rw [hh]; exact hj))).le
  have memε : ∀ ε ∈ Ioo (0 : ℝ) 1, rayPoint T (.inr j) r (φ + σ * ε) ∈ closedOutside T R := by
    intro ε hε
    refine ⟨?_, fun k => ?_⟩
    · change _ ≤ filledDoublingA T.d + r * Real.cos (φ + σ * ε)
      have := mul_pos rp (cos_pos ε hε)
      linarith
    have hh := rayPoint_hole T (.inr j) rp.le (hj.trans (H.one _)) (φ + σ * ε)
    by_cases ee : k = .inr j
    · rw [ee, hh]; exact r0
    · exact ((H.above k).trans (H.sep _ k (Ne.symm ee) _ (by rw [hh]; exact hj))).le
  have t0 : Tendsto (fun ε : ℝ => rayPoint T (.inr j) r (φ + σ * ε)) (𝓝[>] 0) (𝓝[closedOutside T R] (rayPoint T (.inr j) r φ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, by filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using memε ε hε⟩
    have := cr.tendsto 0
    rw [z0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 := (cont _ mem0).tendsto.comp t0
  have cs : Continuous fun t : ℝ => filledDoublingScale T.d t := by unfold filledDoublingScale; fun_prop
  have t2 : Tendsto (fun ε : ℝ => Real.exp 1 * (K₀ + Λ) * (r * filledDoublingScale T.d (rayPoint T (.inr j) r (φ + σ * ε)).1)) (𝓝[>] 0) (𝓝 (Real.exp 1 * (K₀ + Λ) * (r * filledDoublingScale T.d (rayPoint T (.inr j) r φ).1))) := by
    have c : Continuous fun ε : ℝ => Real.exp 1 * (K₀ + Λ) * (r * filledDoublingScale T.d (rayPoint T (.inr j) r (φ + σ * ε)).1) := continuous_const.mul (continuous_const.mul (cs.comp (continuous_fst.comp cr)))
    have := c.tendsto 0
    rw [z0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  refine h.ray hR hΛ hK₀ H cont _ cut r0 hj fun s s0 s1 => ?_
  change _ < filledDoublingA T.d + s * Real.cos (φ + σ * ε)
  have := mul_pos s0 (cos_pos ε hε)
  linarith


end Steklov.Realization.Nonlinear
