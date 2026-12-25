module

public import SteklovLean.Realization.Analytic.MovedCharts
public import SteklovLean.Realization.Analytic.SheetContinuity
public import SteklovLean.Realization.Analytic.SheetEndForce
public import SteklovLean.Realization.Analytic.StackingLinks
public import SteklovLean.Realization.Assembly.StackingGluedForce

@[expose] public section

/-! # The charts of the sheets of the stackings depend continuously on the data

`stacking_sheet_local`: the glued sheets are given by local charts that are immersions. `stacking_moved_sheet_local`: the same for the sheets
after the identification of the domains by `moveMap`. `stacking_sheet_continuity`: the identified charts are compared on the whole sheet, up to
the edge, the holes and the end, with an error that tends to zero. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding markCoord patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.StackOuter
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The marks of a sheet are separated. -/
theorem marks_dist {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {d : ℝ} (sep : stackingPhaseMetricSeparated n m v z.2.1 d) {k : ℕ}
    (j l : stackMarks (m + 2) (stackingHeightSourceCount n) k) (ne : j ≠ l) : d < dist (stackingPhysicalAngle n m v z j.1.val.val j.2) (stackingPhysicalAngle n m v z l.1.val.val l.2) := by
  obtain ⟨⟨⟨i, hi⟩, i0, ik⟩, j⟩ := j
  obtain ⟨⟨⟨r, hr⟩, r0, rk⟩, l⟩ := l
  change i = k - 1 ∨ i = k at ik
  change r = k - 1 ∨ r = k at rk
  change 0 < i at i0
  change 0 < r at r0
  refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr⟩ (by omega) j l fun e => ne ?_
  obtain ⟨h1, h2⟩ := Sigma.mk.inj e
  subst h1
  rw [eq_of_heq h2]

/-- The holes at separated marks are disjoint. -/
theorem marks_pieces {J : Type} {d S : ℝ} {θ : J → Real.Angle} (h : ∀ j k, j ≠ k → d < dist (θ j) (θ k)) (hS : 0 < S) (h1 : 2 * S ≤ min 1 (d / 4)) :
    SheetPieces T₀ (T₀ + 2) (fun _ : J => T₀) (fun j => (θ j).toReal) (fun _ => S) fun _ => min 1 (d / 4) := by
  have d0 : 0 < d := by have := h1.trans (min_le_right _ _); linarith
  refine ⟨fun _ => hS, fun _ => h1, fun _ => min_le_left _ _, fun i j ne p hp => ?_, fun _ => by linarith, fun _ => .inl rfl, by linarith⟩
  by_contra hq
  push Not at hq
  have e (i : J) : ((p.2 - (θ i).toReal : ℝ) : Real.Angle) = (p.2 : Real.Angle) - θ i := by rw [Real.Angle.coe_sub, Real.Angle.coe_toReal]
  have b (i : J) : ‖(p.2 : Real.Angle) - θ i‖ ≤ holeDist T₀ (θ i).toReal p := by
    rw [← e]
    have := abs_wrap_le_holeDist T₀ (θ i).toReal p
    rwa [abs_wrap_eq_norm] at this
  have h2 := dist_triangle_left (θ i) (θ j) (p.2 : Real.Angle)
  rw [dist_eq_norm (p.2 : Real.Angle) (θ i), dist_eq_norm (p.2 : Real.Angle) (θ j)] at h2
  have := h i j ne
  have := (b i).trans (hp.trans (min_le_right _ _))
  have := (b j).trans (hq.trans (min_le_right _ _))
  linarith

/-- The sheet `k` with its collars. -/
def gluedSheet (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (k : ℕ) (Z : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient) : Pl → ExteriorAmbient :=
  stackChart τ (markAngle (stackingPhysicalAngle n m v z)) (heightSheets v q τ z k) Z

/-- **The glued sheets are given by local charts**, which are immersions, outside the holes and up to the edge. -/
theorem stacking_sheet_local {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ContinuousOn (fun x => stackVector v q τ (z x)) s ∧
        ∀ k ∈ Finset.Icc 1 (m + 2), ∀ Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient, (∀ x ∈ s, IsSheetCollars W κ' d r₀ A β C v q τ (z x) k (Z x)) →
          ∀ x₀ ∈ s, ∀ q₀ : Pl, T₀ ≤ q₀.1 → (∀ l : stackMarks (m + 2) (stackingHeightSourceCount n) k, 5 / 2 * Real.sqrt τ / (4 / 5) ≤ holeDist T₀ (markAngle (stackingPhysicalAngle n m v (z x₀)) l) q₀) →
            ∃ 𝒳, IsLocalChart (𝓝[s] x₀) (fun x => stackVector v q τ (z x)) x₀ {p | T₀ ≤ p.1} (fun x => gluedSheet v q τ (z x) k (Z x)) q₀ 𝒳 := by
  obtain ⟨κ, hκ, fam⟩ := stacking_sheet_family hW n m hd
  refine ⟨κ, hκ, fun κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  obtain ⟨C₂, hC₂, cmp⟩ := stacking_chart_comparison n m (α := 0) (δ := 0) le_rfl zero_le_one le_rfl zero_lt_one hd hC.le
  filter_upwards [fam κ' A r₀ β q C hκ' hr₀ hq hq1 hC, cmp, root_log_small (show 0 < min 1 (d / 4) / 10 by positivity), self_mem_nhdsWithin] with τ fam cmp sml ht v X _ s z hz adm
  change 0 < τ at ht
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨cL, fam⟩ := fam v s z hz adm
  refine ⟨cL, fun k hk Z hZ x₀ hx₀ q₀ h0 far => ?_⟩
  have cmp (x) (hx : x ∈ s) := cmp v q (z x) hq hq1 (adm x hx).1 (adm x hx).2.1 (adm x hx).2.2 k hk
  obtain ⟨𝒳, c1, c2, ev⟩ := fam k hk Z hZ (fun x hx => (cmp x hx).1) x₀ hx₀ q₀ h0 fun l => by
    rw [norm_markCoord]
    have := far l
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  let θ := markAngle (ell := m + 2) (k := k) (stackingPhysicalAngle n m v (z x₀))
  let Sh : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℝ := fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)
  have sc := (cmp x₀ hx₀).2 (Z x₀) (fun l => (hZ x₀ hx₀ l).2) 1 (fun _ => 0) one_pos fun p hp => ⟨zero_le_one, fun j => by
    rw [one_mul]
    exact (le_of_lt (by positivity : 0 < 5 / 2 * Real.sqrt τ / (4 / 5))).trans (hp.2 j).le⟩
  have pieces : SheetPieces T₀ (T₀ + 2) (fun _ => T₀) θ Sh fun _ => min 1 (d / 4) :=
    marks_pieces (θ := fun l : stackMarks (m + 2) (stackingHeightSourceCount n) k => stackingPhysicalAngle n m v (z x₀) l.1.val.val l.2) (marks_dist (adm x₀ hx₀).2.1) (by positivity) (by
      have := sml.1
      have : 0 < min 1 (d / 4) := by positivity
      linarith)
  have cl : q₀ ∈ closure (openSheet T₀ (fun _ => T₀) θ Sh) := mem_closure_openSheet pieces h0 far
  have slice : ∀ᶠ p in 𝓝[{p : Pl | T₀ ≤ p.1}] q₀, gluedSheet v q τ (z x₀) k (Z x₀) p = 𝒳 (stackVector v q τ (z x₀), p) := ev.curry.self_of_nhdsWithin hx₀
  have c3 : ContDiffAt ℝ 6 (fun p => 𝒳 (stackVector v q τ (z x₀), p)) q₀ := ContDiffAt.comp q₀ (g := 𝒳) (f := fun p => (stackVector v q τ (z x₀), p)) c1 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨𝒳, c1.of_le (by norm_num), ?_, (articleAuxiliaryRadialOmegaAmbient_contDiffAt _ c2).of_le (WithTop.coe_le_coe.mpr le_top), ev⟩
  exact sheet_immersion (α := 0) (δ := 0) (by norm_num) (by norm_num) (Real.artanh_nonneg (by norm_num)) le_rfl (by positivity) sc cl (c3.of_le (by norm_num)) (slice.filter_mono (nhdsWithin_mono _ fun p hp => hp.1.le))

theorem stackSheetShift_continuous (w₀ : StackingFinitePhases n m) (i : Fin (m + 2)) : Continuous fun w : StackingFinitePhases n m => stackSheetShift w₀ w i := by
  refine continuous_pi fun j => ?_
  match j with
  | .inl j => exact j.elim0
  | .inr j =>
    refine continuous_const.prodMk (Continuous.sub ?_ continuous_const)
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

/-- The points outside the holes at the phases `w₀` go to the points outside the holes at the phases `w`. -/
theorem moved_outside {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {w₀ : StackingFinitePhases n m} {z : StackingNormalizedHeightInput n m} {i : Fin (m + 2)} {ρ S : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hS : S ≤ ρ)
    (sm : SmallMove ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ z.2.1 i) 0) (ap : MovesApart ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i))) {p : Pl}
    (hp : ∀ j, S ≤ holeDist T₀ (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i) j) p) (l : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1)) :
    S ≤ holeDist T₀ (markAngle (stackingPhysicalAngle n m v z) l) (moveMap ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ z.2.1 i) 0 p) := by
  obtain ⟨j, rfl⟩ := (holeMark n m i).surjective l
  rw [← stackAngles_holeMark, ← holeDist_congr_angle (stackShift_angle v w₀ z.2.1 i j)]
  by_contra h
  push Not at h
  have o := (sm.outside hρ (by linarith [Real.pi_gt_three]) ap (fun _ => by simp) (fun _ => by simp only [Pi.zero_apply, add_zero, one_mul]; linarith [Real.pi_gt_three]) (.inr j) (h.le.trans hS) p).mp (by
    simp only [Pi.zero_apply, add_zero, one_mul]
    exact le_of_eq (congrArg (fun a => holeDist a _ _) (add_zero _)))
  exact absurd (hp (.inr j)) (not_le.mpr (o.trans_lt h))

/-- The edge moves along itself. -/
theorem stack_edgeMoves (w₀ w : StackingFinitePhases n m) (i : Fin (m + 2)) (ρ : ℝ) : EdgeMoves T₀ ρ (fun _ => T₀) (stackSheetShift w₀ w i) := fun j =>
  match j with
  | .inr _ => .inl ⟨rfl, rfl⟩
  | .inl j => j.elim0

/-- The sheet `i + 1` on the domain of the phases `w₀`. -/
def movedSheet (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ ρ : ℝ) (w₀ : StackingFinitePhases n m) (z : StackingNormalizedHeightInput n m) (i : Fin (m + 2))
    (Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient) (p : Pl) : ExteriorAmbient :=
  gluedSheet v q τ z (i.val + 1) Z (moveMap ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ z.2.1 i) 0 p)

/-- The data on which the charts of the moved sheets depend. -/
def movedVector (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (w₀ : StackingFinitePhases n m) (i : Fin (m + 2)) (z : StackingNormalizedHeightInput n m) :
    StackVector n m × (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ × ℝ) × (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) := (stackVector v q τ z, stackSheetShift w₀ z.2.1 i, 0)

/-- **The moved sheets are given by local charts** on the closed sheet of the phases `w₀`. -/
theorem stacking_moved_sheet_local {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ∀ (i : Fin (m + 2)) (w₀ : StackingFinitePhases n m), let c := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)
          MovesApart ρ (fun _ => T₀) c → (∀ x ∈ s, SmallMove ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0) →
          ContinuousOn (fun x => movedVector v q τ w₀ i (z x)) s ∧
          ∀ Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient, (∀ x ∈ s, IsSheetCollars W κ' d r₀ A β C v q τ (z x) (i.val + 1) (Z x)) →
            ∀ x₀ ∈ s, ∀ q₀ ∈ closedSheet T₀ (fun _ => T₀) c (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)),
              ∃ 𝒳, IsLocalChart (𝓝[s] x₀) (fun x => movedVector v q τ w₀ i (z x)) x₀ {p | T₀ ≤ p.1} (fun x => movedSheet v q τ ρ w₀ (z x) i (Z x)) q₀ 𝒳 := by
  obtain ⟨κ, hκ, fam⟩ := stacking_sheet_local hW n m hd
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  have hπ : 2 * ρ < Real.pi := by linarith [Real.pi_gt_three]
  filter_upwards [fam κ' A r₀ β q C hκ' hr₀ hq hq1 hC, root_log_small (show 0 < ρ / 4 by positivity)] with τ fam sml v X _ s z hz adm i w₀ c ap sm
  have a2 := sml.1
  obtain ⟨cL, fam⟩ := fam v s z hz adm
  have hk : i.val + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let N : X → (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ × ℝ) × (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) := fun x => (stackSheetShift w₀ (z x).2.1 i, 0)
  have cN : ContinuousOn N s := (((stackSheetShift_continuous w₀ i).comp (continuous_fst.comp continuous_snd)).comp_continuousOn hz).prodMk continuousOn_const
  have half (x) (hx : x ∈ s) (p : Pl) : T₀ ≤ (moveMap ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0 p).1 ↔ T₀ ≤ p.1 := (sm x hx).half_plane hρ (stack_edgeMoves w₀ (z x).2.1 i ρ) p
  refine ⟨cL.prodMk cN, fun Z hZ x₀ hx₀ q₀ hq₀ => ?_⟩
  obtain ⟨𝒳, h𝒳⟩ := fam (i.val + 1) hk Z hZ x₀ hx₀ (moveMap ρ (fun _ => T₀) c (stackSheetShift w₀ (z x₀).2.1 i) 0 q₀) ((half x₀ hx₀ q₀).mpr hq₀.1) (moved_outside hρ hρ1 (by linarith) (sm x₀ hx₀) ap hq₀.2)
  let M : ((Fin 0 ⊕ Fin (stackHoles n m i) → ℝ × ℝ) × (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) × Pl → Pl := fun y => moveMap ρ (fun _ => T₀) c y.1.1 y.1.2 y.2
  exact ⟨_, IsLocalChart.move (N := N) (M := M) h𝒳 ((moveMap_contDiff hρ hπ _ c).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (cN x₀ hx₀)
    (by filter_upwards [self_mem_nhdsWithin] with x hx p hp using (half x hx p).mpr hp) one_half_pos (sm x₀ hx₀).lower⟩

theorem movedSheet_periodic {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ ρ : ℝ} {w₀ : StackingFinitePhases n m} {z : StackingNormalizedHeightInput n m} {i : Fin (m + 2)}
    {Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient} (t θ : ℝ) : movedSheet v q τ ρ w₀ z i Z (t, θ + 2 * Real.pi) = movedSheet v q τ ρ w₀ z i Z (t, θ) := by
  have h1 := moveMap_periodic ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ z.2.1 i) 0 (t, θ)
  dsimp only at h1
  unfold movedSheet
  rw [h1]
  set y := moveMap ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ z.2.1 i) 0 (t, θ)
  rw [show y + (0, 2 * Real.pi) = (y.1, y.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
  exact stackChart_periodic y.1 y.2

/-- **The charts of the sheets after the identification of the domains depend continuously on the data**: on the whole sheet, up to the edge and the holes, and with the weight at the end. -/
theorem stacking_sheet_continuity {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d α δ : ℝ} (hd : 0 < d) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ∀ (i : Fin (m + 2)) (w₀ : StackingFinitePhases n m), let c := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)
          MovesApart ρ (fun _ => T₀) c → (∀ x ∈ s, SmallMove ρ (fun _ => T₀) c (stackSheetShift w₀ (z x).2.1 i) 0) →
          ∀ Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient, (∀ x ∈ s, IsSheetCollars W κ' d r₀ A β C v q τ (z x) (i.val + 1) (Z x)) →
            ∀ x₀ ∈ s, ∀ w : Pl → ℝ, (∀ p, w p ≤ 1) → ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[s] x₀,
              SheetChartComparison α δ T₀ (fun _ => T₀) c (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) (annulusRadius (4 / 5)) w K ε (movedSheet v q τ ρ w₀ (z x₀) i (Z x₀)) (movedSheet v q τ ρ w₀ (z x) i (Z x)) := by
  obtain ⟨κ, hκ, fam⟩ := stacking_moved_sheet_local hW n m hd
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  obtain ⟨_, C₂, -, hC₂, cmp⟩ := stacking_sheet_comparison n m (α := α) (δ := (1 + δ) / 2) hα hα1 (by linarith) (by linarith)
  have hπ : 2 * ρ < Real.pi := by linarith [Real.pi_gt_three]
  filter_upwards [fam ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC, cmp, root_log_small (show 0 < min (1 / 100) (ρ / 4) by positivity), self_mem_nhdsWithin] with τ fam cmp sml ht v X _ s z hz adm i w₀ c ap sm Z hZ x₀ hx₀ w hw
  change 0 < τ at ht
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨a1, -, a3⟩ := sml
  obtain ⟨a1, a2⟩ := le_min_iff.mp a1
  obtain ⟨cL, fam⟩ := fam v s z hz adm i w₀ ap sm
  have hk : i.val + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have T1 : 0 ≤ T₀ := Real.artanh_nonneg (by norm_num)
  have dist1 (θ' : ℝ) (p : Pl) (hp : T₀ + 1 ≤ p.1) : 1 ≤ holeDist T₀ θ' p := by linarith [abs_sub_le_holeDist T₀ θ' p, le_abs_self (p.1 - T₀)]
  -- at the end the charts are those of the outer sheet
  have outer (x) (hx : x ∈ s) (p : Pl) (hp : T₀ + 1 ≤ p.1) : movedSheet v q τ ρ w₀ (z x) i (Z x) p = outerSheet (4 / 5) (heightSheets v q τ (z x) (i.val + 1)) (StackOuter.cylinderPoint T₀ p) := by
    unfold movedSheet
    rw [moveMap_far hρ _ _ fun j => (by linarith : 2 * ρ ≤ 1).trans (dist1 _ p hp)]
    refine stackChart_away (fun l => (hZ x hx l).2) (by linarith) fun l => ?_
    rw [norm_markCoord]
    have := dist1 (markAngle (stackingPhysicalAngle n m v (z x)) l) p hp
    linarith
  have lam0 (t : ℝ) : 0 < annulusRadius (4 / 5) t := annulusRadius_pos (by norm_num) (by norm_num) t
  refine sheet_charts_continuity (L := fun x => movedVector v q τ w₀ i (z x)) (pure_le_nhdsWithin hx₀) (cL x₀ hx₀) hα hα1 hδ (fun j => by positivity) lam0 (by unfold annulusRadius; fun_prop) hw ?_ (fun q₀ hq₀ => ?_) fun ε hε => ?_
  · exact Eventually.of_forall fun x t θ => movedSheet_periodic t θ
  · exact fam Z hZ x₀ hx₀ q₀ hq₀
  · set E := C₂ * (τ * |Real.log τ|) with hE
    have E0 : 0 < E := by positivity
    refine ⟨max (T₀ + 2) (2 / (1 - δ) * Real.log (2 * E / ε)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx t θ D oD cD bD ht'
    have t1 := (le_max_left _ _).trans ht'
    have hv (v) (hv : v ∈ D) : T₀ + 1 ≤ t + v.1 := by
      have := bD hv
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at this
      linarith [this.1.1]
    have pp (v : ℝ × ℝ) : patchPoint t θ 1 v = (t + v.1, θ + v.2) := by simp [patchPoint]
    have a (x) (hx : x ∈ s) := (cmp v q (z x) hq hq1 (adm x hx).1 (adm x hx).2.2 (i.val + 1) hk).2 t θ D oD cD bD (by linarith) hv
    have h := ChartComparison.of_common (a x₀ hx₀) (a x hx)
    have k : 2 * E / ε ≤ Real.exp ((1 - δ) / 2 * t) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      have := (le_max_right _ _).trans ht'
      have p : 0 < (1 - δ) / 2 := by linarith
      calc Real.log (2 * E / ε) = (1 - δ) / 2 * (2 / (1 - δ) * Real.log (2 * E / ε)) := by
            have : 1 - δ ≠ 0 := by linarith
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this p.le
    rw [div_le_iff₀ hε] at k
    refine (ChartComparison.congr_both oD h (fun v hv' => ?_) fun v hv' => ?_).mono ?_
    · rw [pp]; exact outer x₀ hx₀ _ (hv v hv')
    · rw [pp]; exact outer x hx _ (hv v hv')
    · calc E * Real.exp (-((1 + δ) / 2 * t)) + E * Real.exp (-((1 + δ) / 2 * t)) = 2 * E * Real.exp (-((1 + δ) / 2 * t)) := by ring
        _ ≤ Real.exp ((1 - δ) / 2 * t) * ε * Real.exp (-((1 + δ) / 2 * t)) := mul_le_mul_of_nonneg_right k (Real.exp_pos _).le
        _ = ε * (Real.exp ((1 - δ) / 2 * t) * Real.exp (-((1 + δ) / 2 * t))) := by ring
        _ = ε * Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 2; ring


end SteklovLean.Realization.Assembly
