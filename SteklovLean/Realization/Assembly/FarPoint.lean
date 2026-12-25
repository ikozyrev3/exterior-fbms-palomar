module

public import SteklovLean.Realization.Assembly.PiecesFromCuts

@[expose] public section

/-! **A point far out has one preimage.** `exists_one_preimage`: if the sheets go to infinity and are injective and disjoint far out, then a point far out on a sheet is reached by no neck and by no other point of the sheets. `exists_piecesOn_far`: `PiecesOn` from the cuts, the charts with edge, the rims and the behaviour far out. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_35a0ceea_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The sheets go to infinity, uniformly. -/
def SheetsFar {I : Type} (T : I → ReferenceSheet) (R : ℝ) (X : I → Pl → ExteriorAmbient) : Prop := ∀ K : ℝ, ∃ B : ℝ, ∀ i, ∀ q ∈ closedOutside (T i) R, B ≤ q.1 → K ≤ ‖X i q‖

/-- Far out the sheets are injective up to the period, and disjoint. -/
def SheetsApart {I : Type} (X : I → Pl → ExteriorAmbient) : Prop := ∃ B : ℝ, ∀ i i' q q', B ≤ q.1 → B ≤ q'.1 → X i q = X i' q' → i = i' ∧ SamePoint q q'

theorem mem_closedOutside_far {T : ReferenceSheet} {R : ℝ} : ∃ B : ℝ, ∀ q : Pl, B ≤ q.1 → q ∈ closedOutside T R := by
  obtain ⟨B, hB⟩ := (finite_range fun j => sheetTau (β := T.β) T.tF j + sheetHole R T.tF j).bddAbove
  refine ⟨max B (filledDoublingA T.d), fun q hq => ⟨(le_max_right _ _).trans hq, fun j => ?_⟩⟩
  have a : sheetTau T.tF j + sheetHole R T.tF j ≤ q.1 := (hB ⟨j, rfl⟩).trans ((le_max_left _ _).trans hq)
  refine le_trans (show sheetHole R T.tF j ≤ q.1 - sheetTau T.tF j by linarith) (Real.le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg (wrap (q.2 - mixAngle T.θF T.θH j))]

/-- **A point with one preimage.** -/
theorem exists_one_preimage {EF EH I : Type} [Finite EF] [Finite EH] [Finite I] [Nonempty I] {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ)
    (cF : ∀ e, ContinuousOn (fun y => G.pF e + G.qF e (G.YF e y)) (fullBox (SF e))) (cH : ∀ e, ContinuousOn (fun y => 0 + G.qH e (G.YH e y)) (halfBox (SH e))) (cX : ∀ i, ContinuousOn (G.X i) (closedOutside (T i) R))
    (perF : ∀ e x, G.YF e (x + (0, 2 * Real.pi)) = G.YF e x) (perX : ∀ i a b, G.X i (a, b + 2 * Real.pi) = G.X i (a, b)) (far : SheetsFar T R G.X) (apart : SheetsApart G.X) :
    ∃ i, ∃ q₀ ∈ closedOutside (T i) R, ∀ k, ∀ q ∈ pieceDomain T SF SH R k, pieceChart G k q = G.X i q₀ → k = .inr (.inr i) ∧ SamePoint q q₀ := by
  have cb (s : ℝ) (t : ℝ) : IsCompact {x : Pl | |x.1| ≤ s ∧ |x.2| ≤ t} := by
    have e : {x : Pl | |x.1| ≤ s ∧ |x.2| ≤ t} = Icc (-s) s ×ˢ Icc (-t) t := by ext x; simp only [mem_ofPred_eq, abs_le, mem_prod, mem_Icc]
    rw [e]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, inj⟩ := apart
  -- bounds of the pieces
  choose bF hbF using fun e => ((cb (SF e) 4).image_of_continuousOn (cF e)).isBounded.exists_norm_le
  choose bH hbH using fun e => ((cb (SH e) (Real.pi / 2)).image_of_continuousOn (cH e)).isBounded.exists_norm_le
  have comp (i : I) : IsCompact (closedOutside (T i) R ∩ {x : Pl | |x.1| ≤ max |filledDoublingA (T i).d| |B₀| ∧ |x.2| ≤ Real.pi}) := (cb _ _).inter_left (closedOutside_closed _ _)
  choose bX hbX using fun i => ((comp i).image_of_continuousOn ((cX i).mono inter_subset_left)).isBounded.exists_norm_le
  obtain ⟨m₁, h₁⟩ := (finite_range bF).bddAbove
  obtain ⟨m₂, h₂⟩ := (finite_range bH).bddAbove
  obtain ⟨m₃, h₃⟩ := (finite_range bX).bddAbove
  obtain ⟨B₁, far⟩ := far (max m₁ (max m₂ m₃) + 1)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨B₂, out⟩ := mem_closedOutside_far (T := T i) (R := R)
  set q₀ : Pl := (max B₀ (max B₁ B₂), 0)
  have m0 : q₀ ∈ closedOutside (T i) R := out _ ((le_max_right _ _).trans (le_max_right _ _))
  have big := far i q₀ m0 ((le_max_left _ _).trans (le_max_right _ _))
  have n₁ : m₁ < ‖G.X i q₀‖ := by linarith [le_max_left m₁ (max m₂ m₃)]
  have n₂ : m₂ < ‖G.X i q₀‖ := by linarith [le_max_left m₂ m₃, le_max_right m₁ (max m₂ m₃)]
  have n₃ : m₃ < ‖G.X i q₀‖ := by linarith [le_max_right m₂ m₃, le_max_right m₁ (max m₂ m₃)]
  refine ⟨i, q₀, m0, ?_⟩
  rintro (e | e | i') q hq s
  · exfalso
    obtain ⟨n, hn⟩ := wrap_same q.2
    have pr : Function.Periodic (fun t => G.YF e (q.1, t)) (2 * Real.pi) := fun t => by simpa using perF e (q.1, t)
    have ey : G.YF e q = G.YF e (q.1, wrap q.2) := by
      refine Eq.trans ?_ (pr.int_mul n (wrap q.2))
      exact congrArg (G.YF e) (Prod.ext rfl hn)
    have a := hbF e _ (mem_image_of_mem _ (show ((q.1, wrap q.2) : Pl) ∈ {x : Pl | |x.1| ≤ SF e ∧ |x.2| ≤ 4} from ⟨hq, (abs_wrap_le_pi _).trans Real.pi_lt_four.le⟩))
    rw [← s] at n₁
    change m₁ < ‖G.pF e + G.qF e (G.YF e q)‖ at n₁
    rw [ey] at n₁
    exact absurd (a.trans (h₁ ⟨e, rfl⟩)) (not_le.mpr n₁)
  · exfalso
    have a := hbH e _ (mem_image_of_mem _ (show ((q.1, wrap q.2) : Pl) ∈ {x : Pl | |x.1| ≤ SH e ∧ |x.2| ≤ Real.pi / 2} from hq))
    rw [← s] at n₂
    exact absurd (a.trans (h₂ ⟨e, rfl⟩)) (not_le.mpr n₂)
  · have s : G.X i' q = G.X i q₀ := s
    rcases le_total B₀ q.1 with b | b
    · obtain ⟨rfl, k⟩ := inj i' i q q₀ b (le_max_left _ _) s
      exact ⟨rfl, k⟩
    · exfalso
      obtain ⟨n, hn⟩ := wrap_same q.2
      have pr : Function.Periodic (fun t => G.X i' (q.1, t)) (2 * Real.pi) := fun t => perX i' q.1 t
      have ey : G.X i' q = G.X i' (q.1, wrap q.2) := by
        refine Eq.trans ?_ (pr.int_mul n (wrap q.2))
        exact congrArg (G.X i') (Prod.ext rfl hn)
      have mq : ((q.1, wrap q.2) : Pl) ∈ closedOutside (T i') R := by
        refine ⟨hq.1, fun j => (hq.2 j).trans (le_of_eq (holeDist_same ?_))⟩
        exact ⟨rfl, n, hn⟩
      have a := hbX i' _ (mem_image_of_mem _ ⟨mq, abs_le_max_abs_abs hq.1 b, abs_wrap_le_pi _⟩)
      rw [← s, ey] at n₃
      exact absurd (a.trans (h₃ ⟨i', rfl⟩)) (not_le.mpr n₃)

/-- **The pieces from the cuts and the behaviour far out.** -/
theorem exists_piecesOn_far : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ ∀ (EF EH I : Type) [Finite EF] [Finite EH] [Finite I] [Nonempty I] (T : I → ReferenceSheet) (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R m : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (M : Set ExteriorAmbient),
    0 < m → 0 < R → CutsPlaced G SF SH R eF eH e₀ R₀ → G.AreEdgeCharts SF SH R m M → (∀ e x, G.YF e (x + (0, 2 * Real.pi)) = G.YF e x) → (∀ i a b, G.X i (a, b + 2 * Real.pi) = G.X i (a, b)) → (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = Y) →
    (∀ e, ∀ x ∈ halfBox (SH e), |x.2| = Real.pi / 2 → ‖0 + G.qH e (G.YH e x)‖ = 1) → (∀ i, ∀ x ∈ closedOutside (T i) R, x.1 = filledDoublingA (T i).d → ‖G.X i x‖ = 1) → SheetsFar T R G.X → SheetsApart G.X → PiecesOn G SF SH R eF eH M := by
  obtain ⟨e₀, R₀, h1, h2, H⟩ := exists_piecesOn
  refine ⟨e₀, R₀, h1, h2, ?_⟩
  intro EF EH I _ _ _ _ T G SF SH R m eF eH M hm hR cuts edge perF perX ext charts rimH rimX far apart
  refine H EF EH I T G SF SH R m eF eH M hm hR cuts edge perF perX ext charts rimH rimX (fun Y _ => ?_) ?_
  · obtain ⟨B, hB⟩ := far (‖Y‖ + 1)
    refine ⟨ball Y 1, ball_mem_nhds _ one_pos, B, fun i q hq mem => ?_⟩
    by_contra c
    have a := hB i q hq (not_le.mp c).le
    rw [mem_ball, dist_eq_norm] at mem
    have := norm_sub_norm_le (G.X i q) Y
    linarith
  · refine exists_one_preimage G SF SH R (fun e x hx => (edge.neckF e x hx).continuousWithinAt_edge) (fun e x hx => ?_) (fun i x hx => (edge.sheet i x hx.1 hx.2).continuousWithinAt_edge.mono fun _ h => h.1) perF perX far apart
    simpa only [zero_add] using (edge.neckH e x hx).continuousWithinAt_edge


end Steklov.Realization.Nonlinear
