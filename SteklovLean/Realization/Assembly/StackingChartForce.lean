module

public import SteklovLean.Realization.Analytic.HalfCollarForce
public import SteklovLean.Realization.Assembly.StackingProfileForce

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # The charts of the collars of the stackings are locally one function of continuous data

`IsCollarGraph`: the explicit chart of the collar of one end of a bridge. `stacking_collar_charts`: these charts exist for every member of the
family and are charts of the surface with the estimates of the operator. `stacking_collar_family`: for every continuous family of phases and
heights they are locally one function of the data `collarVector` and the point. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.InitialError
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

local notation "Pl" => ℝ × ℝ

/-- `Z` is the explicit chart of the collar of the bridge `(i, j)` on the side `sign`, with the middle graph `B`. -/
def IsCollarGraph (W : Pl → Pl) (C : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ) (B : ℝ → ℝ → ℝ)
    (Z : ℂ → ExteriorAmbient) : Prop :=
  let θ := stackingPhysicalAngle n m v z i j
  let p := heightCentre v q τ z i j
  ∃ (Φ : ℂ → ℂ) (f : Pl → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), StackCollarForm cutBump C τ θ p f ξ Φ H ∧
    StackCollarData (1 / 20) C τ θ p (heightSheets v q τ z (stackSide i sign)) (stackBase (stackingPhysicalAngle n m v z) (m + 2) (Real.sqrt τ) (stackSide i sign)) B (heightGap W v q τ z i j) sign Φ f ξ H ∧
    ∀ y, Z y = endpoint (normalPhase (4 / 5) (markPoint (4 / 5) θ.toReal (Φ y)), H (Φ y))

/-- The graph of the outer sheet at the bridge `(i, j)` on the side `sign`. -/
def IsOuterGraph (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ) (o : Pl → ℝ) : Prop :=
  ∃ g₀ : Pl → stackCylinder, stackSheetGraph (stackingPhysicalAngle n m v z i j) (heightCentre v q τ z i j).1 (heightCentre v q τ z i j).2 (Real.sqrt τ) (heightSheets v q τ z (stackSide i sign))
    (stackBase (stackingPhysicalAngle n m v z) (m + 2) (Real.sqrt τ) (stackSide i sign)) g₀ o

theorem isStackProfile_of_collar {W : Pl → Pl} {C κ' d r₀ A β q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {i : ℕ} {j : Fin (stackingHeightSourceCount n i)} {sign : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : bridgeGraph W κ' d r₀ A β v q τ z i j B) {outer : ℝ → Pl → ℝ} (ho : IsOuterGraph v q τ z i j sign (outer sign)) {Φ ξ : ℂ → ℂ} {f : Pl → ℝ} {H : ℂ → ℝ}
    (D : StackCollarData (1 / 20) C τ (stackingPhysicalAngle n m v z i j) (heightCentre v q τ z i j) (heightSheets v q τ z (stackSide i sign))
      (stackBase (stackingPhysicalAngle n m v z) (m + 2) (Real.sqrt τ) (stackSide i sign)) B (heightGap W v q τ z i j) sign Φ f ξ H) : IsStackProfile W κ' d r₀ A β v q τ z i j sign f := by
  obtain ⟨g₀, G⟩ := ho
  obtain ⟨b1, b2, b3, -⟩ := D
  exact ⟨B, outer, g₀, hB, G, b1, b2 outer g₀ G, b3⟩

theorem turn_toReal (θ : ℝ) : Collar.turn ((θ : Real.Angle).toReal) = Collar.turn θ := by
  unfold Collar.turn
  rw [Real.Angle.coe_toReal]

/-- **The charts of the collars are locally one function** of the data of the plateau, the data of the sheet and the point. -/
theorem stacking_collar_family {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : 0 < i ∧ i < m + 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m) (j) (sign : ℝ), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ContinuousOn (fun x => collarVector v q τ i (stackSide i sign) j (z x)) s ∧
        ∀ Z : X → ℂ → ExteriorAmbient, (∀ x ∈ s, ∃ (B : ℝ → ℝ → ℝ) (outer : ℝ → Pl → ℝ), bridgeGraph W κ' d r₀ A β v q τ (z x) i j B ∧ IsOuterGraph v q τ (z x) i j sign (outer sign) ∧ IsCollarGraph W C v q τ (z x) i j sign B (Z x)) →
          ∀ x₀ ∈ s, ∀ w₀ ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖w₀‖ → ‖w₀‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) →
            LocalProfile s (fun x => collarVector v q τ i (stackSide i sign) j (z x)) Z x₀ w₀ := by
  obtain ⟨r, hr⟩ := exists_tubeRadius
  obtain ⟨κ, hκ, prof⟩ := stack_profile_local hW n m hd hr i hi
  refine ⟨κ, hκ, fun κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  have hr0 := hr.pos
  filter_upwards [prof κ' A r₀ β q hκ' hr₀ hq hq1, root_log_small (show 0 < min (r / 8) (1 / (80 * C)) by positivity), self_mem_nhdsWithin] with τ prof sml ht v X _ s z j sign hz adm
  change 0 < τ at ht
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨a1, a2, -⟩ := sml
  have e1 := a1.trans (min_le_left _ _)
  have e2 := a2.trans (min_le_right _ _)
  have small : C * (τ * |Real.log τ|) ≤ Real.sqrt τ / 80 := by
    rw [le_div_iff₀ (by positivity)] at e2
    have h1 : C * (τ * |Real.log τ|) = Real.sqrt τ * |Real.log τ| * C * Real.sqrt τ := by linear_combination (-C * |Real.log τ|) * Real.mul_self_sqrt ht.le
    rw [h1]
    have := mul_le_mul_of_nonneg_right (show Real.sqrt τ * |Real.log τ| * C ≤ 1 / 80 by linarith) s0.le
    linarith
  have sr : 7 * Real.sqrt τ < r := by linarith
  obtain ⟨cL, pr, prof⟩ := prof v s z j sign hz adm
  refine ⟨cL, fun Z hZ x₀ hx₀ w₀ h0 l0 l1 => ?_⟩
  have all (x : X) : ∃ (f : Pl → ℝ) (Φ ξ : ℂ → ℂ) (H : ℂ → ℝ), x ∈ s → IsStackProfile W κ' d r₀ A β v q τ (z x) i j sign f ∧ IsTubeCollar (Real.sqrt τ) (heightCentre v q τ (z x) i j) (pull f) Φ ξ H ∧
      ∀ y ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) →
        Z x y = Collar.turn (heightAngle v (z x) i j) (endpoint (halfPhase (4 / 5) 0 (Φ y), H (Φ y))) := by
    by_cases hx : x ∈ s
    · obtain ⟨B, outer, hB, ho, Φ, f, ξ, H, F, D, eZ⟩ := hZ x hx
      obtain ⟨H₁, T, eT⟩ := tubeCollar_of_form hr ht small sr (pr x hx) F D
      exact ⟨f, Φ, ξ, H₁, fun _ => ⟨isStackProfile_of_collar hB ho D, T, fun y y0 y1 y2 => by
        rw [eZ, eT y y0 y1 y2, ← turn_toReal (heightAngle v (z x) i j)]; rfl⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose f Φ ξ H all using all
  let k := stackSide i sign
  let L : X → CollarVector n m i k := fun x => collarVector v q τ i k j (z x)
  obtain ⟨T, cT, ev⟩ := stack_collar_local (pr := vectorCentre n m i k) (L := L) (f := fun x => pull (f x)) (Φ := Φ) (ξ := ξ) (H := H) hr.tube (fun v hv => (hr.ends 0 v hv).1) s0 sr hx₀ (cL x₀ hx₀)
    (vectorCentre n m i k).contDiff (pr x₀ hx₀) (fun x hx => (all x hx).2.1) (fun w w0 w1 w2 => prof f (fun x hx => (all x hx).1) x₀ hx₀ w w0 (by linarith) (by linarith)) h0 l0 l1
  have ca : ContDiff ℝ 6 fun y : CollarVector n m i k × ℂ => y.1.1.2.2.1 (.inl j) := by fun_prop
  refine ⟨fun y => Collar.turn (y.1.1.2.2.1 (.inl j)) (T y), ContDiffAt.comp (L x₀, w₀) (g := fun y : ℝ × ExteriorAmbient => Collar.turn y.1 y.2) (f := fun y : CollarVector n m i k × ℂ => (y.1.1.2.2.1 (.inl j), T y))
    (turn_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))) (ca.contDiffAt.prodMk cT), ?_⟩
  have up : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), ‖y.2‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) := ((continuousAt_snd (p := (x₀, w₀))).norm.eventually (gt_mem_nhds l1)).filter_mono nhdsWithin_le_nhds
  have dn : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y.2‖ := ((continuousAt_snd (p := (x₀, w₀))).norm.eventually (lt_mem_nhds l0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev, up, dn, eventually_mem_nhdsWithin] with y h1 h2 h3 hy
  rw [(all y.1 hy.1).2.2 y.2 hy.2 h3 h2, h1]
  rfl

theorem cutBump_range (r : ℝ) (h : cutBump r ≠ 0) : 2 / 3 ≤ r ∧ r ≤ 3 / 2 := by
  have m : r ∈ support cutBump := h
  rw [cutBump.support_eq, mem_ball, Real.dist_eq] at m
  obtain ⟨h1, h2⟩ := abs_lt.mp m
  change -(1 / 4 : ℝ) < _ at h1
  change _ < (1 / 4 : ℝ) at h2
  constructor <;> linarith


end SteklovLean.Realization.Assembly
