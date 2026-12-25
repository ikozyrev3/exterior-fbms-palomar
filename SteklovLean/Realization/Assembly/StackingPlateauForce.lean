module

public import SteklovLean.Realization.Assembly.StackingNecks

@[expose] public section

/-! # The plateaus of the stackings are locally one function of continuous data

`stacking_plateau_local`: the middle graph and the half gap of a bridge are near every point of the closed half disc, except the centre, one
function of the frame of the middle graph and the data of the half gap. The space of parameters is arbitrary. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

/-- The data of the plateau of a bridge of the interface `i`. -/
abbrev PlateauVector (n : ℕ → ℕ) (i : ℕ) : Type :=
  MiddleFrame (middlePoles (stackingHeightSourceCount n) i) × LiftedData Empty (Fin (stackingHeightSourceCount n i) ⊕ middlePoles (stackingHeightSourceCount n) i)

/-- The frame of the middle graph and the data of the half gap. -/
def plateauVector (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) : PlateauVector n i :=
  (neckFrame v q τ i j z, neckGap v q τ i j z)

/-- The plateau of the bridge `(i, j)` near one point of the family. -/
def PlateauLocal {X : Type} [TopologicalSpace X] (W : ℝ × ℝ → ℝ × ℝ) (κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (s : Set X) (z : X → StackingNormalizedHeightInput n m)
    (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (x₀ : X) (w₀ : ℂ) : Prop :=
  ∃ 𝔅 𝔊 : PlateauVector n i × ℝ × ℝ → ℝ, ContDiffAt ℝ 6 𝔅 (plateauVector v q τ i j (z x₀), (w₀.re, w₀.im)) ∧ ContDiffAt ℝ 6 𝔊 (plateauVector v q τ i j (z x₀), (w₀.re, w₀.im)) ∧
    ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), (∀ B, bridgeGraph W κ' d r₀ A β v q τ (z y.1) i j B → uncurry B (y.2.re, y.2.im) = 𝔅 (plateauVector v q τ i j (z y.1), (y.2.re, y.2.im))) ∧
      gapPlane (heightGap W v q τ (z y.1) i j) (y.2.re, y.2.im) = 𝔊 (plateauVector v q τ i j (z y.1), (y.2.re, y.2.im))

/-- **The plateaus of the stackings are locally one function** of continuous data. `κ` depends only on `W`, `d` and the numbers of the poles. -/
theorem stacking_plateau_local {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : 0 < i ∧ i < m + 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (κ' A r₀ β q : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m) (j), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ContinuousOn (fun x => plateauVector v q τ i j (z x)) s ∧
        ∀ x₀ ∈ s, ∀ w₀ ∈ side true, w₀ ≠ 0 → ‖w₀‖ < 5 * Real.sqrt τ → PlateauLocal W κ' d r₀ A β v q τ s z i j x₀ w₀ := by
  obtain ⟨κ, r, hκ, hr, mid⟩ := stacking_middleGraph hW n m hd i hi
  obtain ⟨ρ₁, hρ₁, hρδ, base, gapReg⟩ := stackGapLift_germ hW (lt_min hd (by norm_num : (0 : ℝ) < 3))
  obtain ⟨K, r', hK, -, small⟩ := stack_middle_graph_small hW n m hd hr
  refine ⟨κ, hκ, fun κ' A r₀ β q hκ' hr₀ hq hq1 => ?_⟩
  have ε0 : 0 < min (min (r / 8) (ρ₁ / 8)) (r₀ / 8) := by positivity
  filter_upwards [small, root_log_small (show 0 < min (min (min (r / 8) (ρ₁ / 8)) (r₀ / 8)) (r / (2 * K)) by positivity), self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with τ small sml ht hτ1 v X _ s z j hz adm
  change 0 < τ at ht
  have hτ1 : τ < 1 := hτ1
  have s0 := Real.sqrt_pos.mpr ht
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  have s1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ1.le
  obtain ⟨a1, a2, -⟩ := sml
  simp only [le_min_iff] at a1 a2
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, -⟩ := a1
  obtain ⟨-, l1⟩ := a2
  have P0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  have l1' : K * (τ * |Real.log τ|) < r := by
    rw [le_div_iff₀ (by positivity)] at l1
    have h1 : K * (τ * |Real.log τ|) = K * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by linear_combination (-K * |Real.log τ|) * sq
    have h2 : K * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ ≤ K * (Real.sqrt τ * |Real.log τ|) := mul_le_of_le_one_right (by positivity) s1
    linarith
  obtain ⟨cπ, mid⟩ := mid v q τ s z hz (fun x hx => (adm x hx).2.1) j
  have reg (x : X) (hx : x ∈ s) : (∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface W) κ) (neckFrame v q τ i j (z x), y)) ∧
      ∀ B, bridgeGraph W κ' d r₀ A β v q τ (z x) i j B → ∀ y ∈ ball (0 : ℝ × ℝ) r₀, uncurry B y = jointGraph (middleSurface W) κ (neckFrame v q τ i j (z x), y) := by
    obtain ⟨g1, g2, g3⟩ := adm x hx
    obtain ⟨_, _, _, -, -, -, -, -, -, -, ⟨⟨b1, b2, b3, b4⟩, -⟩, -⟩ := small v q (z x) hq hq1 g1 g2 g3 i hi j
    obtain ⟨h1, h2⟩ := mid x hx b1 b2 (b3.trans_lt l1') fun l => (b4 l).trans_lt l1'
    exact ⟨h1, fun B hB => h2 κ' r₀ B hκ' hB.1⟩
  have cL : ContinuousOn (fun x => plateauVector v q τ i j (z x)) s := cπ.prodMk ((neckGap_continuous v q τ i j).comp_continuousOn hz)
  refine ⟨cL, fun x₀ hx₀ w₀ h0 ne hw => ?_⟩
  have xy (x : ℂ) : ‖((x.re, x.im) : ℝ × ℝ)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  have ne' : ((w₀.re, w₀.im) : ℝ × ℝ) ≠ 0 := fun h => ne (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨G, cG, eG⟩ := gapReg (.inl j) (neckGap v q τ i j (z x₀)) (neckGap_separated v q τ (adm x₀ hx₀).2.1 hi j) (w₀.re, w₀.im) h0 ne' ((xy w₀).trans (by linarith))
  have cB := ((reg x₀ hx₀).1 (w₀.re, w₀.im) (mem_ball_zero_iff.mpr ((xy w₀).trans_lt (by linarith)))).of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))
  refine ⟨fun y => jointGraph (middleSurface W) κ (y.1.1, y.2), fun y => G (y.1.2, y.2), slot_first cB,
    ContDiffAt.comp (plateauVector v q τ i j (z x₀), (w₀.re, w₀.im)) (g := G) (f := fun y : PlateauVector n i × ℝ × ℝ => (y.1.2, y.2)) cG (contDiffAt_fst.snd.prodMk contDiffAt_snd), ?_⟩
  have t1 : Tendsto (fun y : X × ℂ => y.1) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝[s] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
  have t2 : Tendsto (fun y : X × ℂ => (neckGap v q τ i j (z y.1), (y.2.re, y.2.im))) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝 (neckGap v q τ i j (z x₀), (w₀.re, w₀.im))) :=
    ((((neckGap_continuous v q τ i j).tendsto _).comp (hz x₀ hx₀).tendsto).comp t1).prodMk_nhds (((by fun_prop : Continuous fun y : X × ℂ => (y.2.re, y.2.im)).tendsto (x₀, w₀)).mono_left nhdsWithin_le_nhds)
  have nr : ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), ‖y.2‖ < 5 * Real.sqrt τ := ((continuousAt_snd (p := (x₀, w₀))).norm.eventually (gt_mem_nhds hw)).filter_mono nhdsWithin_le_nhds
  filter_upwards [t2.eventually eG, nr, eventually_mem_nhdsWithin] with y h1 h2 hy
  have by' := (xy y.2).trans_lt h2
  refine ⟨fun B hB => (reg y.1 hy.1).2 B hB _ (mem_ball_zero_iff.mpr (by linarith)), ?_⟩
  exact (stackGap_eq_lift hW (heightAngle v (z y.1)) _ _ hi j (x := (y.2.re, y.2.im)) hy.2 (by linarith) ((base _ (by linarith)).differentiableAt (by norm_num))).trans (h1 hy.2)


end SteklovLean.Realization.Assembly
