module

public import SteklovLean.Realization.Analytic.ForcedNeck
public import SteklovLean.Realization.Analytic.NeckCoordinates

@[expose] public section

/-! **prop:operator, the bridge in the coordinates of the matching ring.** The actual bridge with its force profile, read over the ring coordinate
`a cosh σ e^{iφ}`, differs from its own parametrization by a change of coordinates `id + θ` with `θ = O(𝔯)`, uniformly along the neck. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph

/-- The horizontal part of a vector as a complex number. -/
def horizontal : ExteriorAmbient →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))

theorem horizontal_apply (z : ExteriorAmbient) : horizontal z = ⟨z 0, z 1⟩ := by
  apply Complex.ext <;> simp [horizontal]

theorem norm_horizontal_le : ‖horizontal‖ ≤ 1 := by
  refine horizontal.opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul, horizontal_apply, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_mk]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (z 2)]

theorem horizontal_cat (a : ℝ) (x : ℝ × ℝ) : horizontal (a • cat x.1 x.2) = ringC a x := by
  rw [horizontal_apply]
  apply Complex.ext <;> simp [cat, vec, ringC]

theorem vec_eta (z : ExteriorAmbient) : vec (z 0) (z 1) (z 2) = z := by
  ext i
  fin_cases i <;> simp [vec]

/-- The bridge with its force profile before the chart of the half centre. -/
def preBridge (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ExteriorAmbient :=
  rawPoint half a k (fun u v => B (u, v)) x.1 x.2 + forceVector χ a b c x.1 x.2

/-- **The transition between the bridge and the ring.** On every unit patch with `|σ₀| ≥ 2` and `𝔯 = a cosh σ₀ ≤ ε` the horizontal part of the forced bridge at `v`
is `a cosh σ' e^{iφ'}` at `(σ',φ') = v + θ(v)`, where `θ` is bounded by `C 𝔯` with three derivatives. Hence, where the bridge is the graph of `X`, it equals
`ringSurface half a X` at `v + θ(v)`. The constants do not depend on the waist, on the gradient `(b,c)` or on the patch. -/
theorem bridge_transition {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ)
    (half : Bool) {α K r₀ U : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (B : ℝ × ℝ → ℝ) (k t η a b c : ℝ), MiddleGraph half α K r₀ k t η B → 0 < a → |b| + |c| ≤ U * a →
      ∀ x₀ : ℝ × ℝ, 2 ≤ |x₀.1| → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
      ∃ θ : ℝ × ℝ → ℝ × ℝ, C3Bound (ball x₀ 1) (C * (a * Real.cosh x₀.1)) θ ∧
        (∀ v ∈ ball x₀ 1, horizontal (preBridge half χ a k b c B v) = ringC a (v + θ v)) ∧
        ∀ X : ℂ → ℝ, ∀ v ∈ ball x₀ 1, preBridge half χ a k b c B v 2 = X (horizontal (preBridge half χ a k b c B v)) →
          forcedBridge half χ a k b c B v = ringSurface half a X (v + θ v) := by
  let K' := 2 * K + 1
  have hK' : 0 < K' := by positivity
  obtain ⟨N, hN, rest⟩ := neck_rest hc he hs hm hK' hU
  obtain ⟨C, hC, coord⟩ := neck_coordinate_sides
  refine ⟨min (min 1 (r₀ / 4)) (1 / (60 * N)), C * N, by positivity, by positivity, ?_⟩
  intro B k t η a b c hB apos hbc x₀ hσ hφ small
  obtain ⟨⟨r1, r2⟩, r3⟩ := (le_min_iff.trans (and_congr_left fun _ => le_min_iff)).mp small
  obtain ⟨hk, ht⟩ := hB.coeff hr₀
  have hr : 0 < a * Real.cosh x₀.1 := mul_pos apos (Real.cosh_pos _)
  obtain ⟨w, hw, ew⟩ := rest half (hB.middleJet hr₀ (K' := K') (by simp only [K']; linarith)) (hk.trans (by simp only [K']; linarith))
    (ht.trans (by simp only [K']; linarith)) apos hbc x₀ hφ r1 (by linarith)
  change ∀ x, preBridge half χ a k b c B x = a • cat x.1 x.2 + (a * Real.cosh x₀.1) ^ 2 • w x at ew
  generalize hρ : a * Real.cosh x₀.1 = ρ at *
  have cw : C3Bound (ball x₀ 1) N fun v => horizontal (w v) := (C3Bound.of_jet isOpen_ball hw).clm isOpen_ball horizontal norm_horizontal_le
  have hε1 : ρ * N ≤ 1 / 60 := by
    rw [le_div_iff₀ (by positivity)] at r3
    linarith
  obtain ⟨θ, bθ, eθ⟩ := coord a (ρ * N) (ball x₀ 1) x₀ (fun v => ρ ^ 2 • horizontal (w v)) apos hσ hφ isOpen_ball subset_rfl (by positivity) hε1 (by
    refine (cw.smul isOpen_ball hr.le).congr isOpen_ball fun v _ => ?_
    rw [hρ, smul_smul]
    congr 1
    field_simp)
  have key (v) (hv : v ∈ ball x₀ 1) : horizontal (preBridge half χ a k b c B v) = ringC a (v + θ v) := by
    rw [eθ v hv, ew v, map_add, horizontal_cat, map_smul]
  refine ⟨θ, bθ.mono (le_of_eq (by ring)), key, fun X v hv hX => ?_⟩
  have h1 := key v hv
  have h2 : vec (ringC a (v + θ v)).re (ringC a (v + θ v)).im (X (ringC a (v + θ v))) = preBridge half χ a k b c B v := by
    rw [← h1, ← hX, horizontal_apply]
    exact vec_eta (preBridge half χ a k b c B v)
  simp only [ringSurface, h2]
  rfl


end Steklov.Realization.Analytic.Jets
