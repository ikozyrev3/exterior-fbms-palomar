module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Quantitative Frechet-jet control for the planar logarithmic pole. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace SteklovLean.Realization.Finite

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The Euclidean logarithmic singularity on the punctured plane, with its
native value at the origin inherited from `Real.log`. -/
def flatLogNormPole (x : P) : ℝ := Real.log ‖x‖

theorem flatLogNormPole_contDiffAt {x : P} (hx : x ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n flatLogNormPole x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ContDiffAt ℝ n (fun y : P ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  change ContDiffAt ℝ n (Real.log ∘ fun y : P ↦ ‖y‖) x
  exact (Real.contDiffAt_log.mpr hn).comp x hnorm

/-- The Euclidean logarithmic pole is smooth to every finite order at each
nonzero point of its actual plane carrier. -/
theorem flatLogNormPole_contDiffAt_of_ne_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n flatLogNormPole x :=
  flatLogNormPole_contDiffAt hx n

theorem flatLogNormPole_scale_eventually (a : ℝ) (ha : 0 < a) {x : P}
    (hx : x ≠ 0) :
    (fun y : P ↦ flatLogNormPole (a • y)) =ᶠ[nhds x]
      (fun y ↦ Real.log a + flatLogNormPole y) := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnorm : ‖a • y‖ = a * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  simp only [flatLogNormPole, hnorm]
  rw [Real.log_mul (ne_of_gt ha) hny]

theorem flatLogNormPole_scale_jet (n : ℕ) (hn : 0 < n)
    (a : ℝ) (ha : 0 < a) {x : P} (hx : x ≠ 0) :
    iteratedFDeriv ℝ n (fun y : P ↦ flatLogNormPole (a • y)) x =
      iteratedFDeriv ℝ n flatLogNormPole x := by
  have hscale := flatLogNormPole_scale_eventually a ha hx
  let cfun : P → ℝ := fun _ ↦ Real.log a
  have hscaleJet :
      iteratedFDeriv ℝ n (fun y : P ↦ flatLogNormPole (a • y)) =ᶠ[nhds x]
        iteratedFDeriv ℝ n (fun y : P ↦ cfun y + flatLogNormPole y) := by
    simpa [cfun] using hscale.iteratedFDeriv ℝ n
  have hpoint := hscaleJet.eq_of_nhds
  have hadd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := x)
    (f := cfun) (g := flatLogNormPole)
    (contDiffAt_const : ContDiffAt ℝ n cfun x)
    (flatLogNormPole_contDiffAt hx n)
  change iteratedFDeriv ℝ n (fun y : P ↦ cfun y + flatLogNormPole y) x = _ at hadd
  have hconst : iteratedFDeriv ℝ n cfun x = 0 := by
    simp [cfun, iteratedFDeriv_const_of_ne (𝕜 := ℝ) (n := n) (by omega) (Real.log a)]
  rw [hconst, zero_add] at hadd
  exact hpoint.trans hadd

theorem flatLogNormPole_scale_jet_comp
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) {x : P} (hx : x ≠ 0) :
    iteratedFDeriv ℝ n flatLogNormPole (a • x) =
      (iteratedFDeriv ℝ n flatLogNormPole x).compContinuousLinearMap
        (fun _ : Fin n ↦ a⁻¹ • (ContinuousLinearMap.id ℝ P)) := by
  let b : ℝ := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  have hax : a • x ≠ 0 := by
    intro hzero
    exact hx ((smul_eq_zero.mp hzero).resolve_left ha.ne')
  have hby : b • (a • x) = x := by
    simp [b, smul_smul, ha.ne']
  have hscale := flatLogNormPole_scale_jet n hn b hb hax
  let g : P →L[ℝ] P := b • (ContinuousLinearMap.id ℝ P)
  let U : Set P := {y : P | y ≠ 0}
  have hUOpen : IsOpen U := by
    exact isOpen_ne_fun continuous_id continuous_const
  have hPreOpen : IsOpen (g ⁻¹' U) := hUOpen.preimage g.continuous
  have hxpre : a • x ∈ g ⁻¹' U := by
    change g (a • x) ∈ U
    change b • (a • x) ≠ 0
    rw [hby]
    exact hx
  have hcomp :
      iteratedFDerivWithin ℝ n (flatLogNormPole ∘ g) (g ⁻¹' U) (a • x) =
        (iteratedFDerivWithin ℝ n flatLogNormPole U (g (a • x))).compContinuousLinearMap
          (fun _ : Fin n ↦ g) :=
    g.iteratedFDerivWithin_comp_right (f := flatLogNormPole) (n := n)
    (by
      intro y hy
      exact flatLogNormPole_contDiffAt hy n |>.contDiffWithinAt)
    (by
      apply IsOpen.uniqueDiffOn
      exact hUOpen)
    (by
      apply IsOpen.uniqueDiffOn
      exact hPreOpen)
    (x := a • x) hxpre
    (i := n) le_rfl
  have hcompGlobal :
      iteratedFDeriv ℝ n (flatLogNormPole ∘ g) (a • x) =
        (iteratedFDeriv ℝ n flatLogNormPole x).compContinuousLinearMap
          (fun _ : Fin n ↦ g) := by
    calc
      iteratedFDeriv ℝ n (flatLogNormPole ∘ g) (a • x) =
          iteratedFDerivWithin ℝ n (flatLogNormPole ∘ g) (g ⁻¹' U) (a • x) :=
        (iteratedFDerivWithin_of_isOpen n hPreOpen hxpre).symm
      _ = (iteratedFDerivWithin ℝ n flatLogNormPole U (g (a • x))).compContinuousLinearMap
            (fun _ : Fin n ↦ g) := hcomp
      _ = (iteratedFDeriv ℝ n flatLogNormPole x).compContinuousLinearMap
            (fun _ : Fin n ↦ g) := by
        have hgx : g (a • x) = x := by
          change b • (a • x) = x
          exact hby
        rw [hgx, iteratedFDerivWithin_of_isOpen n hUOpen hx]
  simpa [g] using hscale.symm.trans hcompGlobal

/-- On the unit circle, every fixed Frechet jet of the logarithmic pole is
bounded by one constant depending only on the jet order. -/
theorem exists_flatLogNormPole_unit_jet_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : P, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ n flatLogNormPole x‖ ≤ C := by
  let S : Set P := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hcont : ContinuousOn
      (fun x : P ↦ ‖iteratedFDeriv ℝ n flatLogNormPole x‖) S := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro hz
      have hnorm : ‖x‖ = 1 := by
        simpa [S, Metric.mem_sphere, dist_eq_norm] using hx
      rw [hz] at hnorm
      norm_num at hnorm
    exact ((flatLogNormPole_contDiffAt hx0 n).continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hcont
  let C := max B 0 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x hx
  have hxS : x ∈ S := by simpa [S, Metric.mem_sphere, dist_eq_norm] using hx
  have hbound := hB (Set.mem_image_of_mem _ hxS)
  dsimp [C]
  exact hbound.trans (by linarith [le_max_left B 0])

/-- Every nonzero pointwise jet of the actual Euclidean logarithmic pole has
the sharp homogeneity rate `distance ^ (-n)`. This is the quantitative local
input needed on complements of shrinking article pole disks. -/
theorem exists_flatLogNormPole_jet_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : P, x ≠ 0 →
      ‖iteratedFDeriv ℝ n flatLogNormPole x‖ ≤ C / ‖x‖ ^ n := by
  obtain ⟨C, hC, hunit⟩ := exists_flatLogNormPole_unit_jet_bound n
  refine ⟨C, hC, ?_⟩
  intro x hx
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let u : P := r⁻¹ • x
  have huNorm : ‖u‖ = 1 := by
    simp [u, r, norm_smul, inv_mul_cancel₀ hr.ne']
  have hxu : r • u = x := by
    simp [u, r, smul_smul, hr.ne']
  have hu : u ≠ 0 := by
    intro hz
    rw [hz] at huNorm
    norm_num at huNorm
  have hscale := flatLogNormPole_scale_jet_comp n hn r hr hu
  rw [hxu] at hscale
  have hnormComp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n flatLogNormPole u)
    (fun _ : Fin n ↦ r⁻¹ • (ContinuousLinearMap.id ℝ P))
  have hlinNorm : ‖r⁻¹ • (ContinuousLinearMap.id ℝ P)‖ = r⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ContinuousLinearMap.norm_id]
    simp
  rw [hscale]
  calc
    ‖(iteratedFDeriv ℝ n flatLogNormPole u).compContinuousLinearMap
        (fun _ : Fin n ↦ r⁻¹ • (ContinuousLinearMap.id ℝ P))‖
        ≤ ‖iteratedFDeriv ℝ n flatLogNormPole u‖ *
          ∏ _i : Fin n, ‖r⁻¹ • (ContinuousLinearMap.id ℝ P)‖ := hnormComp
    _ ≤ C * (r⁻¹) ^ n := by
      have hprod : ∏ _i : Fin n, ‖r⁻¹ • (ContinuousLinearMap.id ℝ P)‖ = (r⁻¹) ^ n := by
        rw [hlinNorm, Finset.prod_const, Finset.card_fin]
      rw [hprod]
      exact mul_le_mul_of_nonneg_right (hunit u huNorm)
        (pow_nonneg (le_of_lt (inv_pos.mpr hr)) n)
    _ = C / r ^ n := by rw [div_eq_mul_inv, inv_pow]

end SteklovLean.Realization.Finite


