module

public import SteklovLean.Realization.Finite.BoundaryInteriorDecay
public import SteklovLean.Realization.Finite.BoundaryPoleModeJets

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Sums of genuine mixed derivatives of the original boundary modes. -/
def boundaryPoleJetSeries (m l : ℕ) (c t phi : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
    iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi

/-- Absolute summability at every genuine mixed derivative order. -/
theorem boundaryPoleJetSeries_summable_norm (m l : ℕ) {c t : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (phi : ℝ) :
    Summable (fun k : ℕ => ‖iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
      iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi‖) := by
  obtain ⟨b,hb,hbound⟩ := boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant m l
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ hb
  intro k
  simpa only [boundaryPoleMode_mixed_iteratedDeriv] using hbound c hc hc1 k t phi ht

/-- Genuine radial differentiation of the absolutely convergent mixed series. -/
theorem boundaryPoleJetSeries_hasDerivAt_radial (m l : ℕ) {c t : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) (phi : ℝ) :
    HasDerivAt (fun s => boundaryPoleJetSeries m l c s phi)
      (boundaryPoleJetSeries (m + 1) l c t phi) t := by
  obtain ⟨b,hb,hbound⟩ := boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant (m + 1) l
  have hd (k : ℕ) (y : ℝ) : HasDerivAt
      (fun s => iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) s *
        iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi)
      (iteratedDeriv (m + 1) (boundaryPoleCoefficient c (k + 1)) y *
        iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi) y := by
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' m
      ((boundaryPoleCoefficient_contDiff c (k + 1)).of_le (by simp)) y).hasDerivAt).mul_const _
  unfold boundaryPoleJetSeries
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi (convex_Ioi (Real.artanh c + 1)).isPreconnected
    (fun k y _ => hd k y) _ ht
    (Summable.of_norm (boundaryPoleJetSeries_summable_norm m l hc hc1 ht.le phi)) ht
  intro k y hy
  simpa only [boundaryPoleMode_mixed_iteratedDeriv] using hbound c hc hc1 k y phi hy.le

/-- Genuine angular differentiation, uniform on the entire real angle lift. -/
theorem boundaryPoleJetSeries_hasDerivAt_angular (m l : ℕ) {c t : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (phi : ℝ) :
    HasDerivAt (boundaryPoleJetSeries m l c t)
      (boundaryPoleJetSeries m (l + 1) c t phi) phi := by
  obtain ⟨b,hb,hbound⟩ := boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant m (l + 1)
  have hd (k : ℕ) (y : ℝ) : HasDerivAt
      (fun theta => iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
        iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) theta)
      (iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
        iteratedDeriv (l + 1) (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) y) y := by
    have hcos : ContDiff ℝ ∞ (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) := by fun_prop
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) y).hasDerivAt).const_mul _
  unfold boundaryPoleJetSeries
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_univ isPreconnected_univ
    (fun k y _ => hd k y) _ (mem_univ phi)
    (Summable.of_norm (boundaryPoleJetSeries_summable_norm m l hc hc1 ht phi)) (mem_univ phi)
  intro k y _
  simpa only [boundaryPoleMode_mixed_iteratedDeriv] using hbound c hc hc1 k t y ht


/-- Identification with the ORIGINAL native field, justified by convergence
of its original natural-order partial sums and actual absolute summability. -/
theorem boundaryCylinderPolePullback_centered_eq_jetSeries {c t : ℝ}
    (hc : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t)
    (v : AddCircle (2 * Real.pi)) (phi : ℝ) :
    boundaryCylinderPolePullback c v t phi - radialW t / (2 * criticality c) =
      boundaryPoleJetSeries 0 0 c t phi := by
  have hcpos : 0 < c := by linarith
  have htstrict : Real.artanh c < t := by linarith
  have hs := (Summable.of_norm (boundaryPoleJetSeries_summable_norm 0 0 hc hc1 ht phi)).hasSum
  have hlim := hs.tendsto_sum_nat
  have he : Tendsto (fun N => boundaryPolePartialSum c N t phi) atTop
      (𝓝 (radialW t / (2 * criticality c) + boundaryPoleJetSeries 0 0 c t phi)) := by
    exact (tendsto_const_nhds (x := radialW t / (2 * criticality c))).add hlim
  have heq := tendsto_nhds_unique (boundaryPolePartialSum_tendsto_actual hcpos hc1 v htstrict phi) he
  linarith


/-- Every genuine mixed series decays exponentially with a constant
independent of the annulus parameter and of both coordinates. -/
theorem boundaryPoleJetSeries_far_bound (m l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ t phi : ℝ,
      Real.artanh c + 1 ≤ t → |boundaryPoleJetSeries m l c t phi| ≤
        C * Real.exp (-(t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleMode_mixed_iteratedDeriv_bound m
  let b := fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ (m + l)) * Real.exp (-(k : ℝ))
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one (m + l) hq).mul_left C).comp_injective Nat.succ_injective
  have hb : Summable b := by
    have heq : b = (fun k : ℕ => Real.exp 1 * (C *
        ((((k + 1 : ℕ) : ℝ) ^ (m + l)) * Real.exp (-1) ^ (k + 1)))) := by
      funext k
      dsimp [b]
      rw [← Real.exp_nat_mul]
      have he : Real.exp (-(k : ℝ)) = Real.exp 1 * Real.exp (((k + 1 : ℕ) : ℝ) * (-1)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    rw [heq]
    exact hs.mul_left (Real.exp 1)
  have hb0 : 0 ≤ ∑' k : ℕ, b k := tsum_nonneg (fun k => by dsimp [b]; positivity)
  refine ⟨(∑' k : ℕ, b k) + 1, by linarith, ?_⟩
  intro c hc hc1 t phi ht
  have hcpos : 0 < c := by linarith
  have ht0 : 0 ≤ t := by have hh := Real.artanh_nonneg hcpos.le; linarith
  have hS := boundaryPoleJetSeries_summable_norm m l hc hc1 ht phi
  have hterm (k : ℕ) : ‖iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
      iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi‖ ≤
      Real.exp (-(t - Real.artanh c)) * b k := by
    have he : Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) ≤
        Real.exp (-(t - Real.artanh c)) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (show 0 ≤ t - Real.artanh c - 1 by linarith)
      push_cast
      nlinarith
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C * (((k + 1 : ℕ) : ℝ) ^ (m + l)) *
          Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) := by
        simpa only [boundaryPoleMode_mixed_iteratedDeriv] using
          hbound l c hc hc1 (k + 1) (by omega) t phi ht0
      _ ≤ C * (((k + 1 : ℕ) : ℝ) ^ (m + l)) *
          (Real.exp (-(t - Real.artanh c)) * Real.exp (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [b]; ring
  unfold boundaryPoleJetSeries
  calc
    _ ≤ ∑' k : ℕ, ‖iteratedDeriv m (boundaryPoleCoefficient c (k + 1)) t *
        iteratedDeriv l (fun theta : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' k : ℕ, Real.exp (-(t - Real.artanh c)) * b k :=
      hS.tsum_le_tsum hterm (hb.mul_left _)
    _ = Real.exp (-(t - Real.artanh c)) * (∑' k : ℕ, b k) := tsum_mul_left
    _ ≤ _ := by nlinarith [Real.exp_pos (-(t - Real.artanh c))]


/-- The ACTUAL I boundary trace in native source coordinates on the
original interior carrier. The outside-carrier value is never used by
any far-tail germ or derivative theorem below. -/
def interiorCylinderPoleBoundaryPullback (c : ℝ) (v : AddCircle (2 * Real.pi))
    (t phi : ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c < t then
    let p : InteriorCylinderPole c := ⟨(⟨t,ht.le⟩,v + (phi : AddCircle (2 * Real.pi))),ht⟩
    interiorCylinderPoleField c p
      ⟨boundaryCylinderPoint c v, boundaryCylinderPoint_ne_interiorPole c p v⟩ else 0

/-- Exact original I/P relation in the actual native source coordinates. -/
theorem interiorCylinderPoleBoundaryPullback_eq {c t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c < t)
    (v : AddCircle (2 * Real.pi)) (phi : ℝ) :
    interiorCylinderPoleBoundaryPullback c v t phi =
      2 * (boundaryCylinderPolePullback c v t phi - radialW t / (2 * criticality c)) := by
  rw [interiorCylinderPoleBoundaryPullback, dite_eq_left ht,
    interiorCylinderPoleField_boundary_eq_centered_boundaryPole hc hc1,
    boundaryCylinderPolePullback_eq_slice v ht phi]
  rfl


end SteklovLean.Realization.Finite


