module

public import SteklovLean.Realization.Finite.LimitingResidualSmoothness
public import SteklovLean.Realization.Finite.MeanDoublingBlock

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

theorem sourceInputLine_full_height_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (i : ZMod gamma) :
    HasDerivAt (fun t : ℝ => limitingDoublingFullHeight
      (polygonDoublingInputChart gamma b (t • v)) i)
      (v.1-doublingSourceGamma gamma b*v.2.2.1.1 i+
        2*realizationCriticalParameter 0*v.2.1+(∑ j, v.2.2.2.1.1 j)/2) 0 := by
  have hs := (hasDerivAt_const (0 : ℝ) (-doublingSourceGamma gamma b)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const v.1)
  have hu := (hasDerivAt_const (0 : ℝ) 1).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.1.1 i))
  have hb := (hasDerivAt_const (0 : ℝ) (((gamma : ℝ)-1)/2)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1)
  have hk (j : ZMod b) (_ : j ∈ Finset.univ) :=
    (hasDerivAt_const (0 : ℝ) (realizationCriticalParameter 0)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.2.1.1 j))
  convert! ((hs.mul hu).add (hb.const_mul (2*realizationCriticalParameter 0))).add
    ((HasDerivAt.sum hk).div_const 2) using 1
  · funext t
    simp [limitingDoublingFullHeight, polygonDoublingInputChart, doublingVarsigma,
      doublingFullWeight, doublingBackground, doublingBoundaryWeight, Finset.sum_apply]
  · simp
    ring

theorem sourceInputLine_boundary_height_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (j : ZMod b) :
    HasDerivAt (fun t : ℝ => limitingDoublingBoundaryHeight
      (polygonDoublingInputChart gamma b (t • v)) j)
      (realizationCriticalParameter 0*v.1-doublingSourceGamma gamma b*v.2.2.2.1.1 j+
        v.2.1+realizationCriticalParameter 0*(∑ k, v.2.2.2.1.1 k)/2) 0 := by
  have hs := (hasDerivAt_const (0 : ℝ) (-doublingSourceGamma gamma b)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const v.1)
  have hb := (hasDerivAt_const (0 : ℝ) (((gamma : ℝ)-1)/2)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1)
  have hk (k : ZMod b) (_ : k ∈ Finset.univ) :=
    (hasDerivAt_const (0 : ℝ) (realizationCriticalParameter 0)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.2.2.1.1 k))
  convert! (((hs.mul (hk j (Finset.mem_univ j))).add hb).add
    (((HasDerivAt.sum hk).const_mul (realizationCriticalParameter 0)).div_const 2)) using 1
  · funext t
    simp [limitingDoublingBoundaryHeight, polygonDoublingInputChart, doublingVarsigma,
      doublingBackground, doublingBoundaryWeight, Finset.sum_apply]
  · simp
    ring

/-- Exact full-height row of the ONE genuine Frechet derivative, for an
ARBITRARY seven-group source variation, at the precise kept source index. -/
theorem sourceLimitingDerivative_full_height (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (r : EvenReflectionIndex gamma) :
    (sourceLimitingDerivative gamma b v).1 r =
      v.1-doublingSourceGamma gamma b*v.2.2.1.1 r.1+
        2*realizationCriticalParameter 0*v.2.1+(∑ j, v.2.2.2.1.1 j)/2 := by
  let l : IndependentDoublingResiduals gamma b →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.1 r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ => limitingDoublingFullHeight
      (polygonDoublingInputChart gamma b (t • v)) r.1)
      ((sourceLimitingDerivative gamma b v).1 r) 0 := by
    convert! (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0
      (sourceLimitingDerivative_hasDerivAt_line gamma b v) using 1
  exact hc.unique (sourceInputLine_full_height_hasDerivAt gamma b v r.1)

/-- Exact boundary-height row of the SAME genuine Frechet derivative. -/
theorem sourceLimitingDerivative_boundary_height (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (r : EvenReflectionIndex b) :
    (sourceLimitingDerivative gamma b v).2.1 r =
      realizationCriticalParameter 0*v.1-doublingSourceGamma gamma b*v.2.2.2.1.1 r.1+
        v.2.1+realizationCriticalParameter 0*(∑ j, v.2.2.2.1.1 j)/2 := by
  let l : IndependentDoublingResiduals gamma b →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.2.1 r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ => limitingDoublingBoundaryHeight
      (polygonDoublingInputChart gamma b (t • v)) r.1)
      ((sourceLimitingDerivative gamma b v).2.1 r) 0 := by
    convert! (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0
      (sourceLimitingDerivative_hasDerivAt_line gamma b v) using 1
  exact hc.unique (sourceInputLine_boundary_height_hasDerivAt gamma b v r.1)

/-- For the kernel of the GENUINE complete derivative, height equations
force ALL full-waist changes to vanish and ALL boundary-waist changes to
be equal. The two remaining scalar equations are EXACT source mean rows. -/
theorem sourceLimitingDerivative_kernel_height_reduction (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (v : DoublingInputVariations gamma b)
    (hD : sourceLimitingDerivative gamma b v = 0) :
    v.2.2.1 = 0 ∧ ∃ m : ℝ, (∀ j, v.2.2.2.1.1 j = m) ∧
      (doublingMeanBlock gamma b (v.1,m,v.2.1)).1 = 0 ∧
      (doublingMeanBlock gamma b (v.1,m,v.2.1)).2.1 = 0 := by
  let H : ZMod gamma → ℝ := fun i => v.1-doublingSourceGamma gamma b*v.2.2.1.1 i+
    2*realizationCriticalParameter 0*v.2.1+(∑ j, v.2.2.2.1.1 j)/2
  let B : ZMod b → ℝ := fun j => realizationCriticalParameter 0*v.1-
    doublingSourceGamma gamma b*v.2.2.2.1.1 j+v.2.1+
    realizationCriticalParameter 0*(∑ k, v.2.2.2.1.1 k)/2
  have hHpar : ∀ i, H (-i) = H i := by
    intro i
    dsimp [H]
    rw [v.2.2.1.2.1 i]
  have hBpar : ∀ j, B (-j) = B j := by
    intro j
    dsimp [B]
    rw [v.2.2.2.1.2 j]
  have hHsel (r : EvenReflectionIndex gamma) : H r.1 = 0 := by
    change v.1-doublingSourceGamma gamma b*v.2.2.1.1 r.1+
      2*realizationCriticalParameter 0*v.2.1+(∑ j, v.2.2.2.1.1 j)/2 = 0
    rw [← sourceLimitingDerivative_full_height, hD]
    rfl
  have hBsel (r : EvenReflectionIndex b) : B r.1 = 0 := by
    change realizationCriticalParameter 0*v.1-doublingSourceGamma gamma b*v.2.2.2.1.1 r.1+
      v.2.1+realizationCriticalParameter 0*(∑ j, v.2.2.2.1.1 j)/2 = 0
    rw [← sourceLimitingDerivative_boundary_height, hD]
    rfl
  have hH := (evenReflection_zero_iff H hHpar).mp hHsel
  have hB := (evenReflection_zero_iff B hBpar).mp hBsel
  have hG : doublingSourceGamma gamma b ≠ 0 := (doublingSourceGamma_pos gamma b).ne'
  have huconst (i : ZMod gamma) : v.2.2.1.1 i = v.2.2.1.1 0 := by
    have hi := hH i
    have h0 := hH 0
    dsimp [H] at hi h0
    have he : doublingSourceGamma gamma b*(v.2.2.1.1 i-v.2.2.1.1 0) = 0 := by
      linear_combination -hi+h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hG)
  have hn : (gamma : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne gamma
  have hs := v.2.2.1.2.2
  simp only [huconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  have hu0 : v.2.2.1.1 0 = 0 := (mul_eq_zero.mp hs).resolve_left hn
  have hu (i : ZMod gamma) : v.2.2.1.1 i = 0 := (huconst i).trans hu0
  have hvconst (j : ZMod b) : v.2.2.2.1.1 j = v.2.2.2.1.1 0 := by
    have hj := hB j
    have h0 := hB 0
    dsimp [B] at hj h0
    have he : doublingSourceGamma gamma b*(v.2.2.2.1.1 j-v.2.2.2.1.1 0) = 0 := by
      linear_combination -hj+h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hG)
  have hsum : (∑ j, v.2.2.2.1.1 j) = (b : ℝ)*v.2.2.2.1.1 0 := by
    simp only [hvconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  refine ⟨?_,v.2.2.2.1.1 0,hvconst,?_,?_⟩
  · apply Subtype.ext
    funext i
    change v.2.2.1.1 i = 0
    exact hu i
  · change v.1+(b : ℝ)/2*v.2.2.2.1.1 0+2*realizationCriticalParameter 0*v.2.1 = 0
    have h0 := hH 0
    dsimp [H] at h0
    rw [hu,hsum] at h0
    linear_combination h0
  · change realizationCriticalParameter 0*v.1+
      ((b : ℝ)*realizationCriticalParameter 0/2-doublingSourceGamma gamma b)*v.2.2.2.1.1 0+v.2.1 = 0
    have h0 := hB 0
    dsimp [B] at h0
    rw [hsum] at h0
    linear_combination h0

end SteklovLean.Realization.Finite


