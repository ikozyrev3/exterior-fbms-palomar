module

public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.PhysicalRadiusTaylorBounds

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The exact normalized projection in the bounded parameter u = tanh t. -/
def radiusProjectionParameter (u : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  (u*((Real.cosh h.1+u*Real.sinh h.1)*Real.cos h.2-1)+(1-u^2)*h.1,
    (Real.cosh h.1+u*Real.sinh h.1)*Real.sin h.2)

/-- The actual radius quartic remainder as a polynomial in the bounded
parameter u. -/
def radiusQuarticParameter (u : ℝ) (h : ℝ × ℝ) : ℝ :=
  (radiusProjectionParameter u h).1^2+(radiusProjectionParameter u h).2^2-
    physicalRadiusFlatDisplacement h^2*(1+u*h.1)

theorem radiusProjectionParameter_tanh (t : ℝ) (h : ℝ × ℝ) :
    radiusProjectionParameter (Real.tanh t) h = physicalRadiusNormalizedCoordinates t h := by
  have hi : (Real.cosh t^2)⁻¹ = 1-Real.tanh t^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  unfold radiusProjectionParameter physicalRadiusNormalizedCoordinates
  apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> rw [div_eq_mul_inv,hi] <;> ring

theorem radiusQuarticParameter_tanh (t : ℝ) (h : ℝ × ℝ) :
    radiusQuarticParameter (Real.tanh t) h =
      (physicalRadiusNormalizedCoordinates t h).1^2+(physicalRadiusNormalizedCoordinates t h).2^2-
        physicalRadiusFlatDisplacement h^2*(1+Real.tanh t*h.1) := by
  simp only [radiusQuarticParameter,radiusProjectionParameter_tanh]

/-- Five fixed parameters suffice to recover the exact fourth-degree
projection remainder for every u. -/
theorem radiusQuarticParameter_interpolate (u : ℝ) (h : ℝ × ℝ) :
    radiusQuarticParameter u h =
      (u*(2*u-1)*(4*u-1)*(4*u+1)/3)*radiusQuarticParameter (-1/2) h +
      (-8*u*(2*u-1)*(2*u+1)*(4*u-1)/3)*radiusQuarticParameter (-1/4) h +
      ((2*u-1)*(2*u+1)*(4*u-1)*(4*u+1))*radiusQuarticParameter 0 h +
      (-8*u*(2*u-1)*(2*u+1)*(4*u+1)/3)*radiusQuarticParameter (1/4) h +
      (u*(2*u+1)*(4*u-1)*(4*u+1)/3)*radiusQuarticParameter (1/2) h := by
  unfold radiusQuarticParameter radiusProjectionParameter
  simp only [Prod.fst,Prod.snd]
  ring


theorem radiusQuarticParameter_fixed_isBigO {u : ℝ} (hu : |u| < 1) :
    (fun h : ℝ × ℝ => radiusQuarticParameter u h) =O[𝓝 (0,0)]
      (fun h : ℝ × ℝ => ‖h‖^4) := by
  have ht : Real.tanh (Real.artanh u) = u := Real.tanh_artanh (abs_lt.mp hu)
  have hh := physicalRadiusNormalized_squared_quartic (Real.artanh u)
  apply hh.congr_left
  intro h
  have he := radiusQuarticParameter_tanh (Real.artanh u) h
  rw [ht,physicalRadiusFlatDisplacement_sq] at he
  simpa [ht] using he.symm

def radiusInterpolationWeights (u : ℝ) : Fin 5 → ℝ :=
  ![u*(2*u-1)*(4*u-1)*(4*u+1)/3,
    -8*u*(2*u-1)*(2*u+1)*(4*u-1)/3,
    (2*u-1)*(2*u+1)*(4*u-1)*(4*u+1),
    -8*u*(2*u-1)*(2*u+1)*(4*u+1)/3,
    u*(2*u+1)*(4*u-1)*(4*u+1)/3]

def radiusInterpolationNodes : Fin 5 → ℝ := ![-1/2,-1/4,0,1/4,1/2]

theorem radiusQuarticParameter_interpolate_sum (u : ℝ) (h : ℝ × ℝ) :
    radiusQuarticParameter u h = ∑ j : Fin 5,
      radiusInterpolationWeights u j * radiusQuarticParameter (radiusInterpolationNodes j) h := by
  simpa [radiusInterpolationWeights,radiusInterpolationNodes,Fin.sum_univ_succ,add_assoc] using
    radiusQuarticParameter_interpolate u h

/-- A single quartic constant and neighborhood work for every pole height. -/
theorem physicalRadiusNormalized_squared_uniform_quartic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ t : ℝ,
      |(physicalRadiusNormalizedCoordinates t h).1^2+
        (physicalRadiusNormalizedCoordinates t h).2^2-
        physicalRadiusFlatDisplacement h^2*(1+Real.tanh t*h.1)| ≤ C*‖h‖^4 := by
  have hf (j : Fin 5) : (fun h : ℝ × ℝ => radiusQuarticParameter (radiusInterpolationNodes j) h)
      =O[𝓝 (0,0)] (fun h : ℝ × ℝ => ‖h‖^4) := by
    apply radiusQuarticParameter_fixed_isBigO
    fin_cases j <;> norm_num [radiusInterpolationNodes]
  have hsum : (fun h : ℝ × ℝ => ∑ j : Fin 5, |radiusQuarticParameter (radiusInterpolationNodes j) h|)
      =O[𝓝 (0,0)] (fun h : ℝ × ℝ => ‖h‖^4) := by
    have h0 := (hf 0).norm_left
    have h1 := (hf 1).norm_left
    have h2 := (hf 2).norm_left
    have h3 := (hf 3).norm_left
    have h4 := (hf 4).norm_left
    simpa [Fin.sum_univ_succ,Real.norm_eq_abs,add_assoc] using ((((h0.add h1).add h2).add h3).add h4)
  obtain ⟨B,hB⟩ := Asymptotics.isBigO_iff.mp hsum
  let P : ℝ → ℝ := fun u => ∑ j : Fin 5, |radiusInterpolationWeights u j|
  have hP : Continuous P := by
    dsimp [P,radiusInterpolationWeights]
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hP.continuousOn
  let K' := |K|+1
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hweights (u : ℝ) (hu : |u| ≤ 1) (j : Fin 5) : |radiusInterpolationWeights u j| ≤ K' := by
    have hs : |radiusInterpolationWeights u j| ≤ P u := by
      dsimp [P]
      exact Finset.single_le_sum (f := fun k : Fin 5 => |radiusInterpolationWeights u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hp : P u ≤ K := hK (Set.mem_image_of_mem _ (abs_le.mp hu))
    dsimp [K']
    linarith [le_abs_self K]
  refine ⟨K'*(|B|+1),by positivity,?_⟩
  filter_upwards [hB] with h hh t
  have ht : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  let S := ∑ j : Fin 5, |radiusQuarticParameter (radiusInterpolationNodes j) h|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSh : S ≤ (|B|+1)*‖h‖^4 := by
    have hnon : 0 ≤ ‖h‖^4 := by positivity
    have hh' : S ≤ B*‖h‖^4 := by simpa [S,Real.norm_eq_abs,abs_of_nonneg hS] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hnon)
  rw [← radiusQuarticParameter_tanh]
  calc
    _ = |∑ j : Fin 5, radiusInterpolationWeights (Real.tanh t) j *
          radiusQuarticParameter (radiusInterpolationNodes j) h| := by rw [radiusQuarticParameter_interpolate_sum]
    _ ≤ ∑ j : Fin 5, |radiusInterpolationWeights (Real.tanh t) j *
          radiusQuarticParameter (radiusInterpolationNodes j) h| := by simpa [Real.norm_eq_abs] using
            (norm_sum_le (Finset.univ : Finset (Fin 5)) (fun j => radiusInterpolationWeights (Real.tanh t) j *
              radiusQuarticParameter (radiusInterpolationNodes j) h))
    _ ≤ ∑ j : Fin 5, K' * |radiusQuarticParameter (radiusInterpolationNodes j) h| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hweights _ ht j) (abs_nonneg _)
    _ = K'*S := by dsimp [S]; rw [Finset.mul_sum]
    _ ≤ K'*((|B|+1)*‖h‖^4) := mul_le_mul_of_nonneg_left hSh hK'.le
    _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeScale


