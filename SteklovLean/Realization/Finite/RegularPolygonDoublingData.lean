module

public import SteklovLean.Realization.Finite.ReflectionDoublingData

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- Literal source polygon phase 2*pi*i/n, with original cyclic indices. -/
def regularPolygonPhase (n : ℕ) [NeZero n] (i : ZMod n) : ℝ :=
  2*Real.pi*(i.val : ℝ)/(n : ℝ)

/-- Actual cyclic embedding into the ORIGINAL angular circle, derived from
the standard ZMod -> R/Z embedding and an actual period rescaling. -/
def regularPolygonCircleHom (n : ℕ) [NeZero n] : ZMod n →+ AddCircle (2*Real.pi) :=
  (AddCircle.equivAddCircle (1 : ℝ) (2*Real.pi) one_ne_zero Real.two_pi_pos.ne').toAddMonoidHom.comp ZMod.toAddCircle

/-- The homomorphism has EXACTLY the original source angle, not a model label. -/
theorem regularPolygonPhase_coe (n : ℕ) [NeZero n] (i : ZMod n) :
    (regularPolygonPhase n i : AddCircle (2*Real.pi)) = regularPolygonCircleHom n i := by
  unfold regularPolygonCircleHom
  rw [AddMonoidHom.comp_apply,ZMod.toAddCircle_apply]
  change (regularPolygonPhase n i : AddCircle (2*Real.pi)) =
    (((i.val : ℝ)/(n : ℝ))*((1 : ℝ)⁻¹*(2*Real.pi)) : AddCircle (2*Real.pi))
  congr 1
  unfold regularPolygonPhase
  ring

/-- Actual native circle centres of a regular n-gon are distinct, for ALL n>=1. -/
theorem regularPolygonCircleHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (regularPolygonCircleHom n) := by
  intro i j h
  apply ZMod.toAddCircle_injective n
  apply (AddCircle.equivAddCircle (1 : ℝ) (2*Real.pi) one_ne_zero Real.two_pi_pos.ne').injective
  exact h

theorem regularPolygonPhase_injective (n : ℕ) [NeZero n] :
    Function.Injective (fun i => (regularPolygonPhase n i : AddCircle (2*Real.pi))) := by
  intro i j h
  apply regularPolygonCircleHom_injective n
  simpa only [regularPolygonPhase_coe] using h

/-- Original mirror symmetry holds in the native circle at EVERY cyclic index,
including both fixed indices when n is even. -/
theorem regularPolygonPhase_neg (n : ℕ) [NeZero n] (i : ZMod n) :
    (regularPolygonPhase n (-i) : AddCircle (2*Real.pi)) = -(regularPolygonPhase n i : AddCircle (2*Real.pi)) := by
  rw [regularPolygonPhase_coe,regularPolygonPhase_coe,map_neg]

theorem regularPolygonPhase_zero (n : ℕ) [NeZero n] :
    (regularPolygonPhase n 0 : AddCircle (2*Real.pi)) = 0 := by
  rw [regularPolygonPhase_coe,map_zero]

/-- The ORIGINAL complex roots exp(i*theta_i) are distinct; proof uses the
actual native/complex off-diagonal theorem, not assumed root separation. -/
theorem regularPolygonComplex_injective (n : ℕ) [NeZero n] :
    Function.Injective (fun i : ZMod n => Complex.exp ((regularPolygonPhase n i : ℂ)*Complex.I)) := by
  intro i j h
  apply regularPolygonPhase_injective n
  by_contra hne
  have ha : ((regularPolygonPhase n i-regularPolygonPhase n j : ℝ) : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_sub]
    exact sub_ne_zero.mpr hne
  have hrel := (cylinderComplexPoint_ne_iff_native_separation (0 : ℝ) 0
    (regularPolygonPhase n i-regularPolygonPhase n j)).mpr (Or.inr ha)
  have hfull := (twoAngleComplexPoints_ne_iff_relative 0 0 (regularPolygonPhase n i) (regularPolygonPhase n j)).mpr hrel
  apply hfull
  simpa only [Complex.ofReal_zero,zero_add] using h

/-- EXACT source Gamma=c_* (gamma-1+b/2), with c_*=c(0)=sqrt(1/2). -/
def doublingSourceGamma (gamma b : ℕ) : ℝ :=
  realizationCriticalParameter 0*((gamma : ℝ)-1+(b : ℝ)/2)

/-- EXACT source point (eq:limitpoint), retaining ALL seven coordinate groups. -/
def regularPolygonDoublingCoordinates (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
  (-doublingSourceGamma gamma b,((gamma : ℝ)-1)/2,
    (fun _ => 1),(fun _ => realizationCriticalParameter 0),(fun _ => 0),
    regularPolygonPhase gamma,regularPolygonPhase b)

/-- Source Gamma is strictly positive for EVERY gamma,b>=1, including gamma=1. -/
theorem doublingSourceGamma_pos (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    0 < doublingSourceGamma gamma b := by
  have hg : (1 : ℝ) ≤ (gamma : ℝ) := by exact_mod_cast (NeZero.pos gamma)
  have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (NeZero.pos b)
  have hc : 0 < realizationCriticalParameter 0 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (realizationCriticalParameter_ge_half (by norm_num))
  exact mul_pos hc (by linarith)

/-- All original waist ratios at the stated source point are positive. -/
theorem regularPolygonDoublingCoordinates_positive (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingCoordinatesPositive (regularPolygonDoublingCoordinates gamma b) := by
  constructor
  · intro i
    change (0 : ℝ) < 1
    norm_num
  · intro j
    change 0 < realizationCriticalParameter 0
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
      (realizationCriticalParameter_ge_half (by norm_num))

/-- BOTH literal source normalizations hold at the actual regular-polygon data. -/
theorem regularPolygonDoublingCoordinates_normalized (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingCoordinatesNormalized (regularPolygonDoublingCoordinates gamma b) := by
  have hn : (gamma : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne gamma)
  simp [DoublingCoordinatesNormalized,regularPolygonDoublingCoordinates,doublingFullWeight,
    doublingOffset,ZMod.card,hn]

/-- ALL original cyclic reflection inputs and both mirror anchors hold. -/
theorem regularPolygonDoublingCoordinates_reflected (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingCoordinatesReflected (regularPolygonDoublingCoordinates gamma b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro i; exact regularPolygonPhase_neg gamma i
  · intro j; rfl
  · intro j; exact regularPolygonPhase_neg b j
  · exact regularPolygonPhase_zero gamma
  · exact regularPolygonPhase_zero b

/-- The exact source point is GENUINELY admissible for EVERY gamma,b>=1.
Positivity, normalization, reflection and both centre separations are
PROVED, not packaged as hypotheses of a proposed equilibrium point. -/
theorem regularPolygonDoublingCoordinates_admissible (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingCoordinatesAdmissible (regularPolygonDoublingCoordinates gamma b) := by
  refine ⟨regularPolygonDoublingCoordinates_positive gamma b,
    regularPolygonDoublingCoordinates_normalized gamma b,regularPolygonDoublingCoordinates_reflected gamma b,?_,?_⟩
  · change Function.Injective (fun i : ZMod gamma =>
      Complex.exp (((0 : ℝ) : ℂ)+(regularPolygonPhase gamma i : ℂ)*Complex.I))
    simpa only [Complex.ofReal_zero,zero_add] using regularPolygonComplex_injective gamma
  · exact regularPolygonPhase_injective b


end SteklovLean.Realization.Finite


