module

public import SteklovLean.Realization.Finite.ReflectionDoublingData

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- One canonical index in EACH reflection orbit, including fixed indices.
The selection uses the ORIGINAL cyclic residue and its canonical Nat value. -/
abbrev EvenReflectionIndex (n : ℕ) [NeZero n] := {i : ZMod n // i.val ≤ (-i).val}

/-- One canonical index in each FREE reflection orbit; fixed angular
equations are excluded only after their actual zero theorem was proved. -/
abbrev FreeReflectionIndex (n : ℕ) [NeZero n] := {i : ZMod n // i.val < (-i).val}

/-- EVERY original reflection orbit is represented by the selected indices. -/
theorem evenReflectionIndex_covers {n : ℕ} [NeZero n] (i : ZMod n) :
    (∃ r : EvenReflectionIndex n, r.1 = i) ∨ (∃ r : EvenReflectionIndex n, r.1 = -i) := by
  by_cases hi : i.val ≤ (-i).val
  · exact Or.inl ⟨⟨i,hi⟩,rfl⟩
  · have hr : (-i).val ≤ (-(-i)).val := by simp only [neg_neg]; omega
    exact Or.inr ⟨⟨-i,hr⟩,rfl⟩


/-- EVERY free original reflection orbit is represented in the angular set. -/
theorem freeReflectionIndex_covers {n : ℕ} [NeZero n] (i : ZMod n) (hi : -i ≠ i) :
    (∃ r : FreeReflectionIndex n, r.1 = i) ∨ (∃ r : FreeReflectionIndex n, r.1 = -i) := by
  rcases lt_trichotomy i.val (-i).val with h | h | h
  · exact Or.inl ⟨⟨i,h⟩,rfl⟩
  · exact (hi (ZMod.val_injective n h.symm)).elim
  · have hr : (-i).val < (-(-i)).val := by simpa only [neg_neg] using h
    exact Or.inr ⟨⟨-i,hr⟩,rfl⟩


/-- Keeping the selected indices loses NO equation of an even family. -/
theorem evenReflection_zero_iff {n : ℕ} [NeZero n] (f : ZMod n → ℝ)
    (hf : ∀ i, f (-i) = f i) :
    (∀ r : EvenReflectionIndex n, f r.1 = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    by_cases hi : i.val ≤ (-i).val
    · exact h ⟨i,hi⟩
    · have hr : (-i).val ≤ (-(-i)).val := by simp only [neg_neg]; omega
      exact (hf i).symm.trans (h ⟨-i,hr⟩)
  · intro h r
    exact h r.1

/-- Keeping only FREE selected indices loses NO equation of an odd family;
fixed indices vanish by proved oddness, not by an assumed zero equation. -/
theorem oddReflection_zero_iff {n : ℕ} [NeZero n] (f : ZMod n → ℝ)
    (hf : ∀ i, f (-i) = -f i) :
    (∀ r : FreeReflectionIndex n, f r.1 = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    rcases lt_trichotomy i.val (-i).val with hi | hi | hi
    · exact h ⟨i,hi⟩
    · have he : -i = i := ZMod.val_injective n hi.symm
      have hh := hf i
      rw [he] at hh
      linarith
    · have hr : (-i).val < (-(-i)).val := by simpa only [neg_neg] using hi
      have hh := h ⟨-i,hr⟩
      rw [hf i] at hh
      linarith
  · intro h r
    exact h r.1

/-- The source independent force vector: full radial, full angular,
boundary angular, with EXACT reflection-allowed original indices. -/
abbrev IndependentDoublingForces (gamma b : ℕ) [NeZero gamma] [NeZero b] :=
  (EvenReflectionIndex gamma → ℝ) × (FreeReflectionIndex gamma → ℝ) × (FreeReflectionIndex b → ℝ)

/-- Independent source heights together with the actual force vector F. -/
abbrev IndependentDoublingResiduals (gamma b : ℕ) [NeZero gamma] [NeZero b] :=
  (EvenReflectionIndex gamma → ℝ) × (EvenReflectionIndex b → ℝ) × IndependentDoublingForces gamma b

variable {c : ℝ} {gamma b : ℕ} [NeZero gamma] [NeZero b]

/-- The ORIGINAL finite force expressions restricted to the allowed indices. -/
def independentFiniteDoublingForces (d : ℝ) (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) :
    IndependentDoublingForces gamma b :=
  (fun r => finiteDoublingFullRadialForce d A r.1,
    fun r => finiteDoublingFullAngularForce d A r.1,
    fun r => finiteDoublingBoundaryForce d A r.1)

/-- The source independent residual vector, using the ACTUAL original
regular values and force derivatives, not proposed limiting formulas. -/
def independentFiniteDoublingResiduals (varsigma d : ℝ) (A : FiniteDoublingData c (ZMod gamma) (ZMod b)) :
    IndependentDoublingResiduals gamma b :=
  (fun r => finiteDoublingFullHeightResidual varsigma d A r.1,
    fun r => finiteDoublingBoundaryHeightResidual varsigma d A r.1,
    independentFiniteDoublingForces d A)


/-- Source positive normalized reflected separated coordinates, with actual
critical annulus range and ORIGINAL strict pole carrier. No residual zero,
force existence, convergence or invertibility conclusion is domain data. -/
abbrev AdmissibleCriticalDoublingCoordinates (gamma b : ℕ) [NeZero gamma] [NeZero b] (d : ℝ) :=
  {y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) //
    d ∈ Ioo (0 : ℝ) (1/2) ∧ DoublingCoordinatesAdmissible y ∧
    ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i}

/-- Literal M_d of the article, on the original admissible source data;
its input has exactly the source seven groups and both normalizations. -/
def criticalDoublingResidualMap (d : ℝ) (y : AdmissibleCriticalDoublingCoordinates gamma b d) :
    IndependentDoublingResiduals gamma b :=
  independentFiniteDoublingResiduals (doublingVarsigma y.1) d (criticalFiniteDoublingData d y.1 y.2.2.2)


/-- Every source admissible compact coordinate set enters the EXACT map
carrier eventually, with ONE threshold for ALL configurations in the set. -/
theorem admissibleCriticalDoublingCoordinates_eventually
    {K : Set (FiniteDoublingCoordinates (ZMod gamma) (ZMod b))} (hK : IsCompact K)
    (hdata : ∀ y ∈ K, DoublingCoordinatesAdmissible y) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ K,
      ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d, z.1 = y := by
  filter_upwards [criticalDoublingCoordinates_eventually_far hK,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d hfar hd0 hdhalf
  intro y hy
  have hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i := by
    intro i
    have hh := hfar y hy i
    linarith
  exact ⟨⟨y,⟨⟨hd0,hdhalf⟩,hdata y hy,hdom⟩⟩,rfl⟩


end SteklovLean.Realization.Finite


