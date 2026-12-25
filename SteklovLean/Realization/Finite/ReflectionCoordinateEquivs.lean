module

public import SteklovLean.Realization.Finite.BoundaryShapeInverse

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true

/-- Original even cyclic data, with no normalization or target equation built in. -/
def ReflectedEvenData (n : ℕ) [NeZero n] : Submodule ℝ (ZMod n → ℝ) where
  carrier := {f | ∀ i, f (-i) = f i}
  zero_mem' := by intro i; rfl
  add_mem' := by
    intro f g hf hg i
    change f (-i)+g (-i) = f i+g i
    rw [hf i, hg i]
  smul_mem' := by
    intro a f hf i
    change a*f (-i) = a*f i
    rw [hf i]

/-- Literal reconstruction of even data from the EXACT source representatives. -/
def evenReflectionExtend (n : ℕ) [NeZero n] (f : EvenReflectionIndex n → ℝ) (i : ZMod n) : ℝ :=
  if h : i.val ≤ (-i).val then f ⟨i,h⟩
  else f ⟨-i, by simp only [neg_neg]; omega⟩

theorem evenReflectionExtend_even (n : ℕ) [NeZero n] (f : EvenReflectionIndex n → ℝ)
    (i : ZMod n) : evenReflectionExtend n f (-i) = evenReflectionExtend n f i := by
  rcases lt_trichotomy i.val (-i).val with h | h | h
  · simp [evenReflectionExtend, h.le, not_le.mpr h]
  · have he : -i = i := ZMod.val_injective n h.symm
    rw [he]
  · simp [evenReflectionExtend, h.le, not_le.mpr h]

theorem evenReflectionExtend_selected (n : ℕ) [NeZero n] (f : EvenReflectionIndex n → ℝ)
    (r : EvenReflectionIndex n) : evenReflectionExtend n f r.1 = f r := by
  simp [evenReflectionExtend, r.2]

/-- Literal odd reconstruction; fixed indices have zero value as required by
oddness, while only FREE source representatives supply independent values. -/
def oddReflectionExtend (n : ℕ) [NeZero n] (f : FreeReflectionIndex n → ℝ) (i : ZMod n) : ℝ :=
  if h : i.val < (-i).val then f ⟨i,h⟩
  else if h' : (-i).val < i.val then -f ⟨-i,by simpa only [neg_neg] using h'⟩
  else 0

theorem oddReflectionExtend_odd (n : ℕ) [NeZero n] (f : FreeReflectionIndex n → ℝ)
    (i : ZMod n) : oddReflectionExtend n f (-i) = -oddReflectionExtend n f i := by
  rcases lt_trichotomy i.val (-i).val with h | h | h
  · simp [oddReflectionExtend, h, not_lt.mpr h.le]
  · simp [oddReflectionExtend, h]
  · simp [oddReflectionExtend, h, not_lt.mpr h.le]

theorem oddReflectionExtend_selected (n : ℕ) [NeZero n] (f : FreeReflectionIndex n → ℝ)
    (r : FreeReflectionIndex n) : oddReflectionExtend n f r.1 = f r := by
  simp [oddReflectionExtend, r.2]

/-- Restriction to precisely the original even orbit representatives. -/
def evenReflectionRestriction (n : ℕ) [NeZero n] :
    ReflectedEvenData n →ₗ[ℝ] (EvenReflectionIndex n → ℝ) where
  toFun f r := f.1 r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction to precisely the original free-orbit angular representatives. -/
def oddReflectionRestriction (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n →ₗ[ℝ] (FreeReflectionIndex n → ℝ) where
  toFun f r := f.1 r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evenReflectionRestriction_injective (n : ℕ) [NeZero n] :
    Function.Injective (evenReflectionRestriction n) := by
  intro f g h
  have hp : ∀ i, (f.1-g.1) (-i) = (f.1-g.1) i := by
    intro i
    change f.1 (-i)-g.1 (-i) = f.1 i-g.1 i
    rw [f.2 i, g.2 i]
  have hz := (evenReflection_zero_iff (f.1-g.1) hp).mp (fun r => by
    change f.1 r.1-g.1 r.1 = 0
    exact sub_eq_zero.mpr (congrFun h r))
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (hz i)

theorem oddReflectionRestriction_injective (n : ℕ) [NeZero n] :
    Function.Injective (oddReflectionRestriction n) := by
  intro f g h
  have hp : ∀ i, (f.1-g.1) (-i) = -(f.1-g.1) i := by
    intro i
    change f.1 (-i)-g.1 (-i) = -(f.1 i-g.1 i)
    rw [f.2 i, g.2 i]
    ring
  have hz := (oddReflection_zero_iff (f.1-g.1) hp).mp (fun r => by
    change f.1 r.1-g.1 r.1 = 0
    exact sub_eq_zero.mpr (congrFun h r))
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (hz i)

theorem evenReflectionRestriction_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (evenReflectionRestriction n) := by
  intro f
  refine ⟨⟨evenReflectionExtend n f, evenReflectionExtend_even n f⟩, ?_⟩
  funext r
  exact evenReflectionExtend_selected n f r

theorem oddReflectionRestriction_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (oddReflectionRestriction n) := by
  intro f
  refine ⟨⟨oddReflectionExtend n f, oddReflectionExtend_odd n f⟩, ?_⟩
  funext r
  exact oddReflectionExtend_selected n f r

/-- Exact source all-orbit coordinate equivalence, with no equation lost. -/
def evenReflectionCoordinateEquiv (n : ℕ) [NeZero n] :
    ReflectedEvenData n ≃ₗ[ℝ] (EvenReflectionIndex n → ℝ) :=
  LinearEquiv.ofBijective (evenReflectionRestriction n)
    ⟨evenReflectionRestriction_injective n, evenReflectionRestriction_surjective n⟩

/-- Exact source free-orbit coordinate equivalence, including n=1,2. -/
def oddReflectionCoordinateEquiv (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n ≃ₗ[ℝ] (FreeReflectionIndex n → ℝ) :=
  LinearEquiv.ofBijective (oddReflectionRestriction n)
    ⟨oddReflectionRestriction_injective n, oddReflectionRestriction_surjective n⟩

/-- The GENUINE boundary-phase inverse in the EXACT independent free-orbit
output coordinates of M_0 and M_d. -/
def independentBoundaryShapeEquiv (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n ≃ₗ[ℝ] (FreeReflectionIndex n → ℝ) :=
  (reflectedBoundaryShapeEquiv n).trans (oddReflectionCoordinateEquiv n)


end SteklovLean.Realization.Finite


