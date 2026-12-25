module

public import SteklovLean.Realization.Finite.StackingNativeMatching
public import SteklovLean.Realization.Finite.StackingPhysicalBalance

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original first bridge, fixed by the source phase gauge. -/
def stackingFirstNativeBridge (n : ℕ → ℕ) (m : ℕ) :
    StackingNativeBridge (m+2) (stackingHeightSourceCount n) :=
  ⟨⟨1,by simp only [Finset.mem_Ico]; omega⟩,0⟩

/-- Exact interface coordinate of an arbitrary original bridge. -/
def stackingNativeBridgeIndex (n : ℕ → ℕ) (m : ℕ)
    (e : StackingNativeBridge (m+2) (stackingHeightSourceCount n)) : Fin (m+1) :=
  ⟨e.1.val-1,by have hh := Finset.mem_Ico.mp e.1.property; omega⟩

/-- Transport the ORIGINAL prescribed force coordinates to native bridges. -/
def stackingNativePrescribedForce (n : ℕ → ℕ) (m : ℕ) (f : StackingFinitePhases n m)
    (e : StackingNativeBridge (m+2) (stackingHeightSourceCount n)) : ℝ :=
  f.val (stackingNativeBridgeIndex n m e) e.2

theorem stackingNativeBridge_ne_first (n : ℕ → ℕ) (m : ℕ)
    (e : StackingNativeBridge (m+2) (stackingHeightSourceCount n))
    (he : e ≠ stackingFirstNativeBridge n m) :
    ¬(stackingNativeBridgeIndex n m e = 0 ∧ e.2 = 0) := by
  rintro ⟨hi,hj⟩
  have hr : e.1.val = 1 := by
    have hh := congrArg Fin.val hi
    have hm := Finset.mem_Ico.mp e.1.property
    dsimp [stackingNativeBridgeIndex] at hh
    omega
  rcases e with ⟨⟨r,hm⟩,j⟩
  dsimp only at hr
  subst r
  have hj' : j = 0 := hj
  subst j
  exact he rfl

/-- All non-omitted coordinate force equations transport to the exact
native dependent carrier without changing any geometric datum. -/
theorem stackingPhysicalForce_prescribed_native (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ) (f : StackingFinitePhases n m)
    (hf : ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ¬(i=0 ∧ j=0) →
      stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
        (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = f.val i j)
    (e : StackingNativeBridge (m+2) (stackingHeightSourceCount n))
    (he : e ≠ stackingFirstNativeBridge n m) :
    stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha e.1.val e.2 =
      stackingNativePrescribedForce n m f e := by
  have hnon := stackingNativeBridge_ne_first n m e he
  rcases e with ⟨⟨r,hr⟩,j⟩
  have hrpos : r ≠ 0 := by have hm := Finset.mem_Ico.mp hr; omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos
  let i : Fin (m+1) := ⟨a,by have hm := Finset.mem_Ico.mp hr; omega⟩
  have hni : ¬(i=0 ∧ j=0) := hnon
  have hh := hf i j hni
  exact hh

/-- The ACTUAL full map determines the first ORIGINAL physical force
by exactly the article's weighted omitted-force formula. -/
theorem stackingFullMatchingMap_first_native_force (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q s : ℝ)
    (p : StackingNormalizedHeightInput n m) (f : StackingFinitePhases n m)
    (hq : q ≠ 0) (hs : s ≠ 0) (hd : p.1 = 1/s)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (hzero : stackingFullMatchingMap n m v q f p = 0) :
    let alpha := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q (Real.exp (-s)) p) alpha 1 0 =
      -((stackingPhysicalWaist n m v q (Real.exp (-s)) p 1 0)^2)⁻¹ *
        ∑ e ∈ Finset.univ.erase (stackingFirstNativeBridge n m),
          (stackingPhysicalWaist n m v q (Real.exp (-s)) p e.1.val e.2)^2 *
            stackingNativePrescribedForce n m f e := by
  dsimp only
  have hf := (stackingFullMatchingMap_zero_native n m v q s p f hq hs hd delta hdelta hsep hzero).2
  have hh := stackingPhysicalForce_omitted n m v q (Real.exp (-s)) hq (Real.exp_ne_zero _) p
    (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v p) s)
    delta hdelta hsep (stackingFirstNativeBridge n m) (stackingNativePrescribedForce n m f)
    (fun e he => stackingPhysicalForce_prescribed_native n m v q (Real.exp (-s)) p _ f hf e he)
  exact hh


end SteklovLean.Realization.Finite
