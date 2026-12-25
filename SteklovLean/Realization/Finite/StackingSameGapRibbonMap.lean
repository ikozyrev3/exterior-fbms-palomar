module

public import SteklovLean.Realization.Finite.StackingSameGapRibbonCycles

@[expose] public section

/-! An explicit combinatorial-map presentation of the one-gap band system.
The edge involution, sheet rotation, and face successor are all represented
on the same finite dart carrier. This is combinatorial topology data; its
geometric realization as the article's pregluing remains a separate theorem. -/
noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Finite

open SameGapBandDart

inductive SameGapRibbonVertex where
  | lowerSheet
  | middleSheet
  | upperSheet
deriving DecidableEq

def sameGapRibbonVertexOfFin (i : Fin 3) : SameGapRibbonVertex :=
  if i.val = 0 then .lowerSheet else if i.val = 1 then .middleSheet else .upperSheet

def sameGapRibbonVertexFinEquiv : SameGapRibbonVertex ≃ Fin 3 where
  toFun
    | .lowerSheet => 0
    | .middleSheet => 1
    | .upperSheet => 2
  invFun := sameGapRibbonVertexOfFin
  left_inv x := by cases x <;> simp [sameGapRibbonVertexOfFin]
  right_inv i := by fin_cases i <;> simp [sameGapRibbonVertexOfFin]

instance : Fintype SameGapRibbonVertex :=
  Fintype.ofEquiv (Fin 3) sameGapRibbonVertexFinEquiv.symm

abbrev SameGapRibbonEdge (n₁ n₂ : ℕ) := Fin n₁ ⊕ Fin n₂

def sameGapDartVertex {n₁ n₂ : ℕ} : SameGapBandDart n₁ n₂ → SameGapRibbonVertex
  | .lower _ => .lowerSheet
  | .firstUpper _ => .middleSheet
  | .secondUpper _ => .middleSheet
  | .upper _ => .upperSheet

def sameGapDartEdge {n₁ n₂ : ℕ} : SameGapBandDart n₁ n₂ → SameGapRibbonEdge n₁ n₂
  | .lower i => .inl i
  | .firstUpper i => .inl i
  | .secondUpper j => .inr j
  | .upper j => .inr j

/-- Untwisted edge pairing of the two ends of each band. -/
def sameGapBandMate {n₁ n₂ : ℕ} : SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂
  | .lower i => .firstUpper i
  | .firstUpper i => .lower i
  | .secondUpper j => .upper j
  | .upper j => .secondUpper j


theorem sameGapBandMate_preserves_edge {n₁ n₂ : ℕ} (d : SameGapBandDart n₁ n₂) :
    sameGapDartEdge (sameGapBandMate d) = sameGapDartEdge d := by
  cases d <;> rfl


/-- Cyclic order around the three sheet vertices, recovered from the explicit
band pairing followed by the declared face successor. -/
def sameGapSheetRotation {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂ :=
  fun d => sameGapBandBoundaryNext hn₁ hn₂ (sameGapBandMate d)


theorem sameGapSheetRotation_preserves_vertex {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (d : SameGapBandDart n₁ n₂) :
    sameGapDartVertex (sameGapSheetRotation hn₁ hn₂ d) = sameGapDartVertex d := by
  cases d with
  | lower i => simp [sameGapSheetRotation, sameGapBandMate, sameGapBandBoundaryNext, sameGapDartVertex]
  | firstUpper i =>
      by_cases h : i.val = 0 <;>
        simp [sameGapSheetRotation, sameGapBandMate, sameGapBandBoundaryNext, sameGapDartVertex, h]
  | secondUpper j =>
      by_cases h : j.val = 0 <;>
        simp [sameGapSheetRotation, sameGapBandMate, sameGapBandBoundaryNext, sameGapDartVertex, h]
  | upper j => simp [sameGapSheetRotation, sameGapBandMate, sameGapBandBoundaryNext, sameGapDartVertex]


theorem sameGapRibbon_vertex_count : Nat.card SameGapRibbonVertex = 3 := by
  calc
    Nat.card SameGapRibbonVertex = Fintype.card SameGapRibbonVertex := Nat.card_eq_fintype_card
    _ = Fintype.card (Fin 3) := Fintype.ofEquiv_card sameGapRibbonVertexFinEquiv.symm
    _ = 3 := Fintype.card_fin 3

theorem sameGapRibbon_edge_count (n₁ n₂ : ℕ) :
    Nat.card (SameGapRibbonEdge n₁ n₂) = n₁ + n₂ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- The vertex orbits of the sheet rotation, as an exact EqvGen relation. -/
def sameGapSheetRotationOrbits {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂ → Prop :=
  Relation.EqvGen (fun a b => sameGapSheetRotation hn₁ hn₂ a = b)

theorem sameGapSheetRotationOrbits_vertex_eq {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a b : SameGapBandDart n₁ n₂}
    (h : sameGapSheetRotationOrbits hn₁ hn₂ a b) :
    sameGapDartVertex a = sameGapDartVertex b := by
  induction h with
  | rel a b hab => subst b; exact (sameGapSheetRotation_preserves_vertex hn₁ hn₂ a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sameGapLowerRotation_orbit_zero {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (i : Fin n₁) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.lower i) (.lower ⟨0, hn₁⟩) := by
  have H : ∀ m, m < n₁ → ∀ j : Fin n₁, j.val = m →
      sameGapSheetRotationOrbits hn₁ hn₂ (.lower j) (.lower ⟨0, hn₁⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm j hj
        by_cases hzero : m = 0
        · have hj0 : j = ⟨0, hn₁⟩ := Fin.ext (hj.trans hzero)
          rw [hj0]
          exact Relation.EqvGen.refl _
        · let k : Fin (n₁ - 1) := ⟨m - 1, by omega⟩
          let p : Fin n₁ := ⟨m - 1, by omega⟩
          have hp : p = (⟨k.val, by omega⟩ : Fin n₁) := by
            apply Fin.ext
            simp [k, p]
          have hnext : cycleNext p = j := by
            rw [hp, cycleNext_succ k]
            apply Fin.ext
            simp [k]
            omega
          have hstep : sameGapSheetRotation hn₁ hn₂ (.lower p) = .lower j := by
            change SameGapBandDart.lower (cycleNext p) = SameGapBandDart.lower j
            rw [hnext]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))
            (ih (m - 1) (by omega) (by omega) p rfl)
  exact H i.val i.isLt i rfl

theorem sameGapUpperRotation_orbit_zero {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (j : Fin n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.upper j) (.upper ⟨0, hn₂⟩) := by
  have H : ∀ m, m < n₂ → ∀ k : Fin n₂, k.val = m →
      sameGapSheetRotationOrbits hn₁ hn₂ (.upper k) (.upper ⟨0, hn₂⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm k hk
        by_cases hzero : m = 0
        · have hk0 : k = ⟨0, hn₂⟩ := Fin.ext (hk.trans hzero)
          rw [hk0]
          exact Relation.EqvGen.refl _
        · let q : Fin (n₂ - 1) := ⟨m - 1, by omega⟩
          let p : Fin n₂ := ⟨m - 1, by omega⟩
          have hp : p = (⟨q.val, by omega⟩ : Fin n₂) := by
            apply Fin.ext
            simp [p, q]
          have hnext : cycleNext p = k := by
            rw [hp, cycleNext_succ q]
            apply Fin.ext
            simp [q]
            omega
          have hstep : sameGapSheetRotation hn₁ hn₂ (.upper p) = .upper k := by
            change SameGapBandDart.upper (cycleNext p) = SameGapBandDart.upper k
            rw [hnext]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))
            (ih (m - 1) (by omega) (by omega) p rfl)
  exact H j.val j.isLt j rfl

theorem sameGapFirstUpperRotation_orbit_zero {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (i : Fin n₁) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.firstUpper i) (.firstUpper ⟨0, hn₁⟩) := by
  have H : ∀ m, m < n₁ → ∀ j : Fin n₁, j.val = m →
      sameGapSheetRotationOrbits hn₁ hn₂ (.firstUpper j) (.firstUpper ⟨0, hn₁⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm j hj
        by_cases hzero : m = 0
        · have hj0 : j = ⟨0, hn₁⟩ := Fin.ext (hj.trans hzero)
          rw [hj0]
          exact Relation.EqvGen.refl _
        · have hpred : (cyclePrev j).val + 1 = m := by
            simpa [hj] using cyclePrev_ne_zero j (by omega)
          have hstep : sameGapSheetRotation hn₁ hn₂ (.firstUpper j) =
              .firstUpper (cyclePrev j) := by
            change sameGapBandBoundaryNext hn₁ hn₂ (.lower j) = _
            simp [sameGapBandBoundaryNext, show j.val ≠ 0 by omega]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
            (ih (cyclePrev j).val (by omega) (by omega) (cyclePrev j) rfl)
  exact H i.val i.isLt i rfl

theorem sameGapSecondUpperRotation_orbit_zero {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (j : Fin n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.secondUpper j) (.secondUpper ⟨0, hn₂⟩) := by
  have H : ∀ m, m < n₂ → ∀ k : Fin n₂, k.val = m →
      sameGapSheetRotationOrbits hn₁ hn₂ (.secondUpper k) (.secondUpper ⟨0, hn₂⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm k hk
        by_cases hzero : m = 0
        · have hk0 : k = ⟨0, hn₂⟩ := Fin.ext (hk.trans hzero)
          rw [hk0]
          exact Relation.EqvGen.refl _
        · have hpred : (cyclePrev k).val + 1 = m := by
            simpa [hk] using cyclePrev_ne_zero k (by omega)
          have hstep : sameGapSheetRotation hn₁ hn₂ (.secondUpper k) =
              .secondUpper (cyclePrev k) := by
            change sameGapBandBoundaryNext hn₁ hn₂ (.upper k) = _
            simp [sameGapBandBoundaryNext, show k.val ≠ 0 by omega]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
            (ih (cyclePrev k).val (by omega) (by omega) (cyclePrev k) rfl)
  exact H j.val j.isLt j rfl

theorem sameGapSecondUpper_zero_to_middle_last {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.secondUpper ⟨0, hn₂⟩)
      (.firstUpper ⟨n₁ - 1, by omega⟩) := by
  apply Relation.EqvGen.rel _ _
  change sameGapBandBoundaryNext hn₁ hn₂ (.upper ⟨0, hn₂⟩) = _
  simp [sameGapBandBoundaryNext]

theorem sameGapFirstUpper_zero_to_middle_last {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ (.firstUpper ⟨0, hn₁⟩)
      (.firstUpper ⟨n₁ - 1, by omega⟩) := by
  have h₁ : sameGapSheetRotationOrbits hn₁ hn₂ (.firstUpper ⟨0, hn₁⟩)
      (.secondUpper ⟨n₂ - 1, by omega⟩) := by
    apply Relation.EqvGen.rel _ _
    change sameGapBandBoundaryNext hn₁ hn₂ (.lower ⟨0, hn₁⟩) = _
    simp [sameGapBandBoundaryNext]
  have h₂ := sameGapSecondUpperRotation_orbit_zero hn₁ hn₂
    (⟨n₂ - 1, by omega⟩ : Fin n₂)
  exact Relation.EqvGen.trans _ _ _ h₁
    (Relation.EqvGen.trans _ _ _ h₂ (sameGapSecondUpper_zero_to_middle_last hn₁ hn₂))

def sameGapRibbonVertexRepresentative {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : SameGapRibbonVertex → SameGapBandDart n₁ n₂
  | .lowerSheet => .lower ⟨0, hn₁⟩
  | .middleSheet => .firstUpper ⟨n₁ - 1, by omega⟩
  | .upperSheet => .upper ⟨0, hn₂⟩

theorem sameGapSheetRotationOrbit_to_representative {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (d : SameGapBandDart n₁ n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ d
      (sameGapRibbonVertexRepresentative hn₁ hn₂ (sameGapDartVertex d)) := by
  cases d with
  | lower i => exact sameGapLowerRotation_orbit_zero hn₁ hn₂ i
  | firstUpper i =>
      exact Relation.EqvGen.trans _ _ _
        (sameGapFirstUpperRotation_orbit_zero hn₁ hn₂ i)
        (sameGapFirstUpper_zero_to_middle_last hn₁ hn₂)
  | secondUpper j =>
      exact Relation.EqvGen.trans _ _ _
        (sameGapSecondUpperRotation_orbit_zero hn₁ hn₂ j)
        (sameGapSecondUpper_zero_to_middle_last hn₁ hn₂)
  | upper j => exact sameGapUpperRotation_orbit_zero hn₁ hn₂ j

theorem sameGapSheetRotationOrbit_iff_same_vertex {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a b : SameGapBandDart n₁ n₂) :
    sameGapSheetRotationOrbits hn₁ hn₂ a b ↔ sameGapDartVertex a = sameGapDartVertex b := by
  constructor
  · exact sameGapSheetRotationOrbits_vertex_eq hn₁ hn₂
  · intro h
    have ha := sameGapSheetRotationOrbit_to_representative hn₁ hn₂ a
    have hb := sameGapSheetRotationOrbit_to_representative hn₁ hn₂ b
    rw [h] at ha
    exact Relation.EqvGen.trans _ _ _ ha hb.symm

def sameGapSheetRotationOrbitSetoid {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Setoid (SameGapBandDart n₁ n₂) :=
  Relation.EqvGen.setoid (fun a b => sameGapSheetRotation hn₁ hn₂ a = b)

def sameGapSheetRotationOrbitEquiv {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Quotient (sameGapSheetRotationOrbitSetoid hn₁ hn₂) ≃ SameGapRibbonVertex := by
  classical
  apply Equiv.ofBijective
    (Quotient.lift sameGapDartVertex (by
      intro a b h
      exact sameGapSheetRotationOrbits_vertex_eq hn₁ hn₂ h))
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    change sameGapDartVertex x = sameGapDartVertex y at hab
    apply Quotient.sound
    exact (sameGapSheetRotationOrbit_iff_same_vertex hn₁ hn₂ x y).mpr hab
  · intro v
    cases v with
    | lowerSheet => exact ⟨Quotient.mk _ (.lower ⟨0, hn₁⟩), rfl⟩
    | middleSheet => exact ⟨Quotient.mk _ (.firstUpper ⟨n₁ - 1, by omega⟩), rfl⟩
    | upperSheet => exact ⟨Quotient.mk _ (.upper ⟨0, hn₂⟩), rfl⟩

theorem sameGapRibbon_sheet_cycle_count {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Nat.card (Quotient (sameGapSheetRotationOrbitSetoid hn₁ hn₂)) = 3 := by
  rw [Nat.card_congr (sameGapSheetRotationOrbitEquiv hn₁ hn₂)]
  exact sameGapRibbon_vertex_count

def sameGapBandMateOrbits {n₁ n₂ : ℕ} :
    SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂ → Prop :=
  Relation.EqvGen (fun a b => sameGapBandMate a = b)

theorem sameGapBandMateOrbits_edge_eq {n₁ n₂ : ℕ} {a b : SameGapBandDart n₁ n₂}
    (h : sameGapBandMateOrbits a b) : sameGapDartEdge a = sameGapDartEdge b := by
  induction h with
  | rel a b hab => subst b; exact (sameGapBandMate_preserves_edge a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def sameGapDartForEdge {n₁ n₂ : ℕ} :
    SameGapRibbonEdge n₁ n₂ → SameGapBandDart n₁ n₂
  | .inl i => .lower i
  | .inr j => .secondUpper j

theorem sameGapDartMateOrbit_to_edgeRepresentative {n₁ n₂ : ℕ}
    (d : SameGapBandDart n₁ n₂) :
    sameGapBandMateOrbits d (sameGapDartForEdge (sameGapDartEdge d)) := by
  cases d with
  | lower _ => exact Relation.EqvGen.refl _
  | firstUpper i =>
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)
  | secondUpper _ => exact Relation.EqvGen.refl _
  | upper j => exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ rfl)

theorem sameGapBandMateOrbit_iff_same_edge {n₁ n₂ : ℕ}
    (a b : SameGapBandDart n₁ n₂) :
    sameGapBandMateOrbits a b ↔ sameGapDartEdge a = sameGapDartEdge b := by
  constructor
  · exact sameGapBandMateOrbits_edge_eq
  · intro h
    have ha := sameGapDartMateOrbit_to_edgeRepresentative a
    have hb := sameGapDartMateOrbit_to_edgeRepresentative b
    rw [h] at ha
    exact Relation.EqvGen.trans _ _ _ ha hb.symm

def sameGapBandMateOrbitSetoid {n₁ n₂ : ℕ} : Setoid (SameGapBandDart n₁ n₂) :=
  Relation.EqvGen.setoid (fun a b => sameGapBandMate a = b)

def sameGapBandMateOrbitEquiv {n₁ n₂ : ℕ} :
    Quotient (sameGapBandMateOrbitSetoid (n₁ := n₁) (n₂ := n₂)) ≃
      SameGapRibbonEdge n₁ n₂ := by
  classical
  apply Equiv.ofBijective
    (Quotient.lift sameGapDartEdge (by
      intro a b h
      exact sameGapBandMateOrbits_edge_eq h))
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    change sameGapDartEdge x = sameGapDartEdge y at hab
    apply Quotient.sound
    exact (sameGapBandMateOrbit_iff_same_edge x y).mpr hab
  · intro e
    refine ⟨Quotient.mk _ (sameGapDartForEdge e), ?_⟩
    cases e <;> rfl

theorem sameGapRibbon_edge_orbit_count (n₁ n₂ : ℕ) :
    Nat.card (Quotient (sameGapBandMateOrbitSetoid (n₁ := n₁) (n₂ := n₂))) = n₁ + n₂ := by
  rw [Nat.card_congr sameGapBandMateOrbitEquiv]
  exact sameGapRibbon_edge_count n₁ n₂


/-- The combinatorial Euler characteristic `V - E + F` of the oriented map;
vertices, bands, and face cycles are the exact quotient orbits of the declared
rotation, edge-pairing, and face-successor permutations. -/
def sameGapRibbonMapEulerCharacteristic {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : ℤ :=
  (Nat.card (Quotient (sameGapSheetRotationOrbitSetoid hn₁ hn₂)) : ℤ) -
  (Nat.card (Quotient (sameGapBandMateOrbitSetoid (n₁ := n₁) (n₂ := n₂))) : ℤ) +
  (Nat.card (Quotient (sameGapBandBoundaryOrbitSetoid hn₁ hn₂)) : ℤ)

theorem sameGapRibbonMap_euler_characteristic {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    sameGapRibbonMapEulerCharacteristic hn₁ hn₂ = 2 := by
  rw [sameGapRibbonMapEulerCharacteristic, sameGapRibbon_sheet_cycle_count hn₁ hn₂,
    sameGapRibbon_edge_orbit_count, sameGapRibbon_boundary_cycle_count hn₁ hn₂]
  rw [Nat.cast_sub (by omega : 1 ≤ n₁ + n₂)]
  push_cast
  omega

/-- The Euler genus of the connected oriented combinatorial map is zero. This
is a combinatorial invariant of the encoded band ordering, not a theorem about
the article's geometric pregluing. -/
def sameGapRibbonEulerGenus {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : ℤ :=
  (2 - sameGapRibbonMapEulerCharacteristic hn₁ hn₂) / 2

theorem sameGapRibbon_combinatorial_genus_zero {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : sameGapRibbonEulerGenus hn₁ hn₂ = 0 := by
  simp [sameGapRibbonEulerGenus, sameGapRibbonMap_euler_characteristic]


