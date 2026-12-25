module

public import SteklovLean.Realization.Finite.ArticleAnnulusTubeGlobal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Uniform estimates for the original stacking fields on unbounded retained sets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


abbrev stackCylinder := HalfCylinder (Real.artanh (4/5 : ℝ))

theorem stack_neck : 1/4 ≤ neckScale (4/5) := by
  unfold neckScale
  rw [show (1:ℝ) - (4/5)^2 = (3/5)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/5)]
  norm_num

variable {ell : ℕ} {n : ℕ → ℕ} {angle : (i : ℕ) → Fin (n i) → Real.Angle}
    {waist : (i : ℕ) → Fin (n i) → ℝ} {α : ℕ → ℝ} {ε L H : ℝ}

def stackAway (ell : ℕ) (n : ℕ → ℕ) (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (ε : ℝ) (i : ℕ) (p : stackCylinder) :=
  0 < i ∧ i < ell → ∀ j, ε ≤ cylinderPoleChordSeparation
    (boundaryCylinderPoint (4/5) (angle i j)) p

def stackMass (ell : ℕ) (n : ℕ → ℕ) (waist : (i : ℕ) → Fin (n i) → ℝ) (L : ℝ) :=
  ∀ i, 0 < i ∧ i < ell → ∑ j, |waist i j| ≤ L

def stackPoleBound (ε : ℝ) := 1 / |2 * criticality (4/5)| + |Real.log ε| + modeConstant

theorem stackPoleBound_nonneg (ε : ℝ) : 0 ≤ stackPoleBound ε := by
  have := modeConstant_nonneg
  unfold stackPoleBound
  positivity

theorem stackAway.interface {p : stackCylinder} {i : ℕ} (h : stackAway ell n angle ε i p)
    (he : 0 < ε) (he1 : ε ≤ 1) (hL : 0 ≤ L) (hm : stackMass ell n waist L) :
    ContinuousAt (stackingInterfaceField ell n angle waist i) p ∧
      |stackingInterfaceField ell n angle waist i p| ≤ L * stackPoleBound ε := by
  unfold stackingInterfaceField
  by_cases hi : 0 < i ∧ i < ell
  · simp only [ite_eq_left hi]
    constructor
    · apply tendsto_finsetSum
      intro j _
      have ne : p ≠ boundaryCylinderPoint (4/5) (angle i j) :=
        mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le (h hi j)).ne'
      exact (boundaryCylinderPoleFieldExtension_continuousAt (by norm_num : (0:ℝ)<4/5)
        (by norm_num) (angle i j) p ne).const_mul _
    exact weighted_abs_bound _ (fun j => boundaryCylinderPoleFieldExtension (4/5) (angle i j) p)
      (hm i hi) (stackPoleBound_nonneg ε) (fun j => boundary_relative (by norm_num : (1:ℝ)/2 ≤ 4/5)
        (by norm_num) he he1 p _ (h hi j))
  simp only [ite_eq_right hi,abs_zero]
  exact ⟨continuousAt_const,mul_nonneg hL (stackPoleBound_nonneg ε)⟩

def stackRetained (ell : ℕ) (n : ℕ → ℕ) (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (ε : ℝ) (k : ℕ) := {p | stackAway ell n angle ε (k-1) p ∧ stackAway ell n angle ε k p}

theorem stack_relative (he : 0 < ε) (he1 : ε ≤ 1) (hL : 0 ≤ L)
    (hm : stackMass ell n waist L) (k : ℕ) (ha : |α k| ≤ H)
    (p : stackCylinder) (hp : p ∈ stackRetained ell n angle ε k) :
    ContinuousAt (stackingSheetField ell n angle waist α k) p ∧
    |stackingSheetField ell n angle waist α k p| ≤
      (11 * H + 2 * L * stackPoleBound ε) * ‖annulusCylinderPosition (4/5) p‖ := by
  obtain ⟨ca,ba⟩ := stackAway.interface hp.1 he he1 hL hm
  obtain ⟨cb,bb⟩ := stackAway.interface hp.2 he he1 hL hm
  have ht : Continuous (fun q : stackCylinder => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  constructor
  · exact ((continuousAt_const.mul (((upsilon_contDiff (4/5)).continuous.comp ht).continuousAt)).add
      ca).sub cb
  unfold stackingSheetField
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul]
  have bu := upsilon_relative (by norm_num : (1:ℝ)/2 ≤ 4/5) (by norm_num) stack_neck p
    p.1.property le_rfl
  have bx := annulusCylinderPosition_exterior (by norm_num : (0:ℝ)<4/5) (by norm_num) p
  have hH := (abs_nonneg _).trans ha
  linarith [mul_le_mul ha bu (abs_nonneg _) hH,
    mul_le_mul_of_nonneg_left bx (mul_nonneg hL (stackPoleBound_nonneg ε))]

theorem stack_tube_control :
    ∃ η : ℝ, 0 < η ∧ ∀ {ell : ℕ} {n : ℕ → ℕ}
      {angle : (i : ℕ) → Fin (n i) → Real.Angle}
      {waist : (i : ℕ) → Fin (n i) → ℝ} {α : ℕ → ℝ} {ε L H : ℝ},
      0 < ε → ε ≤ 1 → 0 ≤ L → stackMass ell n waist L →
      (∀ k ∈ Finset.Icc 1 ell, |α k| ≤ H) → 11 * H + 2 * L * stackPoleBound ε ≤ η →
      let v := stackingSheetField ell n angle waist α
      let f := fun k => outerSheet (4/5) (v k)
      let S := stackRetained ell n angle ε
      (∀ k ∈ Finset.Icc 1 ell, ∀ D ⊆ S k, IsClosed D →
        IsClosedEmbedding (D.domRestrict (f k)) ∧ IsProperMap (D.domRestrict (f k)) ∧
        ∀ p ∈ D, ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition (4/5) p)
          (articleAnnulusCylinderNormal (4/5) p) (v k p) y ↔ f k p = y) ∧
      ∀ k ∈ Finset.Icc 1 ell, ∀ l ∈ Finset.Icc 1 ell, ∀ p ∈ S k, ∀ q ∈ S l,
        f k p = f l q ↔ p = q ∧ v k p = v l q := by
  obtain ⟨δ,hδ,hg⟩ := annulusTube_global_wide
  obtain ⟨μ,hμ,ho⟩ := outerSheet_proper
  refine ⟨min δ μ,by positivity,?_⟩
  intro ell n angle waist α ε L H he he1 hL hm ha hs v f S
  have rel (k) (hk : k ∈ Finset.Icc 1 ell) (p) (hp : p ∈ S k) :=
    stack_relative he he1 hL hm k (ha k hk) p hp
  have sep (k) (hk : k ∈ Finset.Icc 1 ell) (l) (hl : l ∈ Finset.Icc 1 ell)
      (p) (hp : p ∈ S k) (q) (hq : q ∈ S l) : f k p = f l q ↔ p = q ∧ v k p = v l q := by
    constructor
    · exact hg (by norm_num : (1:ℝ)/2 ≤ 4/5) le_rfl stack_neck p q (v k p) (v l q)
        ((rel k hk p hp).2.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hs).1 (norm_nonneg _)))
        ((rel l hl q hq).2.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hs).1 (norm_nonneg _)))
    rintro ⟨rfl,e⟩
    change annulusTube (4/5) p (v k p) = annulusTube (4/5) p (v l p)
    rw [e]
  refine ⟨?_,sep⟩
  intro k hk D sub cl
  obtain ⟨_,proper,_,exp⟩ := ho (by norm_num : (0:ℝ) < 4/5) (by norm_num) D (v k) cl
    (fun p hp => (rel k hk p (sub hp)).1.continuousWithinAt) (fun p hp =>
      (rel k hk p (sub hp)).2.trans (mul_le_mul_of_nonneg_right (le_min_iff.mp hs).2 (norm_nonneg _)))
  exact ⟨IsClosedEmbedding.of_continuous_injective_isClosedMap proper.continuous
    (fun p q e => Subtype.ext ((sep k hk k hk p.val (sub p.property) q.val (sub q.property)).mp e).1)
    proper.isClosedMap,proper,exp⟩

end SteklovLean.Realization.Finite.BridgeScale
