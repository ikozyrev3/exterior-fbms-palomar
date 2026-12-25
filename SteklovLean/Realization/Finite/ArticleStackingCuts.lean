module

public import SteklovLean.Realization.Finite.ArticleStackingPhysicalOrder

@[expose] public section

/-! Horizontal cuts at the incident boundary bridges in the rotated sphere chart. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open Metric

abbrev stackMarks (ell : ℕ) (n : ℕ → ℕ) (k : ℕ) :=
  Σ i : {i : Fin ell // 0 < i.val ∧ (i.val = k-1 ∨ i.val = k)}, Fin (n i.val.val)

def stackCutFrame (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) :=
  articleHalfRecenteringQTransposeLinearIsometry b p
    (articleAnnulusInverseFrameLinear (4/5) θ.toReal 0 Z)

theorem stackCutFrame_test (θ : Real.Angle) (b p ρ : ℝ) (Z : ExteriorAmbient)
    (hne : stackCutFrame θ b p Z + sphereChartXAxis ≠ 0) :
    halfCutTest ρ (stackCutFrame θ b p Z) ↔
      let X := sphereChartInverse (articleHalfRecenteringQTranspose b p
        (articleAnnulusInverseFrameLinear (4/5) θ.toReal 0 Z))
      (4*ρ)^2 ≤ X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2 :=
  halfCutTest_iff hne

variable {ell : ℕ} {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
  (b p : (i : ℕ) → Fin (n i) → ℝ) {k : ℕ}

def stackCentre (j : stackMarks ell n k) :=
  boundaryCylinderPoint (4/5) (a j.1.val.val j.2)

def stackCutTest (ρ : ℝ) (j : stackMarks ell n k) (Z : ExteriorAmbient) :=
  halfCutTest ρ (stackCutFrame (a j.1.val.val j.2) (b j.1.val.val j.2) (p j.1.val.val j.2) Z)

def stackBase (ell : ℕ) (ρ : ℝ) (k : ℕ) :=
  {x : stackCylinder | ∀ j : stackMarks ell n k, ρ ≤ centreDistance (stackCentre a j) x}

def stackCut (ell : ℕ) (ρ : ℝ) (k : ℕ) (u : stackCylinder → ℝ) :=
  stackBase a ell ρ k ∩ ⋂ j : stackMarks ell n k,
    ({x | 16*ρ ≤ centreDistance (stackCentre a j) x} ∪
      outerSheet (4/5) u ⁻¹' {Z | stackCutTest a b p ρ j Z})

theorem stackBase_closed (ρ : ℝ) : IsClosed (stackBase a ell ρ k) := by
  unfold stackBase
  rw [ofPred_forall]
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (centreDistance_continuous (by norm_num : (0:ℝ)<4/5)
      (by norm_num) (stackCentre a j))

theorem stackCut_closed (ρ : ℝ) (u : stackCylinder → ℝ)
    (hu : ContinuousOn (outerSheet (4/5) u) (stackBase a ell ρ k)) :
    IsClosed (stackCut a b p ell ρ k u) := by
  let S := stackBase a ell ρ k
  let f := S.domRestrict (outerSheet (4/5) u)
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp hu
  let T := ⋂ j : stackMarks ell n k, ({x : S | 16*ρ ≤ centreDistance (stackCentre a j) x.val} ∪
    f ⁻¹' {Z | stackCutTest a b p ρ j Z})
  have ht : IsClosed T := by
    apply isClosed_iInter
    intro j
    apply IsClosed.union
    · exact isClosed_le continuous_const ((centreDistance_continuous (by norm_num : (0:ℝ)<4/5)
        (by norm_num) (stackCentre a j)).comp continuous_subtype_val)
    apply IsClosed.preimage hf
    unfold stackCutTest halfCutTest stackCutFrame
    apply isClosed_le <;> fun_prop
  have e : stackCut a b p ell ρ k u = Subtype.val '' T := by
    ext x
    constructor
    · intro h
      exact ⟨⟨x,h.1⟩,mem_iInter.mpr fun j => mem_iInter.mp h.2 j,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,mem_iInter.mpr fun j => mem_iInter.mp hx j⟩
  rw [e]
  exact (stackBase_closed a ρ).isClosedMap_subtype_val _ ht

theorem stackCut_cocompact {ρ : ℝ} (hρ : 0 < ρ) (u : stackCylinder → ℝ) :
    IsCompact (closure ((stackCut a b p ell ρ k u)ᶜ)) := by
  let K := fun j : stackMarks ell n k => annulusCylinderPosition (4/5) ⁻¹'
    closedBall (annulusCylinderPosition (4/5) (stackCentre a j)) (16*ρ)
  have hk : IsCompact (⋃ j, K j) := isCompact_iUnion fun j =>
    (annulusCylinderPosition_isClosedEmbedding (by norm_num : (0:ℝ)<4/5)
      (by norm_num)).isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro x hx
  by_contra h
  have hu (j : stackMarks ell n k) : 16*ρ ≤ centreDistance (stackCentre a j) x := by
    have he : x ∉ K j := fun e => h (mem_iUnion.mpr ⟨j,e⟩)
    unfold K at he
    rw [mem_preimage,mem_closedBall,dist_comm] at he
    exact (not_le.mp he).le
  exact hx ⟨fun j => le_trans (by linarith) (hu j),mem_iInter.mpr (fun j => Or.inl (hu j))⟩

theorem stackBase_retained {τ : ℝ} (ht : 0 < τ) (ht1 : τ < 1) (hs : 12 < |Real.log τ|) :
    stackBase a ell (Real.sqrt τ) k ⊆
      stackRetained ell n a (Real.exp (-(2*|Real.log τ|/3))) k := by
  let s := |Real.log τ|
  let ε := Real.exp (-(2*s/3))
  have he : ε ≤ 1 := Real.exp_le_one_iff.mpr (by unfold s; linarith)
  have hρ : 3 * ε < Real.sqrt τ := by
    have e : Real.sqrt τ = Real.exp (s/6) * ε := by
      unfold ε
      rw [← Real.exp_add,show s/6 + -(2*s/3) = -s/2 by ring,Real.exp_half,
        stacking_exp_neg_abs_log τ ht ht1]
    rw [e]
    exact mul_lt_mul_of_pos_right (by
      have hs' : 12 < s := hs
      linarith [Real.add_one_le_exp (s/6)]) (Real.exp_pos _)
  intro x hx
  have away (i : ℕ) (hi : i = k-1 ∨ i = k) : stackAway ell n a ε i x := by
    intro h j
    let J : stackMarks ell n k := ⟨⟨⟨i,h.2⟩,h.1,hi⟩,j⟩
    by_contra! hlt
    have hn : 0 < neckScale (4/5) := lt_of_lt_of_le (by norm_num) stack_neck
    have bd := ambient_chord_upper hn (stackCentre a J) x he hlt.le
    have hr : annulusRadius (4/5) (stackCentre a J).1 = 4/5 :=
      annulusRadius_boundary (by norm_num) (by norm_num)
    rw [hr] at bd
    have hle := (hx J).trans bd
    linarith [show 0 < ε from Real.exp_pos _]
  exact ⟨away _ (Or.inl rfl),away _ (Or.inr rfl)⟩

open CompactComplementEnds in
theorem stackCut_geometry {E : Type} [Finite E] (N : ℕ → ℕ) (m : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N m v z.2.1 d →
      stackingPhysicalNormalizedEndData N m v q τ |Real.log τ| z →
      let s := |Real.log τ|
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N m v z) s
      let angle := stackingPhysicalAngle N m v z
      let u := fun i : Fin (m+2) => stackingSheetField (m+2) (stackingHeightSourceCount N) angle
        (stackingPhysicalWaist N m v q τ z) α (i.val+1)
      ∀ (offset slope : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ),
      let D := fun i : Fin (m+2) => stackCut angle offset slope (m+2) (Real.sqrt τ) (i.val+1) (u i)
      (∀ i, IsClosed (D i) ∧ IsCompact (closure ((D i)ᶜ))) ∧
      IsClosedEmbedding (fun x : Σ i, ↥(D i) => outerSheet (4/5) (u x.1) x.2.val) ∧
      ∀ P : E → Set ExteriorAmbient, (∀ e, IsCompact (P e)) →
        sheetPunctures (cutSheetUnion (c := 4/5) u D P) (Fin (m+2)) ∧
        Nat.card (SourceEnd ↥(cutSheetUnion (c := 4/5) u D P)) = m+2 := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_closed (C := C) N m hq hq1 hd,
    stack_physical_punctures (E := E) (C := C) N m hq hq1 hd,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-max 12 C))] with τ emb ends ht ht1 small
  change 0 < τ at ht
  have hlog := (Real.log_lt_iff_lt_exp ht).mpr small
  have hs : max 12 C < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  intro v z hz sep data s α angle u offset slope D
  let B := fun i : Fin (m+2) => stackBase angle (m+2) (Real.sqrt τ) (i.val+1)
  let S := stackRetained (m+2) (stackingHeightSourceCount N) angle (Real.exp (-(2*s/3)))
  have sub (i : Fin (m+2)) : B i ⊆ S (i.val+1) :=
    stackBase_retained angle ht ht1 (max_lt_iff.mp hs).1
  have e : IsClosedEmbedding (fun x : Σ i, ↥(B i) => outerSheet (4/5) (u x.1) x.2.val) :=
    emb v z hz sep data B (fun _ => stackBase_closed angle _) sub
  have cl (i) : IsClosed (D i) := by
    apply stackCut_closed
    rw [continuousOn_iff_continuous_domRestrict]
    have he := e.continuous.comp (continuous_sigmaMk (σ := fun j => ↥(B j)) (i := i))
    exact he
  have co (i) : IsCompact (closure ((D i)ᶜ)) :=
    stackCut_cocompact angle offset slope (Real.sqrt_pos.mpr ht) (u i)
  have keep (i : Fin (m+2)) : D i ⊆ S (i.val+1) := fun _ hx => sub i hx.1
  exact ⟨fun i => ⟨cl i,co i⟩,emb v z hz sep data D cl keep,
    fun P hP => ends v z hz (max_lt_iff.mp hs).2 sep data D P cl keep co hP⟩

end SteklovLean.Realization.Finite.BridgeScale
