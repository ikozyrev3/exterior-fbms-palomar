module

public import SteklovLean.Realization.Finite.DoublingSheetSetting
public import SteklovLean.Realization.Finite.StackBridgeCore

@[expose] public section

/-!
# The bridges of a doubling: neighbourhoods and the cores of the half bridges

A half bridge of the doubling is a `StackHalfBridge` placed by `halfFrame`, so the estimate `bridge_core_source`
applies to it.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- Points of a bridge which are not on the seam have the bridge as a neighbourhood in the surface. -/
theorem doublingSetting.patch_nhds (H : doublingSetting A τ d P) {e : U ⊕ V} {X : ExteriorAmbient}
    (hX : X ∈ P e) (hr : centreRadius A e X ≠ 4*Real.sqrt τ) : P e ∈ 𝓝[doublingSurface A τ d P] X := by
  let B : Fin 2 ⊕ (U ⊕ V) → Set ExteriorAmbient :=
    Sum.elim (fun i => outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i) P
  have hB : ∀ k, IsClosed (B k) := by
    rintro (k | f)
    · have h := (sheet_closedEmbedding H.family k).isClosed_range
      rwa [range_domRestrict] at h
    · exact H.patch_closed f
  refine piece_nhds (A := B) hB (k := .inr e) ?_ ?_
  · rintro Y (hY | hY)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hY
      exact mem_iUnion.mpr ⟨.inl k,hk⟩
    · obtain ⟨f,hf⟩ := mem_iUnion.mp hY
      exact mem_iUnion.mpr ⟨.inr f,hf⟩
  · rintro (k | f) hne hm
    · exact hr (H.contact e X (mem_iUnion.mpr ⟨k,hm⟩) hX).1
    · exact disjoint_left.mp (H.patch_disjoint fun h => hne (congrArg Sum.inr h)) hm hX

/-- **The cores of the half bridges of a doubling.** For `|σ| ≤ S` the source is bounded by a multiple of the bound
`E` of the bridge estimate. -/
theorem doubling_half_core {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {c τ d δ r ε E : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ 1/400 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      ∀ (D : HalfInputs V) (a : collarAtlas A τ d r) (j : V), P (.inr j) = range (D.patch a j) →
      halfBridgeScale D a j (s (.inr j)) → (D.chartBridge a j).valid (Real.sqrt τ) →
      4*((D.chartBridge a j).a*Real.cosh (S+1)) ≤ Real.sqrt τ → 0 ≤ E →
      bridgeError true (D.chartBridge a j).χ (D.chartBridge a j).a (D.chartBridge a j).k 0 (D.chartBridge a j).c
        α τ S ε E (Function.uncurry (D.chartBridge a j).B) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ x ∈ halfStrip, |x.1| ≤ S →
        let X := halfFrame c (A.boundaryAngle j) (coreChart (D.chartBridge a j) x)
        X ∈ doublingSurface A τ d P ∧ R X = (D.chartBridge a j).a*Real.cosh x.1 ∧
          sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*E) (fun X => Ω X*R X^2*H X) X := by
  obtain ⟨κ,C,hκ,hC,core⟩ := bridge_core_source (S := S) ha ha1
  refine ⟨κ,C,hκ,hC,?_⟩
  intro c τ d δ r ε E A P s R ht hρ1 set hR D a j hP hs V₀ small hE err ν H hν hH x hx hxS
  let ρ := Real.sqrt τ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hρ1
  let B := D.chartBridge a j
  let L := halfFrame c (A.boundaryAngle j)
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := id V₀
  change 4*(B.a*Real.cosh (S+1)) ≤ ρ at small
  have eP : P (.inr j) = L '' range (B.rectangle ρ) := hP.trans (D.patch_range a j)
  obtain ⟨⟨s₁,s₂⟩,s₃,_⟩ := hs
  have pt (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) :
      L (coreChart B y) ∈ P (.inr j) ∧ s (.inr j) (L (coreChart B y)) = B.a*Real.cosh y.1 ∧
        B.a*Real.cosh y.1 ≤ ρ/4 := by
    have ch : Real.cosh y.1 ≤ Real.cosh (S+1) := by
      rw [Real.cosh_le_cosh]; exact h.trans (le_abs_self _)
    have h₂ := mul_le_mul_of_nonneg_left ch d1.le
    have h₁ := (forced_factor_bounds c1 c2 c3 c4 c5 d1 (σ := y.1) (k := B.k) (c := B.c)
      (φ := y.2) (by
        have : 0 ≤ B.a*(4+|B.k|/2) := by have := d1; positivity
        linarith) (by linarith) hy).2
    have h₃ := s₃ y ⟨hy,by
      change forcedFactor B.χ B.a B.k B.c y.1 y.2 ≤ ρ
      linarith⟩
    exact ⟨hP ▸ h₃.1,h₃.2,by linarith⟩
  have scale (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) : R (L (coreChart B y)) = B.a*Real.cosh y.1 := by
    obtain ⟨m₁,m₂,_⟩ := pt y hy h
    rw [hR.2.1 _ _ m₁,m₂]
  have sub : L '' range (B.rectangle ρ) ⊆ doublingSurface A τ d P := fun X hX =>
    .inr (mem_iUnion.mpr ⟨.inr j,eP ▸ hX⟩)
  have near (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) :
      L '' range (B.rectangle ρ) ∈ 𝓝[doublingSurface A τ d P] (L (coreChart B y)) := by
    obtain ⟨m₁,m₂,m₃⟩ := pt y hy h
    rw [← eP]
    refine set.patch_nhds m₁ fun e => ?_
    have h₁ : s (.inr j) (L (coreChart B y)) = centreRadius A (.inr j) (L (coreChart B y)) :=
      s₂ _ (hP ▸ m₁) (by rw [e]; linarith)
    rw [m₂,e] at h₁
    linarith
  have xS : |x.1| ≤ S+1 := by linarith
  refine ⟨.inr (mem_iUnion.mpr ⟨_,(pt x hx xS).1⟩),scale x hx xS,?_⟩
  change sourceBoundAt _ (R (L (coreChart B x))) α κ (C*E) _ (L (coreChart B x))
  rw [scale x hx xS]
  exact core V₀ (by linarith) small hE err near sub scale hν hH x hx hxS

end SteklovLean.Realization.Finite.StackOuter
