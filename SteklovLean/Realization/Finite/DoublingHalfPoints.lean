module

public import SteklovLean.Realization.Finite.DoublingHalfData
public import SteklovLean.Realization.Finite.DoublingHalfSeamPoints
public import SteklovLean.Realization.Finite.StackNorm

@[expose] public section

/-!
# The source at the half bridges of a doubling

The core, the two collars and the seams of a half bridge together: the source is bounded at every point of the bridge
and at the points of the sheets next to its rim.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale InitialError FieldChord StackHalfBridge
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

theorem sheetSign_cases {e : ℝ} (he : e = 1 ∨ e = -1) : ∃ i : Fin 2, sheetSign i = e := by
  rcases he with rfl | rfl
  · exact ⟨1,by simp [sheetSign]⟩
  · exact ⟨0,by simp [sheetSign]⟩

/-- **The source at a half bridge of a doubling**: at all points of the bridge, and at the points of the sheets near its
centre with horizontal radius at most `41/10 √τ`. -/
theorem doubling_half_points {δ α L S ε : ℝ} (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) (hL : 0 ≤ L) (hS : 0 < S)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∃ κ C ε₀ : ℝ, 0 < κ ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M E r r' : ℝ} {P : U ⊕ V → Set ExteriorAmbient}
        {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ ε₀ → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M → Real.sqrt τ*M ≤ ε₀*d^10 → 0 ≤ E →
      doublingSetting A τ d P → doublingScale A τ d δ P s R →
      (∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖) → separateShells A τ →
      ∀ (_ : wideAtlas A τ d r') (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V),
      (∀ i : Fin 2, ∀ q ∈ baseAway A (Real.sqrt τ),
        centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
        q ∈ collarPatch A τ r' (A.boundaryAngle j) ∧
          0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1) →
      P (.inr j) = range (D.patch a j) → halfBridgeScale D a j (s (.inr j)) →
      halfRings (D.chartBridge a j) τ α S ε E →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      (∀ X ∈ P (.inr j), sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*(E+d⁻¹^20*(τ^2*M^3)))
        (fun X => Ω X*(R X^2*H X)) X) ∧
      ∀ i, ∀ q ∈ verticalSheets A τ d i, centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ →
        let X := outerSheet c (doublingSheets τ d A i) q
        centreRadius A (.inr j) X ≤ 41/10*Real.sqrt τ →
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨κ₁,C₁,hκ₁,hC₁,core⟩ := doubling_half_core (U := U) (V := V) (S := S) ha ha1
  obtain ⟨κ₂,C₂,hκ₂,hC₂,collar⟩ := doubling_half_collar (U := U) (V := V) ha ha1
  obtain ⟨κ₃,C₃,ε₃,hκ₃,hC₃,hε₃,seam⟩ := doubling_half_seam (U := U) (V := V) hδ ha ha1 hL
  let κ := min κ₁ (min κ₂ κ₃)
  have k₁ : κ ≤ κ₁ := min_le_left _ _
  have k₂ : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have k₃ : κ ≤ κ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,C₁+C₂+C₃,min ε₃ (1/400),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [seam,self_mem_nhdsWithin] with d seam hd
  change 0 < d at hd
  intro c A src hm τ M E r r' P s R ht hτ hM hCM hsm hE set hR sep hsep w a D j loc hP hs rings ν H hν hH
  obtain ⟨hv,small,lo₂,lo₁,err,ring⟩ := rings
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp hτ
  have hl : 0 ≤ d⁻¹+|Real.log τ| := by positivity
  have hW : 0 ≤ d⁻¹^20*(τ^2*M^3) := by positivity
  have hCM' : C₃*(d⁻¹+|Real.log τ|) ≤ M :=
    (mul_le_mul_of_nonneg_right (by linarith) hl).trans hCM
  have hsm' : Real.sqrt τ*M ≤ ε₃*d^10 :=
    hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hap : 0 < (D.chartBridge a j).a := hv.2.1.1
  have hlo : 0 < (D.chartBridge a j).a/ε := div_pos hap hε
  have b₁ : C₁*E ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul (by linarith) (by linarith) hE (by positivity)
  have b₂ : C₂*E ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul (by linarith) (by linarith) hE (by positivity)
  have b₃ : C₃*(E+d⁻¹^20*(τ^2*M^3)) ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have seam' (i : Fin 2) := seam A src hm ht t₁ hM hCM' hsm' set hR sep hsep w a D i j (loc i) hP hs hv
    ((ring i).outer.imp fun _ h => ⟨h.1.smooth,h.2⟩) hν hH
  have pos {X : ExteriorAmbient} (hX : X ∈ doublingSurface A τ d P) : 0 < R X := (hR.1 X hX).2
  constructor
  · intro X hX
    have hX' := hX
    rw [hP,D.patch_range a j] at hX'
    obtain ⟨Y,hY,rfl⟩ := hX'
    have mem : halfFrame c (A.boundaryAngle j) Y ∈ doublingSurface A τ d P := .inr (mem_iUnion.mpr ⟨_,hX⟩)
    rcases patch_cases hv hρ hε hε1 hS.le err hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,h₁,h₂,rfl⟩
    · have := (core ht t₂ set hR D a j hP hs hv small hE err hν hH x hx hxS).2.2
      simp only [mul_assoc] at this
      exact this.mono (pos mem) k₁ b₁
    · obtain ⟨i,rfl⟩ := sheetSign_cases he
      rcases le_total (flatRadius y) (7/2*Real.sqrt τ) with h₃ | h₃
      · have h₄ : 2*((D.chartBridge a j).a/ε) ≤ flatRadius y := h₁.elim id fun h => lo₂.trans h
        exact (collar ht t₂ set hR D a j hP hs hv he hlo (by linarith) lo₁ (ring i) hν hH y hy h₄ h₃).2.2.mono
          (pos mem) k₂ b₂
      · exact ((seam' i).1 y hy h₃ h₂).mono (pos mem) k₃ b₃
  · intro i q hq hd' X hX
    exact ((seam' i).2 q hq hd' hX).mono (pos (.inl (mem_iUnion.mpr ⟨i,q,hq,rfl⟩))) k₃ b₃

end SteklovLean.Realization.Finite.StackOuter
