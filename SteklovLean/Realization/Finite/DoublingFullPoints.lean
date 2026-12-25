module

public import SteklovLean.Realization.Finite.DoublingFullData
public import SteklovLean.Realization.Finite.DoublingFullSeamPoints
public import SteklovLean.Realization.Finite.DoublingHalfPoints

@[expose] public section

/-!
# The source at a full bridge of a doubling: all points

`full_patch_cases` splits a full bridge into its core and its two graphs. `doubling_full_points` combines the estimates
of the core, the collars and the seam.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The points of a full bridge: the core up to the height `S`, and the two graphs. -/
theorem full_patch_cases {T : FullBridge} {ρ S ε τ α E : ℝ} (hv : T.valid ρ) (tl : T.tailed ρ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (err : bridgeError false T.χ T.a T.k T.b T.c α τ S ε E (uncurry T.B)) {X : ExteriorAmbient} (hX : X ∈ T.patch ρ) :
    (∃ x : Plane, |x.1| ≤ S ∧ |x.2| ≤ 4 ∧ X = T.core x) ∨ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ y : Plane,
      (2*(T.a/ε) ≤ flatRadius y ∨ ρ ≤ flatRadius y) ∧ flatRadius y ≤ 4*ρ ∧ X = flatGraph (T.f e) y := by
  rcases hX with (⟨⟨⟨σ,φ⟩,hr⟩,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩
  · change fullRadius T.χ T.a T.k T.b T.c (σ,φ) ≤ ρ at hr
    have eφ : ((φ.toReal : ℝ) : Real.Angle) = φ := Real.Angle.coe_toReal φ
    by_cases hs : |σ| ≤ S
    · refine .inl ⟨(σ,φ.toReal),hs,(Real.Angle.abs_toReal_le_pi φ).trans (by linarith [Real.pi_lt_four]),?_⟩
      change fullPoint T.χ T.a T.k T.b T.c T.B (σ,φ) = fullPoint T.χ T.a T.k T.b T.c T.B (σ,((φ.toReal : ℝ) : Real.Angle))
      rw [eφ]
    · push Not at hs
      have big := err.2.2 σ φ.toReal (fun h => by simp at h) hs
      rw [← fullRadius_coe,eφ] at big
      have ap : 0 < T.a := hv.2.1.1
      have lo := waist_radius ap hε hε1
      have q0 : 0 < T.a/ε := by positivity
      have r0 : 0 < fullRadius T.χ T.a T.k T.b T.c (σ,φ) := by linarith
      have fin (e : ℝ) (he : e = 1 ∨ e = -1) (h0 : 0 ≤ e*σ) : ∃ y : Plane,
          (2*(T.a/ε) ≤ flatRadius y ∨ ρ ≤ flatRadius y) ∧ flatRadius y ≤ 4*ρ ∧
            fullPoint T.χ T.a T.k T.b T.c T.B (σ,φ) = flatGraph (T.f e) y := by
        have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
        have er := flatRadius_fullRay r0.le φ
        refine ⟨fullRay (fullRadius T.χ T.a T.k T.b T.c (σ,φ)) φ,.inl (by rw [er]; exact big),by rw [er]; linarith,
          (full_core_on_collar hv tl he' (q := (σ,φ)) h0 (by linarith) hr).symm⟩
      rcases le_total 0 σ with h0 | h0
      · exact .inr ⟨1,.inl rfl,fin 1 (.inl rfl) (by linarith)⟩
      · exact .inr ⟨-1,.inr rfl,fin (-1) (.inr rfl) (by linarith)⟩
  · obtain ⟨h₁,h₂⟩ := (mem_fullAnnulus hρ).mp hy
    exact .inr ⟨1,.inl rfl,y,.inr h₁,h₂,rfl⟩
  · obtain ⟨h₁,h₂⟩ := (mem_fullAnnulus hρ).mp hy
    exact .inr ⟨-1,.inr rfl,y,.inr h₁,h₂,rfl⟩

/-- **The source at a full bridge of a doubling**: at all points of the bridge, and at the points of the sheets near its
centre with horizontal radius at most `41/10 √τ`. -/
theorem doubling_full_points {δ α L S ε : ℝ} (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) (hL : 0 ≤ L)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∃ κ C ε₀ : ℝ, 0 < κ ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M E : ℝ} {P : U ⊕ V → Set ExteriorAmbient}
        {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ ε₀ → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M → Real.sqrt τ*M ≤ ε₀*d^10 → 0 ≤ E →
      doublingSetting A τ d P → doublingScale A τ d δ P s R →
      (∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖) → separateShells A τ →
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      (∀ i : Fin 2, fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i)) →
      let T := fullModel h hc hc1 k B gap χ
      P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) '' T.patch (Real.sqrt τ) →
      fullBridgeScale h hc hc1 k B gap χ (P (.inl k)) (s (.inl k)) → fullRings T τ α S ε E →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      (∀ X ∈ P (.inl k), sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*(E+d⁻¹^20*(τ^2*M^3)))
        (fun X => Ω X*(R X^2*H X)) X) ∧
      ∀ i, ∀ q ∈ verticalSheets A τ d i, centreDistance (seamPole A (.inl k)) q < 16*Real.sqrt τ →
        let X := outerSheet c (doublingSheets τ d A i) q
        centreRadius A (.inl k) X ≤ 41/10*Real.sqrt τ →
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨κ₁,C₁,hκ₁,hC₁,core⟩ := doubling_full_core (U := U) (V := V) (S := S) ha ha1
  obtain ⟨κ₂,C₂,hκ₂,hC₂,collar⟩ := doubling_full_collar (U := U) (V := V) ha ha1
  obtain ⟨κ₃,C₃,ε₃,hκ₃,hC₃,hε₃,seam⟩ := doubling_full_seam (U := U) (V := V) hδ ha ha1 hL
  let κ := min κ₁ (min κ₂ κ₃)
  have k₁ : κ ≤ κ₁ := min_le_left _ _
  have k₂ : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have k₃ : κ ≤ κ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,C₁+C₂+C₃,min ε₃ (1/400),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [seam,self_mem_nhdsWithin] with d seam hd
  change 0 < d at hd
  intro c A src hm τ M E P s R ht hτ hM hCM hsm hE set hR sep hsep hc hc1 h k B gap χ bd T hP hs rings ν H hν hH
  obtain ⟨hv,small,lo₂,lo₁,err,ring⟩ := rings
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp hτ
  have hl : 0 ≤ d⁻¹+|Real.log τ| := by positivity
  have hW : 0 ≤ d⁻¹^20*(τ^2*M^3) := by
    have : 0 < M := by linarith
    positivity
  have hCM' : C₃*(d⁻¹+|Real.log τ|) ≤ M :=
    (mul_le_mul_of_nonneg_right (by linarith) hl).trans hCM
  have hsm' : Real.sqrt τ*M ≤ ε₃*d^10 :=
    hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hap : 0 < T.a := hv.2.1.1
  have hlo : 0 < T.a/ε := div_pos hap hε
  have b₁ : C₁*E ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul (by linarith) (by linarith) hE (by positivity)
  have b₂ : C₂*E ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul (by linarith) (by linarith) hE (by positivity)
  have b₃ : C₃*(E+d⁻¹^20*(τ^2*M^3)) ≤ (C₁+C₂+C₃)*(E+d⁻¹^20*(τ^2*M^3)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have seam' (i : Fin 2) := seam A src hm ht t₁ hM hCM' hsm' set hR sep hsep hc hc1 h i k B gap χ (bd i) hP hs hv
    ((ring i).outer.imp fun _ h => ⟨h.1.smooth,h.2⟩) hν hH
  have pos {X : ExteriorAmbient} (hX : X ∈ doublingSurface A τ d P) : 0 < R X := (hR.1 X hX).2
  constructor
  · intro X hX
    have mem : X ∈ doublingSurface A τ d P := .inr (mem_iUnion.mpr ⟨_,hX⟩)
    rw [hP] at hX
    obtain ⟨Y,hY,rfl⟩ := hX
    rcases full_patch_cases hv (full_model_tailed h hc hc1 k B gap χ hv) hρ hε hε1 err hY with
      ⟨x,hxS,hx2,rfl⟩ | ⟨e,he,y,h₁,h₂,rfl⟩
    · have := (core ht t₂ set hR hc hc1 h k B gap χ hP hs hv small hE err hν hH x hxS hx2).2.2
      simp only [mul_assoc] at this
      exact this.mono (pos mem) k₁ b₁
    · obtain ⟨i,rfl⟩ := sheetSign_cases he
      rcases le_total (flatRadius y) (7/2*Real.sqrt τ) with h₃ | h₃
      · have h₄ : 2*(T.a/ε) ≤ flatRadius y := h₁.elim id fun h => lo₂.trans h
        exact (collar ht t₂ set hR hc hc1 h k B gap χ hP hs hv he hlo (by linarith) lo₁ (ring i) hν hH y h₄ h₃).2.2.mono
          (pos mem) k₂ b₂
      · exact ((seam' i).1 y h₃ h₂).mono (pos mem) k₃ b₃
  · intro i q hq hd' X hX
    exact ((seam' i).2 q hq hd' hX).mono (pos (.inl (mem_iUnion.mpr ⟨i,q,hq,rfl⟩))) k₃ b₃

end SteklovLean.Realization.Finite.StackOuter
