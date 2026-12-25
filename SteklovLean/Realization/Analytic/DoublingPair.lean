module

public import SteklovLean.Realization.Analytic.DoublingFamilyExists
public import SteklovLean.Realization.Analytic.DoublingHeightReflection
public import SteklovLean.Realization.Analytic.DoublingSheetFamily
public import SteklovLean.Realization.Analytic.MoveMirror
public import SteklovLean.Realization.Analytic.NonlinearOfCharts
public import SteklovLean.Realization.Analytic.ScaleFamilyTransport
public import SteklovLean.Realization.Assembly.DoublingFamily
public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **One family of doublings, two exponents.** `γ, b ≥ 1`. For each force of the ball one member of the common family with one choice of the charts of the collars. The same surfaces in the same charts are a `DoublingOperatorFamily` for the
exponent `α` and one for the larger exponent `α'`; the scale functions are the same, the radii and matrices of the height norms are different. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Assembly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_5b8774f8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **The scale functions of the family.** One function for each sheet of the surface of the force `0`, moved by the maps of the sheets. They do not depend on the radii and matrices of the height norms: the conclusion holds for all `κ'`, `G'`. They are invariant under the reflection `θ ↦ -θ`. -/
theorem exists_moved_scales (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ k : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2),
    ∀ (z : ForceBall γ b d → AdmissibleCriticalDoublingCoordinates γ b d), (∀ F, (z F).val = input γ b (branchRadius γ b) d F.1) →
      ∀ (κ : ForceBall γ b d → Bool → Fin γ ⊕ Fin b → ℝ) (G : ForceBall γ b d → Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
      (∀ F r, SheetHeightRadii (sheetTau (β := b) (matchedHeights (referenceData γ b d (z F)))) (mixAngle (matchedFullAngles (referenceData γ b d (z F))) (matchedHalfAngles (referenceData γ b d (z F))))
        (sheetHole (5 / 2 * Real.sqrt (referenceWaist γ b d)) (matchedHeights (referenceData γ b d (z F)))) (κ F r) (k * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k)) →
      ∃ 𝔯 : ForceBall γ b d → ∀ _ : Bool, FilledCylinder (filledDoublingA d) → ℝ, (∀ F r p, 𝔯 F r (cylReflect 0 p) = 𝔯 F r p) ∧
        ∀ (κ' : ForceBall γ b d → Bool → Fin γ ⊕ Fin b → ℝ) (G' : ForceBall γ b d → Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (α : ℝ≥0) (δ : ℝ),
        let m : ForceBall γ b d → Bool → SheetMarks γ b d := fun F r => doublingSheetMarks (z F) (κ' F r) (G' F r)
        (∀ F r, ∀ p ∈ sheetClosedDomain (sheetTau (m F r).tF) (mixAngle (m F r).θF (m F r).θH) (sheetHole (doublingSheetBase γ b hd hd1 α δ).R (m F r).tF), 0 ≤ 𝔯 F r p) ∧
        (∀ F r p, 𝔯 F r (cylinderMap (filledDoublingA d) (doublingMove γ b (m (zeroForce γ b d) r) F.1) p) = 𝔯 (zeroForce γ b d) r p) ∧
        ∀ F, ∃ K r1, IsReferenceScaleFamily (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (m F r)).T) (doublingSheetBase γ b hd hd1 α δ).R 12 12 K1 d⁻¹ 20 K r1 (𝔯 F) := by
  obtain ⟨K0, hK0, scales⟩ := normalized_reference_scales γ b
  obtain ⟨K1, hK1, trans⟩ := doubling_scale_transport γ b (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3) (Nat.one_le_cast.mpr hK0 : (1 : ℝ) ≤ K0) 10
  refine ⟨K1, hK1, fun k => ?_⟩
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b (α := 1) (by norm_num) (by norm_num) le_rfl zero_le_one k
  filter_upwards [scales, trans, links, eventually_matched_centres γ b, doubling_moveInv_reflect γ b] with d scales trans links cen refl
  obtain ⟨hd, scales⟩ := scales
  obtain ⟨_, hd1, trans⟩ := trans
  obtain ⟨_, _, links⟩ := links
  refine ⟨hd, hd1, fun z hz κ G rad => ?_⟩
  have nF (F : ForceBall γ b d) : ‖F.1‖ ≤ d ^ 2 := mem_closedBall_zero_iff.mp F.2
  let o := zeroForce γ b d
  obtain ⟨K, r1, 𝔯₀, h𝔯₀, fam, inv⟩ := scales 0 (nF o) hd1 _ _ _ (cen hd 0 (nF o) (z o) (hz o)) (κ o) (G o)
  rw [one_div] at fam
  let m₀ : Bool → SheetMarks γ b d := fun r => doublingSheetMarks (z o) (κ o r) (G o r)
  refine ⟨fun F r p => 𝔯₀ r (cylinderMap (filledDoublingA d) (moveInv (moveRadius γ b) (sheetTau (m₀ r).tF) (mixAngle (m₀ r).θF (m₀ r).θH) (forceShift γ b d F.1) (heightDilation (sheetTau (m₀ r).tF) (forceShift γ b d F.1))) p), fun F r p => ?_, ?_⟩
  · obtain ⟨-, -, l2⟩ := links F.1 (nF F) (z o) (z F) (hz o) (hz F) (κ o r) (κ F r) (G o r) (G F r) (rad o r) (rad F r)
    obtain ⟨_, _, s2, -⟩ := l2.exists_map
    refine (congrArg (𝔯₀ r) (s2.cylinderMap_reflect (refl hd hd1 F.1 (nF F) (z o) (z F) (hz o) (hz F) (κ o r) (G o r)) p)).trans ?_
    exact (doubling_sheet_reflection hd hd1 1 0 (z o) (κ o r) (G o r)).scale_invariant (inv r) _
  intro κ' G' α δ m
  have tr (F : ForceBall γ b d) := trans F.1 (nF F) (z o) (z F) (hz o) (hz F) α δ (κ o) (κ' F) (G o) (G' F) K r1 𝔯₀ fam
  have lk (F : ForceBall γ b d) (r : Bool) := links F.1 (nF F) (z o) (z F) (hz o) (hz F) (κ o r) (κ F r) (G o r) (G F r) (rad o r) (rad F r)
  refine ⟨fun F => (tr F).1, fun F r q => ?_, fun F => ?_⟩
  · obtain ⟨sm, l1, l2⟩ := lk F r
    obtain ⟨_, _, s1, -⟩ := l1.exists_map
    obtain ⟨_, _, s2, -⟩ := l2.exists_map
    refine (congrArg (𝔯₀ r) (s1.cylinderMap_leftInverse s2 sm.inv_map q)).trans ?_
    exact (congrArg (𝔯₀ r) (cylinderMap_of_eq (fun x => (lk o r).1.inv_eq (moveMap_force_zero _ d _ _ x)) q)).symm
  · have := (tr F).2
    norm_num at this
    exact this

/-- **A member of the common family with charts of the collars.** -/
structure ChartedDoubling (γ b : ℕ) [NeZero γ] [NeZero b] (P : DoublingParameters) {d : ℝ} (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (flow : Phase × ℝ → Phase) (χ : ℝ → ℝ) (α C₂ ρh Qh C₅ ρf Qf : ℝ)
    (F : IndependentDoublingForces γ b) where
  X : SteklovLean.Realization.Assembly.DoublingData γ b P.r d
  member : DoublingMember χ α P F X
  ZF : Bool → Fin γ → ℂ → ExteriorAmbient
  ZH : Bool → Fin b → ℂ → ExteriorAmbient
  goodF : ∀ r j, FullCollarBoth flow hc hc1 X.h (residue γ j) (X.B (residue γ j)) (X.gap (residue γ j)) (endSign r) C₅ ρf Qf (ZF r j)
  goodH : ∀ r j, HalfCollarBoth flow X.a (residue b j) (X.V (residue b j)) (X.v (residue b j)) (endSign r) C₂ ρh Qh (ZH r j)

/-- The radii of the norm for one surface. -/
abbrev RadiiFor (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (z : AdmissibleCriticalDoublingCoordinates γ b d) (k : ℕ) (κ : Bool → Fin γ ⊕ Fin b → ℝ) : Prop :=
  ∀ r, SheetHeightRadii (sheetTau (β := b) (matchedHeights (referenceData γ b d z))) (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)))
    (sheetHole (5 / 2 * Real.sqrt (referenceWaist γ b d)) (matchedHeights (referenceData γ b d z))) (κ r) (k * (1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))|) ^ k)

namespace ChartedDoubling
variable {γ b : ℕ} [NeZero γ] [NeZero b] {P : DoublingParameters} {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ℝ → ℝ}
  {α C₂ ρh Qh C₅ ρf Qf : ℝ} {F : IndependentDoublingForces γ b}

/-- The surface with radii `κ` and matrices `G`, for an exponent `a` for which the bridge data are bounded by `Kf`, `Kh`. -/
def glued (S : ChartedDoubling γ b P hc hc1 flow χ α C₂ ρh Qh C₅ ρf Qf F) (hd : 0 < d) (hd1 : d ≤ 1 / 2) {a Kf Kh : ℝ} (hF : ∀ i, fullMatchedData (referenceData γ b d S.X.z) (referenceWaist γ b d) d a Kf i (S.X.B i) (S.X.gap i))
    (hH : ∀ j, forcedHalfData (referenceData γ b d S.X.z) (referenceWaist γ b d) d a Kh j (S.X.V j) (S.X.v j)) (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) {k : ℕ} (rad : RadiiFor γ b S.X.z k κ) :
    GluedDoubling γ b hd hd1 hc hc1 a P.r Kf Kh (max C₂ C₅) C₂ k F where
  z := S.X.z
  hz := S.member.2.1.1
  h := S.X.h
  a := S.X.a
  B := S.X.B
  gap := S.X.gap
  P := S.X.V
  v := S.X.v
  dataF := hF
  dataH := hH
  ZF := S.ZF
  ZH := S.ZH
  graphF := fun r j => (S.goodF r j).2.1.mono (referenceWaist_pos (γ := γ) (b := b) d).le (le_max_right _ _)
  graphH := fun r j => (S.goodH r j).1.mono (referenceWaist_pos (γ := γ) (b := b) d).le (le_max_left _ _)
  near := fun r j => (S.goodH r j).2.2.1
  κ := κ
  G := G
  radii := rad
end ChartedDoubling

/-- **The family for the exponents `α`, `α'` and the weights `δ`, `δ'`.** -/
structure DoublingPair (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (flow : Phase × ℝ → Phase) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ)
    (P : DoublingParameters) (C₂ ρh Qh C₅ ρf Qf : ℝ) (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (α' : ℝ≥0) (hα1' : (α' : ℝ) ≤ 1) (δ δ' K1 c0 : ℝ) (k k' : ℕ) where
  S : ∀ F : ForceBall γ b d, ChartedDoubling γ b P hc hc1 flow χ.χ α' C₂ ρh Qh C₅ ρf Qf F.1
  dataF : ∀ F i, fullMatchedData (referenceData γ b d (S F).X.z) (referenceWaist γ b d) d α (4 * P.K) i ((S F).X.B i) ((S F).X.gap i)
  dataH : ∀ F j, forcedHalfData (referenceData γ b d (S F).X.z) (referenceWaist γ b d) d α (4 * P.L) j ((S F).X.V j) ((S F).X.v j)
  κ : ForceBall γ b d → Bool → Fin γ ⊕ Fin b → ℝ
  G : ForceBall γ b d → Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)
  rad : ∀ F, RadiiFor γ b (S F).X.z k (κ F)
  κ' : ForceBall γ b d → Bool → Fin γ ⊕ Fin b → ℝ
  G' : ForceBall γ b d → Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)
  rad' : ∀ F, RadiiFor γ b (S F).X.z k' (κ' F)
  hF : ∀ (F : ForceBall γ b d) e, neckDNThreshold ≤ neckLen γ b hd F.1 (.inl e)
  hH : ∀ (F : ForceBall γ b d) e, neckDNThreshold ≤ neckLen γ b hd F.1 (.inr e)
  𝔯 : ForceBall γ b d → ∀ _ : Bool, FilledCylinder (filledDoublingA d) → ℝ
  h𝔯 : ∀ F r, ∀ p ∈ sheetClosedDomain (sheetTau (doublingSheetMarks (S F).X.z (κ F r) (G F r)).tF) (mixAngle (doublingSheetMarks (S F).X.z (κ F r) (G F r)).θF (doublingSheetMarks (S F).X.z (κ F r) (G F r)).θH)
    (sheetHole (doublingSheetBase γ b hd hd1 α δ).R (doublingSheetMarks (S F).X.z (κ F r) (G F r)).tF), 0 ≤ 𝔯 F r p
  moved : ∀ F r p, 𝔯 F r (cylinderMap (filledDoublingA d) (doublingMove γ b (doublingSheetMarks (S (zeroForce γ b d)).X.z (κ (zeroForce γ b d) r) (G (zeroForce γ b d) r)) F.1) p) = 𝔯 (zeroForce γ b d) r p
  scale : ∀ F, ∃ K r1, IsReferenceScaleFamily (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks (S F).X.z (κ F r) (G F r))).T) (doublingSheetBase γ b hd hd1 α δ).R 12 12 K1 d⁻¹ 20 K r1 (𝔯 F)
  D : ∀ F, PieceDifferences (hF F) (hH F) (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks (S F).X.z (κ F r) (G F r))).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝔯 F) (h𝔯 F)
  reads : ∀ F, (D F).Reads hα1 (((S F).glued hd hd1 (dataF F) (dataH F) (κ F) (G F) (rad F)).charts χ.χ ψ α δ)
  D' : ∀ F, PieceDifferences (hF F) (hH F) (fun r => ((doublingSheetBase γ b hd hd1 α' δ').sheet (doublingSheetMarks (S F).X.z (κ' F r) (G' F r))).T) (doublingSheetBase γ b hd hd1 α' δ').pos α' δ' c0 (𝔯 F) (h𝔯 F)
  reads' : ∀ F, (D' F).Reads hα1' (((S F).glued hd hd1 (S F).member.2.1.2.2.1 (S F).member.2.1.2.2.2.1 (κ' F) (G' F) (rad' F)).charts χ.χ ψ α' δ')

namespace DoublingOperatorFamily
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1}
  {δ C Λ0 K1 c0 : ℝ} {N0 : ℕ} {r₃ Kf Kh CZ CH : ℝ} {k : ℕ} (𝓕 : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ C Λ0 K1 c0 N0 r₃ Kf Kh CZ CH k)

/-- The remainder maps of lem:nonlinear for all surfaces of the family. -/
def HasRemainders (flow : Phase × ℝ → Phase) (ρ K : ℝ) : Prop :=
  ∀ F, ((𝓕.W F).charts χ.χ ψ α δ).HasRemainder (α := α) (𝓕.hF F) (𝓕.hH F) (doublingSheetBase γ b hd hd1 α δ).pos δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) flow ρ K

/-- The initial errors of all surfaces of the family are at most `R` after the inverse of norm `2 s`. -/
def HasInitial (flow : Phase × ℝ → Phase) (s R : ℝ) : Prop :=
  ∀ F, ∃ Y : BrokenData (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r)).T) (doublingSheetBase γ b hd hd1 α δ).pos α δ c0 (𝓕.𝔯 F) (𝓕.h𝔯 F) (fun e => neckLen γ b hd F.1 (.inl e)) (fun e => neckLen γ b hd F.1 (.inr e)),
    ((𝓕.W F).charts χ.χ ψ α δ).ReadsInitial flow Y ∧ 4 * s * ‖Y‖ ≤ R

/-- The conditions on the sheets of all surfaces of the family. -/
def AreAdmissible : Prop :=
  ∀ F, ∃ K r1 : Bool → ℝ, ∀ r, SheetOperatorData.Admissible ⟨(doublingSheetBase γ b hd hd1 α δ).sheet (𝓕.marks F r), c0, 𝓕.𝔯 F r, 𝓕.h𝔯 F r⟩ C Λ0 (K r) (r1 r) (k * (1 + |Real.log (doublingSheetBase γ b hd hd1 α δ).R|) ^ k)
end DoublingOperatorFamily

namespace DoublingPair
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {hd : 0 < d} {hd1 : d ≤ 1 / 2} {hc : 0 < realizationCriticalParameter d} {hc1 : realizationCriticalParameter d < 1} {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {P : DoublingParameters} {C₂ ρh Qh C₅ ρf Qf : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {α' : ℝ≥0} {hα1' : (α' : ℝ) ≤ 1} {δ δ' K1 c0 : ℝ} {k k' : ℕ}

/-- The family for the smaller exponent. -/
def low (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k') : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α hα1 δ 12 12 K1 c0 20 P.r (4 * P.K) (4 * P.L) (max C₂ C₅) C₂ k where
  W := fun F => (𝓠.S F).glued hd hd1 (𝓠.dataF F) (𝓠.dataH F) (𝓠.κ F) (𝓠.G F) (𝓠.rad F)
  hF := 𝓠.hF
  hH := 𝓠.hH
  𝔯 := 𝓠.𝔯
  h𝔯 := 𝓠.h𝔯
  moved := 𝓠.moved
  scale := 𝓠.scale
  D := 𝓠.D
  reads := 𝓠.reads

/-- The family for the larger exponent. -/
def high (𝓠 : DoublingPair γ b hd hd1 hc hc1 flow χ ψ P C₂ ρh Qh C₅ ρf Qf α hα1 α' hα1' δ δ' K1 c0 k k') : DoublingOperatorFamily γ b hd hd1 hc hc1 χ ψ α' hα1' δ' 12 12 K1 c0 20 P.r P.K P.L (max C₂ C₅) C₂ k' where
  W := fun F => (𝓠.S F).glued hd hd1 (𝓠.S F).member.2.1.2.2.1 (𝓠.S F).member.2.1.2.2.2.1 (𝓠.κ' F) (𝓠.G' F) (𝓠.rad' F)
  hF := 𝓠.hF
  hH := 𝓠.hH
  𝔯 := 𝓠.𝔯
  h𝔯 := 𝓠.h𝔯
  moved := 𝓠.moved
  scale := fun F => (𝓠.scale F).imp fun _ h => h.imp fun _ h => ⟨h.one_le_K, h.r1_pos, h.r1_le, h.K_le_log, h.d_le, h.K_le, h.r1_inv_le, h.scale⟩
  D := 𝓠.D'
  reads := 𝓠.reads'
end DoublingPair


end Steklov.Realization.Analytic
