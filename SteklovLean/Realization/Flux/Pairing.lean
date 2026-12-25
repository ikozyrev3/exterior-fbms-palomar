module

public import SteklovLean.Realization.Finite.ArticleStackingBoundaryCount
public import SteklovLean.Realization.Finite.InitialStackOuter
public import SteklovLean.Realization.Flux.CapSource

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# lem:pairing on the constructed surfaces

`doublingCase`, `genusZeroCase`, `stackCase`: a constructed surface with all its data. `doubling_pairing`, `genusZero_pairing`,
`stacking_pairing`: such surfaces exist, and for every global Neumann height of size `C₀ Λ^N τ²` whose graph has the source `Ψz`
the forces are `P z` with `|P + 1| ≤ C Λ^(N+1) τ`; in particular the forces of a bridge vanish exactly if `z = 0`. Here
`Λ = d⁻¹ + |log τ|` for the doublings and `Λ = |log τ|` for the stackings.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **lem:pairing at a full centre**, for all cuts at a horizontal radius `R` between `ρ` and `4ρ - a`: the forces are `P z` with
`|P + 1| ≤ E`, and they vanish exactly if `z = 0`. -/
def fullPairing (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (r w : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3)
    (S ε ρ E : ℝ) : Prop :=
  ∀ R, ρ ≤ R → R < 4*ρ → fullForce M β ν r w T p L S (2*(T.a/ε)) (4*ρ) E R ∧
    ∀ q, sourceEq M β ν r w q → ∀ z, fullSource ν q T p L S (2*(T.a/ε)) (4*ρ) z →
      ∀ g₁ g₂, levelCurve univ (fullTailRadius β ν w T p L 1) (2*(T.a/ε)) (4*ρ) R g₁ →
        levelCurve univ (fullTailRadius β ν w T p L (-1)) (2*(T.a/ε)) (4*ρ) R g₂ →
        ((∀ i : Fin 2, curveFlux (tangentTranslation L (EuclideanSpace.single i 1))
              (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f 1) y)) univ g₁ Real.pi+
            curveFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f (-1)) y))
              univ g₂ Real.pi = 0) ↔ z = 0)

/-- **lem:pairing at a half centre.** -/
def halfPairing (c₀ : ℝ) (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (r w : E3 → ℝ) (T : StackHalfBridge)
    (L : E3 ≃ₗᵢ[ℝ] E3) (S ε ρ E : ℝ) : Prop :=
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  ∀ R, ρ ≤ R → R < 4*ρ → halfForce c₀ M β ν r w T ρ L S (2*(T.a/ε)) (4*ρ) E R ∧
    ∀ q, sourceEq M β ν r w q → ∀ z, halfSource ν q T ρ L S (2*(T.a/ε)) (4*ρ) z →
      ∀ g₁ g₂, levelCurve I (halfTailRadius β ν w T ρ L 1) (2*(T.a/ε)) (4*ρ) R g₁ →
        levelCurve I (halfTailRadius β ν w T ρ L (-1)) (2*(T.a/ε)) (4*ρ) R g₂ →
        (curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ 1 y)) halfPlane g₁ (Real.pi/2)+
          curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ (-1) y)) halfPlane g₂ (Real.pi/2) = 0 ↔ z = 0)

theorem fullPairing_of {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : FullBridge} {p : E3}
    {L : E3 ≃ₗᵢ[ℝ] E3} {S ε ρ E : ℝ} (hE : E < 1/2)
    (h : ∀ R, ρ ≤ R → R < 4*ρ → fullForce M β ν r w T p L S (2*(T.a/ε)) (4*ρ) E R) : fullPairing M β ν r w T p L S ε ρ E := by
  intro R h₁ h₂
  refine ⟨h R h₁ h₂,fun q eq z src g₁ g₂ c₁ c₂ => ?_⟩
  obtain ⟨P,hP,-,f⟩ := h R h₁ h₂
  have key := fullPairs.zero_iff hE hP (z := z) fun i => (f q eq z src i).2 g₁ g₂ c₁ c₂
  rw [← key,funext_iff]
  rfl

theorem halfPairing_of {c₀ : ℝ} {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : StackHalfBridge}
    {L : E3 ≃ₗᵢ[ℝ] E3} {S ε ρ E : ℝ} (hE : E < 1/2)
    (h : ∀ R, ρ ≤ R → R < 4*ρ → halfForce c₀ M β ν r w T ρ L S (2*(T.a/ε)) (4*ρ) E R) : halfPairing c₀ M β ν r w T L S ε ρ E := by
  intro R h₁ h₂
  refine ⟨h R h₁ h₂,fun q eq z src g₁ g₂ c₁ c₂ => ?_⟩
  obtain ⟨P,hP,-,f⟩ := h R h₁ h₂
  exact halfPairs.zero_iff (by linarith) hP ((f q eq z src).2 g₁ g₂ c₁ c₂)

/-- The size of the height is put into the error. -/
theorem star_size {m C₀ c C : ℝ} (hm : 0 < m) (hC₀ : 0 < C₀) (hc : 0 < c) (hC : 0 < C) : ∃ κ : ℝ, 0 < κ ∧
    ∀ {Λ τ a e : ℝ} (N : ℕ), 1 ≤ Λ → 0 < τ → 0 < a → τ ≤ m*a → e ≤ Λ*τ → Λ^(N+1)*τ ≤ κ →
      C₀*Λ^N*τ^2 ≤ c*a ∧ C*(e+C₀*Λ^N*τ^2/a) ≤ C*(1+C₀*m)*(Λ^(N+1)*τ) ∧ C*(1+C₀*m)*(Λ^(N+1)*τ) < 1/2 := by
  refine ⟨min (c/(C₀*m)) (1/(4*(C*(1+C₀*m)))),by positivity,?_⟩
  intro Λ τ a e N hΛ ht ha hτ he hκ
  have p₁ : Λ^N ≤ Λ^(N+1) := pow_le_pow_right₀ hΛ (Nat.le_succ N)
  have p₂ : Λ ≤ Λ^(N+1) := le_self_pow₀ hΛ (Nat.succ_ne_zero N)
  have p₀ : 0 < Λ^N := by positivity
  have k₁ : C₀*Λ^N*τ^2 ≤ C₀*m*(Λ^(N+1)*τ)*a := by
    calc C₀*Λ^N*τ^2 = C₀*(Λ^N*τ)*τ := by ring
      _ ≤ C₀*(Λ^(N+1)*τ)*(m*a) := by gcongr
      _ = _ := by ring
  refine ⟨k₁.trans (mul_le_mul_of_nonneg_right ?_ ha.le),?_,?_⟩
  · calc C₀*m*(Λ^(N+1)*τ) ≤ C₀*m*(c/(C₀*m)) := mul_le_mul_of_nonneg_left (hκ.trans (min_le_left _ _)) (by positivity)
      _ = c := by field_simp
  · have k₂ : C₀*Λ^N*τ^2/a ≤ C₀*m*(Λ^(N+1)*τ) := (div_le_iff₀ ha).mpr k₁
    have k₃ : e ≤ Λ^(N+1)*τ := he.trans (mul_le_mul_of_nonneg_right p₂ ht.le)
    calc C*(e+C₀*Λ^N*τ^2/a) ≤ C*(Λ^(N+1)*τ+C₀*m*(Λ^(N+1)*τ)) := mul_le_mul_of_nonneg_left (add_le_add k₃ k₂) hC.le
      _ = _ := by ring
  · calc C*(1+C₀*m)*(Λ^(N+1)*τ) ≤ C*(1+C₀*m)*(1/(4*(C*(1+C₀*m)))) :=
          mul_le_mul_of_nonneg_left (hκ.trans (min_le_right _ _)) (by positivity)
      _ = 1/4 := by field_simp
      _ < 1/2 := by norm_num

theorem doubling_small {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (N : ℕ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
    let τ := finiteDoublingWaistScale u d
    1 ≤ d⁻¹+|Real.log τ| ∧ (d⁻¹+|Real.log τ|)^N*τ ≤ κ := by
  filter_upwards [waist_power hG hκ N 0,waist_eventually_small hG one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d h₁ h₂ hd hd1 u hu τ
  change 0 < d at hd
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ _
  have a₁ : Real.sqrt τ*((d⁻¹+|Real.log τ|)^N*d⁻¹^0) ≤ κ := h₁ u hu
  rw [pow_zero,mul_one] at a₁
  have inv : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1.le
  refine ⟨by linarith [abs_nonneg (Real.log τ)],?_⟩
  calc (d⁻¹+|Real.log τ|)^N*τ = Real.sqrt τ*(Real.sqrt τ*(d⁻¹+|Real.log τ|)^N) := by
        rw [← mul_assoc,Real.mul_self_sqrt t0.le,mul_comm]
    _ ≤ 1*(Real.sqrt τ*(d⁻¹+|Real.log τ|)^N) := mul_le_mul_of_nonneg_right (h₂ u hu) (by positivity)
    _ ≤ κ := by rw [one_mul]; exact a₁

theorem stack_small {κ : ℝ} (hκ : 0 < κ) (N : ℕ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, 1 ≤ |Real.log τ| ∧ |Real.log τ|^N*τ ≤ κ := by
  have l : Tendsto (fun τ : ℝ => -Real.log τ) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp l).eventually_lt_const hκ,l.eventually_ge_atTop 1,
    self_mem_nhdsWithin] with τ h₁ h₂ ht
  have e : |Real.log τ| = -Real.log τ := abs_of_nonpos (by linarith)
  simp only [comp_apply,neg_neg,Real.exp_log ht] at h₁
  rw [e]
  exact ⟨h₂,h₁.le⟩

/-! ### Doublings with `γ ≥ 1` -/

/-- A constructed doubling `M(F)`, with its bridges, its attachment and its scale function `R`. -/
def doublingCase (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ℝ → ℝ) (α r K L δ d : ℝ) (F : IndependentDoublingForces γ b)
    (z : AdmissibleCriticalDoublingCoordinates γ b d)
    (h : fullGraphs (ForceBallField.referenceData γ b d z) (ForceBallField.referenceWaist γ b d) d)
    (a : collarAtlas (ForceBallField.referenceData γ b d z) (ForceBallField.referenceWaist γ b d) d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
    (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
    (s : ZMod γ ⊕ ZMod b → E3 → ℝ) (R : E3 → ℝ) : Prop :=
  let A := ForceBallField.referenceData γ b d z
  let τ := ForceBallField.referenceWaist γ b d
  let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
  let D := forcedHalfInputs A τ d α P v χ
  let Q := fun e => range (mixedBridge G (D.patch a) e)
  z.val = input γ b (branchRadius γ b) d F ∧ h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
  (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧ D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
  (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧ mixedAttachment A τ d G (D.patch a) ∧
  (∀ i, fullBridgeScale h hu hu1 i (B i) (gap i) χ (range (G i)) (s (.inl i))) ∧
  (∀ j, halfBridgeScale D a j (s (.inr j))) ∧ doublingScale A τ d δ Q s R ∧ centresApart A δ


/-! ### Doublings of genus zero -/

/-- A constructed doubling of genus zero, with its data. -/
def genusZeroCase (b : ℕ) [NeZero b] (χ : ℝ → ℝ) (α r K δ d : ℝ) (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r)
    (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (s : Fin 0 ⊕ ZMod b → E3 → ℝ) (R : E3 → ℝ) : Prop :=
  let A := genusZeroNativeData b d
  let τ := genusZeroWaist b d
  let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
  let F := D.patch a
  let Q : Fin 0 ⊕ ZMod b → Set E3 := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
  polygonFields d B v ∧ polygonMarks d B ∧ D.valid a K ∧ IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
  (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) ∧
  realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
    (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
    (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
    (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
  (∀ j, halfBridgeScale D a j (s (.inr j))) ∧ doublingScale A τ d δ Q s R ∧ centresApart A δ


/-! ### Stackings -/

/-- The bridges of a stacking with waists `s`, slopes from the finite problem, inner graphs `E` and outer graphs `O`. -/
def stackBridge (n : ℕ → ℕ) (m : ℕ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q τ : ℝ) (y : StackingNormalizedHeightInput n m)
    (W : Plane → Plane) (χ : ℝ → ℝ) (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : StackHalfBridge :=
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j) (stackGap W (m+2) a s α i j) (O i j)

/-- A stacking constructed at the normalized solution `y`, with its bridges and its scale function `R`. -/
def stackCase (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ) (W : Plane → Plane)
    (q C d A A₁ r₀ β δ C₀ τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ)
    (sc : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → E3 → ℝ) (R : E3 → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  let ρ := Real.sqrt τ
  let D := stackBridge n m v q τ y W χ E O
  (‖y.2.2‖ < C ∧ stackingPhaseMetricSeparated n m v y.2.1 d ∧ stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y) ∧
  (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ ∧
    (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) ∧
  (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
    (stackMiddleGraph W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
      halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j) (stackGap W (m+2) a s α i j) ∧
      InitialError.halfOuterData A₁ τ β (E i j) (stackGap W (m+2) a s α i j) (O i j)) ∧
    ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁ (O i j (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1)) g₂ (O i j 1)) ∧
  stackPregluing gamma B m a o p ρ δ C₀ u D ∧
  (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) ∧
  stackingScale a o p (m+2) ρ δ u D sc R


end SteklovLean.Realization.Flux
