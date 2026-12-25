module

public import SteklovLean.Realization.Flux.CapCharts
public import SteklovLean.Realization.Flux.CapSource

@[expose] public section

/-!
# The force map of the doublings with `γ ≥ 1`

`matched_forces`: for the graph of a small global Neumann height over the constructed doubling which solves `Ω R² H = Ψz` on a cap,
the flux through the cuts of the cap is `P z` with `|P + 1| ≤ C(τ + μ/a)`, at the full and at the half centres, uniformly on the
force ball. The constants do not depend on the height, on `z` or on the forces.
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
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

theorem fullForce.mono {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : FullBridge} {p : E3}
    {L : E3 ≃ₗᵢ[ℝ] E3} {S r₀ R' E E' R : ℝ} (h : fullForce M β ν r w T p L S r₀ R' E R) (le : E ≤ E') :
    fullForce M β ν r w T p L S r₀ R' E' R := by
  obtain ⟨P,h₁,h₂⟩ := h
  exact ⟨P,fun i j => (h₁ i j).trans le,h₂⟩

theorem halfForce.mono {c₀ : ℝ} {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {r w : E3 → ℝ} {T : StackHalfBridge} {ρ : ℝ}
    {L : E3 ≃ₗᵢ[ℝ] E3} {S r₀ R' E E' R : ℝ} (h : halfForce c₀ M β ν r w T ρ L S r₀ R' E R) (le : E ≤ E') :
    halfForce c₀ M β ν r w T ρ L S r₀ R' E' R := by
  obtain ⟨P,h₁,h₂⟩ := h
  exact ⟨P,h₁.trans le,h₂⟩

/-- A core which is long compared with `ε`. -/
theorem long_core {ε : ℝ} (hε : 0 < ε) : ∃ S : ℝ, 1 < S ∧ 2/ε < Real.cosh S-1/2 := by
  have h : 0 < 2/ε := by positivity
  refine ⟨2/ε+2,by linarith,?_⟩
  have h₁ : 2/ε+2 ≤ Real.sinh (2/ε+2) := Real.self_le_sinh_iff.mpr (by linarith)
  linarith [Real.sinh_lt_cosh (2/ε+2)]

/-- The core lies well inside the radius `√τ`. -/
theorem core_inside {a K τ S : ℝ} (ht : 0 < τ) (hK : 0 < K) (ha : a ≤ K*τ) (hs : Real.sqrt τ ≤ 1/(2*(K*(Real.cosh S+1)))) :
    a*(Real.cosh S+1) < Real.sqrt τ := by
  have c := Real.cosh_pos S
  have r0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  rw [le_div_iff₀ (by positivity)] at hs
  calc a*(Real.cosh S+1) ≤ K*τ*(Real.cosh S+1) := mul_le_mul_of_nonneg_right ha (by linarith)
    _ = Real.sqrt τ*(Real.sqrt τ*(2*(K*(Real.cosh S+1))))/2 := by nth_rewrite 1 [← Real.mul_self_sqrt ht.le]; ring
    _ ≤ Real.sqrt τ*1/2 := by gcongr
    _ < Real.sqrt τ := by linarith

variable {U V : Type} [Fintype U] [Fintype V]

/-- The half bridges of a doubling are placed in it, with the scale of the surface. -/
theorem doubling_half_placed {l τ d r : ℝ} {A : FiniteDoublingData l U V} {P : U ⊕ V → Set E3} (set : doublingSetting A τ d P)
    (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V) (hP : P (.inr j) = range (D.patch a j)) :
    halfPlaced (D.chartBridge a j) (Real.sqrt τ) (halfFrame l (A.boundaryAngle j)) (doublingSurface A τ d P) ∧
      ∀ {s R : E3 → ℝ}, halfBridgeScale D a j s → (∀ X ∈ P (.inr j), R X = s X) →
        halfScaled (D.chartBridge a j) (Real.sqrt τ) (halfFrame l (A.boundaryAngle j)) R := by
  let L := halfFrame l (A.boundaryAngle j)
  have eP : P (.inr j) = L '' range ((D.chartBridge a j).rectangle (Real.sqrt τ)) := hP.trans (D.patch_range a j)
  have back (Y : E3) : centreRadius A (.inr j) (L Y) = flatRadius (chartPlane Y) := by
    change flatRadius (chartPlane (L.symm (L Y))) = _
    rw [L.symm_apply_apply]
  have mem {Y : E3} (hY : Y ∈ range ((D.chartBridge a j).rectangle (Real.sqrt τ))) : L Y ∈ P (.inr j) := by
    rw [eP]; exact mem_image_of_mem _ hY
  refine ⟨⟨by rw [← eP]; exact fun Z hZ => .inr (mem_iUnion.mpr ⟨_,hZ⟩),fun Y hY hr => ?_⟩,fun {s R} hs eR => ⟨fun Y hY => ?_,fun x hx => ?_⟩⟩
  · rw [← eP]
    exact set.patch_nhds (mem hY) (by rw [back]; exact hr)
  · obtain ⟨-,h,-⟩ := hs.1.1 (L Y) (hP ▸ mem hY) |>.2
    rw [back] at h
    change _ ≤ R (L Y)
    rwa [eR _ (mem hY)]
  · obtain ⟨m,e⟩ := hs.2.1 x hx
    refine ⟨?_,(eR _ (hP ▸ m)).trans e⟩
    rw [D.patch_range] at m
    obtain ⟨Y,hY,eY⟩ := m
    have e : Y = coreChart (D.chartBridge a j) x := L.injective eY
    rw [← e]
    exact hY


end SteklovLean.Realization.Flux
