module

public import SteklovLean.Realization.Finite.DoublingBridgeCore
public import SteklovLean.Realization.Finite.StackCollarPoints

@[expose] public section

/-!
# The collars of the half bridges of a doubling

The tails of a half bridge and the two matching annuli up to the radius `7/2 √τ`, by `collar_source`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature StackHalfBridge
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The scale of a half bridge on its collars, in the coordinates of the chart. -/
theorem halfBridgeScale_collar {c τ d r : ℝ} {A : FiniteDoublingData c U V} {D : HalfInputs V}
    {a : collarAtlas A τ d r} {j : V} {s : ExteriorAmbient → ℝ} (hs : halfBridgeScale D a j s)
    (hv : (D.chartBridge a j).valid (Real.sqrt τ)) {e : ℝ} (he : e = 1 ∨ e = -1) {x : Plane}
    (hx : x ∈ tailPlane (D.chartBridge a j).a (Real.sqrt τ)) :
    s (halfFrame c (A.boundaryAngle j) (collarGraph (D.chartBridge a j) (Real.sqrt τ) e x)) =
      halfTailScale (D.chartBridge a j).χ (D.chartBridge a j).a (D.chartBridge a j).k (D.chartBridge a j).c
        (Real.sqrt τ) e x := by
  have h := collar_scale hv he (hs.2.2.place 0 0 0) hx
  rw [← h]
  change _ = s (halfFrame c (A.boundaryAngle j) ((stackFrame 0 0 0).symm (stackFrame 0 0 0 _)))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- **The tails and the matching annuli of the half bridges of a doubling.** -/
theorem doubling_half_collar {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {c τ d δ r E lo e : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ 1/400 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      ∀ (D : HalfInputs V) (a : collarAtlas A τ d r) (j : V), P (.inr j) = range (D.patch a j) →
      halfBridgeScale D a j (s (.inr j)) → (D.chartBridge a j).valid (Real.sqrt τ) →
      (e = 1 ∨ e = -1) → 0 < lo → lo ≤ Real.sqrt τ → (D.chartBridge a j).a*(Real.cosh 1+1) < lo →
      CollarRings (D.chartBridge a j) (Real.sqrt τ) e lo α E →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ x ∈ halfPlane, 2*lo ≤ flatRadius x → flatRadius x ≤ 7/2*Real.sqrt τ →
        let X := halfFrame c (A.boundaryAngle j) (collarGraph (D.chartBridge a j) (Real.sqrt τ) e x)
        X ∈ doublingSurface A τ d P ∧ R X = halfTailScale (D.chartBridge a j).χ (D.chartBridge a j).a
          (D.chartBridge a j).k (D.chartBridge a j).c (Real.sqrt τ) e x ∧
          sourceBoundAt (doublingSurface A τ d P) (R X) α κ (C*E) (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨Λ,hΛ,lip⟩ := halfTailScale_lipschitz
  obtain ⟨C,κ,hC,hκ,_,main⟩ := collar_source (α := α) (c := 2) (Λ := Λ) ha ha1 (by norm_num) hΛ.le
  refine ⟨κ,C,hκ,hC,?_⟩
  intro c τ d δ r E lo e A P s R ht hρ1 set hR D a j hP hs hv he hlo hloρ hlo' rings ν H hν hH x hx x₁ x₂
  let ρ := Real.sqrt τ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hρ1
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  let B := D.chartBridge a j
  let L := halfFrame c (A.boundaryAngle j)
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := id hv
  obtain ⟨cont,mem,nh,_⟩ := collar_graph hv (by linarith) he'
  have eP : P (.inr j) = L '' range (B.rectangle ρ) := hP.trans (D.patch_range a j)
  have sub : L '' range (B.rectangle ρ) ⊆ doublingSurface A τ d P := fun X hX =>
    .inr (mem_iUnion.mpr ⟨.inr j,eP ▸ hX⟩)
  have inP (y : Plane) (hy : y ∈ tailPlane B.a ρ) : L (collarGraph B ρ e y) ∈ L '' range (B.rectangle ρ) :=
    mem_image_of_mem _ (mem y hy)
  have scale (y : Plane) (hy : y ∈ tailPlane B.a ρ) : R (L (collarGraph B ρ e y)) =
      halfTailScale B.χ B.a B.k B.c ρ e y :=
    (hR.2.1 _ _ (eP ▸ inP y hy)).trans (halfBridgeScale_collar hs hv he hy)
  have rad (y : Plane) (hy : y ∈ tailPlane B.a ρ) : centreRadius A (.inr j) (L (collarGraph B ρ e y)) =
      flatRadius y := by
    change flatRadius (chartPlane (L.symm (L (collarGraph B ρ e y)))) = _
    rw [L.symm_apply_apply,(plane_collar (by linarith) hy.2.2).1]
  have tx : x ∈ tailPlane B.a ρ := ⟨hx,by linarith,by linarith⟩
  refine ⟨sub (inP x tx),scale x tx,?_⟩
  refine main hν hH L B ρ e lo E hρ0 (by linarith) hlo hloρ hlo' rings cont
    (fun y hy => ⟨sub (inP y hy),?_⟩) (fun y hy h₁ h₂ => ?_) (fun y hy => ?_) (fun y hy y' hy' => ?_) x hx x₁ x₂
  · have small := half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ0 (by linarith) hb
    exact (small (collar_patch hv he hy)).trans (by linarith)
  · have ty : y ∈ tailPlane B.a ρ := ⟨hy,h₁.le,h₂.le⟩
    have nb := set.patch_nhds (e := .inr j) (eP ▸ inP y ty) (by rw [rad y ty]; exact h₂.ne)
    rw [eP] at nb
    have e₂ : 𝓝[doublingSurface A τ d P] (L (collarGraph B ρ e y)) =
        𝓝[L '' range (B.rectangle ρ)] (L (collarGraph B ρ e y)) :=
      le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sub)
    rw [e₂,show (fun y => L (collarGraph B ρ e y)) = L ∘ collarGraph B ρ e from rfl,
      ← map_map,nh y hy h₁ h₂]
    exact L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _
  · obtain ⟨_,h₁,h₂,h₃⟩ := hs.1.1 _ (hP ▸ eP ▸ inP y hy)
    rw [← hR.2.1 _ _ (eP ▸ inP y hy),rad y hy] at h₂ h₃
    exact ⟨h₂,h₃,by linarith [hy.2.2]⟩
  · rw [scale y hy,scale y' hy',dist_eq_norm]
    exact lip c1 c2 c3 c4 c5 d1 d2 d3 d4 he' y hy y' hy'

end SteklovLean.Realization.Finite.StackOuter
