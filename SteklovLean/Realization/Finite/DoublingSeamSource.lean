module

public import SteklovLean.Realization.Finite.DoublingHalfSeam
public import SteklovLean.Realization.Finite.StackSeamBound

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FieldChord
end SteklovLean.Realization.Finite.FieldChord

@[expose] public section

/-!
# The source at the seams of the half bridges of a doubling

`seamChart.source` is the estimate in the glued coordinate for given bounds of the curvature on both sides of the
seam. `doubling_half_seam` supplies these bounds: on the side of the bridge from its ring data, on the side of the sheet
from `doubling_ring_values`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The source at the seam, from the bounds on both sides. The domain `dom` of the coordinate is convex. -/
theorem seamChart.source {α m b : ℝ} (hα : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hb : 1 ≤ b) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {c τ d E : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {e : U ⊕ V} {i : Fin 2} {dom : Set Plane} {κ : ExteriorAmbient → Plane}
      {g : Plane → HalfCylinder (Real.artanh c)} {F : Plane → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      0 < c → c < 1 → 0 < τ → Real.sqrt τ ≤ 1/400 → 0 ≤ E → doublingSetting A τ d P →
      Convex ℝ dom → seamChart A τ d P e i dom κ g F →
      (∀ y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ),
        ∀ z ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ),
          m*dist y z ≤ ‖seamGlue A τ d i g F y-seamGlue A τ d i g F z‖) →
      (∀ y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ), R (seamGlue A τ d i g F y) = flatRadius y) →
      (∀ y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ), |Real.sqrt τ^2*H (F y)| ≤ E ∧
        ∀ z ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ),
          |Real.sqrt τ^2*H (F y)-Real.sqrt τ^2*H (F z)| ≤ E*(b/Real.sqrt τ*dist y z)^α) →
      (∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
        |Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g y))| ≤ E ∧
        ∀ z ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
          |Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g y))-
            Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g z))| ≤ E*(b/Real.sqrt τ*dist y z)^α) →
      ∀ x ∈ dom, 7/2*Real.sqrt τ ≤ flatRadius x → flatRadius x ≤ 41/10*Real.sqrt τ →
        sourceBoundAt (doublingSurface A τ d P) (R (seamGlue A τ d i g F x)) α κ₀ (C*E)
          (fun X => Ω X*(R X^2*H X)) (seamGlue A τ d i g F x) := by
  obtain ⟨C,κ₀,hC,hκ,_,main⟩ := radius_source (m := m) (c := b) hα hα1 hm hb
  refine ⟨C*3,κ₀,by positivity,hκ,?_⟩
  intro c τ d E A P e i dom κ g F H R hc hc1 ht hρ1 E0 set vH T chord rad inner sheet x hx x₁ x₂
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let Φ := seamGlue A τ d i g F
  let S := dom ∩ closedBall x (flatRadius x/32)
  have fS (y : Plane) (hy : y ∈ S) : 3*Real.sqrt τ ≤ flatRadius y ∧ flatRadius y < 9/2*Real.sqrt τ := by
    have h₁ := abs_le.mp (flatRadius_dist x y)
    have h₂ : dist x y ≤ flatRadius x/32 := mem_closedBall'.mp hy.2
    constructor <;> linarith [h₁.1,h₁.2]
  have iS (y : Plane) (hy : y ∈ S) : y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ) :=
    ⟨hy.1,(fS y hy).1,(fS y hy).2.le⟩
  have vS : Convex ℝ S := vH.inter (convex_closedBall _ _)
  have xS : x ∈ S := ⟨hx,mem_closedBall_self (by unfold flatRadius; positivity)⟩
  let w : Plane → ℝ := fun y => Real.sqrt τ^2*H (Φ y)
  have P₁ : ∀ y ∈ S, flatRadius y ≤ 4*Real.sqrt τ → |w y| ≤ E ∧ ∀ z ∈ S, flatRadius z ≤ 4*Real.sqrt τ →
      |w y-w z| ≤ E*(b/Real.sqrt τ*dist y z)^α := by
    intro y hy h
    have ew (z : Plane) (h : flatRadius z ≤ 4*Real.sqrt τ) : w z = Real.sqrt τ^2*H (F z) :=
      congrArg (fun X => Real.sqrt τ^2*H X) (seamGlue_inner h)
    obtain ⟨t₁,t₂⟩ := inner y ⟨hy.1,(fS y hy).1,h⟩
    refine ⟨by rw [ew y h]; exact t₁,fun z hz h' => ?_⟩
    rw [ew y h,ew z h']
    exact t₂ z ⟨hz.1,(fS z hz).1,h'⟩
  have P₂ : ∀ y ∈ S, 4*Real.sqrt τ ≤ flatRadius y → |w y| ≤ E ∧ ∀ z ∈ S, 4*Real.sqrt τ ≤ flatRadius z →
      |w y-w z| ≤ E*(b/Real.sqrt τ*dist y z)^α := by
    intro y hy h
    have j (z : Plane) (hz : z ∈ S) (h : 4*Real.sqrt τ ≤ flatRadius z) :
        z ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨hz.1,h,(fS z hz).2.le⟩
    have ew (z : Plane) (hz : z ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
        w z = Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g z)) :=
      congrArg (fun X => Real.sqrt τ^2*H X) (T.sheet hz)
    obtain ⟨t₁,t₂⟩ := sheet y (j y hy h)
    refine ⟨by rw [ew y (j y hy h)]; exact t₁,fun z hz h' => ?_⟩
    rw [ew y (j y hy h),ew z (j z hz h')]
    exact t₂ z (j z hz h')
  have wl := three_strips vS flatRadius_continuous (u := w) (b₁ := 4*Real.sqrt τ) (b₂ := 4*Real.sqrt τ) (E := E)
    (c := b/Real.sqrt τ) le_rfl hα (by positivity) E0 (fun y hy z hz h h' => (P₁ y hy h).2 z hz h')
    (fun y hy z hz _ h₂ _ h₄ => (P₁ y hy h₂).2 z hz h₄) (fun y hy z hz h h' => (P₂ y hy h).2 z hz h')
  have res := main T.closed (M := doublingSurface A τ d P) (H := H) (R := R) (Φ := Φ) (ρ := Real.sqrt τ) (E := 3*E) (x := x)
    hρ (by positivity) hx (by linarith) (by linarith) (by linarith)
    ((T.continuousOn set).mono fun y hy => iS y hy)
    (fun y hy => chord x (iS x xS) y (iS y hy))
    (fun y hy => T.nhds set hc hc1 (iS y hy) (fS y hy).2)
    (fun y hy => rad y (iS y hy))
    (fun y hy => by
      have : |w y| ≤ E := by
        rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
        · exact (P₁ y hy h).1
        · exact (P₂ y hy h).1
      exact this.trans (by linarith))
    (fun y hy => wl x xS y hy)
  rw [mul_assoc]
  exact res

theorem halfPlane_convex : Convex ℝ halfPlane := by
  intro y hy z hz p q hp hq _
  change 0 ≤ p*y.1+q*z.1
  exact add_nonneg (mul_nonneg hp hy) (mul_nonneg hq hz)

/-- The horizontal coordinate of a half bridge is Lipschitz near the centre. -/
theorem halfCoord_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ} (A : FiniteDoublingData c U V) (j : V)
    {X Y : ExteriorAmbient}, 0 < c → c < 1 → ‖X-centrePoint A (.inr j)‖ ≤ 1/4 → ‖Y-centrePoint A (.inr j)‖ ≤ 1/4 →
      dist (halfCoord A j X) (halfCoord A j Y) ≤ K*‖X-Y‖ := by
  obtain ⟨K,_,hK,_,d₁,_,d₂⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨K,hK,fun {c} A j X Y hc hc1 hX hY => ?_⟩
  let T := (halfFrame c (A.boundaryAngle j)).symm
  have mem (W : ExteriorAmbient) (h : ‖W-centrePoint A (.inr j)‖ ≤ 1/4) :
      T W ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall,dist_eq_norm,(halfFrame_height hc hc1 (A.boundaryAngle j) W).2]
    exact h
  have h := (convex_closedBall sphereChartXAxis (1/4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    d₂ d₁ (mem Y hY) (mem X hX)
  rw [← map_sub,T.norm_map] at h
  have co (i : Fin 3) : |(sphereChartInverse (T X)).ofLp i-(sphereChartInverse (T Y)).ofLp i| ≤ K*‖X-Y‖ := by
    have := PiLp.norm_apply_le (sphereChartInverse (T X)-sphereChartInverse (T Y)) i
    rw [Real.norm_eq_abs] at this
    exact this.trans h
  exact max_le (by rw [Real.dist_eq]; exact co 0) (by rw [Real.dist_eq]; exact co 1)

end SteklovLean.Realization.Finite.StackOuter
