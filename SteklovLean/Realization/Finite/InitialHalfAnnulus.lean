module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.AuxGraphPatch
public import SteklovLean.Realization.Finite.InitialHalfData
public import SteklovLean.Realization.Finite.NearTailCurvature

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at the half centres of the doubling

On `2ρ ≤ |x| < 4ρ`, `ρ = √τ`, the actual interpolation between the plateau graph and the outer sheet has
`ρ² H` of size `τ² |log τ|²`, uniformly for forces `|F| ≤ d²`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The curvature trace in the spherical chart depends on the germ of the height only. -/
theorem graphCurv_germ {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    BridgeTail.graphCurv true f z = BridgeTail.graphCurv true g z := by
  have e₁ : horizontalEndGraphPoint f =ᶠ[𝓝 z] horizontalEndGraphPoint g :=
    h.mono fun y hy => by simp only [horizontalEndGraphPoint,hy]
  have e₂ : sphereChart ∘ horizontalEndGraphPoint f =ᶠ[𝓝 z] sphereChart ∘ horizontalEndGraphPoint g :=
    e₁.mono fun y hy => by simp only [comp_apply,hy]
  simp only [BridgeTail.graphCurv,ite_true,articleSphereChartGraphEuclideanTrace,e₁.eq_of_nhds,
    h.fderiv_eq,e₂.fderiv.fderiv_eq]

theorem ringBound_congr {α R δ : ℝ} {f g : ℂ → ℝ} (h : ∀ x ∈ BridgeTail.ringP true R, f x = g x)
    (hb : BridgeTail.RingBound true α R δ f) : BridgeTail.RingBound true α R δ g := by
  intro x hx
  obtain ⟨a,b⟩ := hb x hx
  rw [← h x hx]
  exact ⟨a,fun y hy => by rw [← h y hy]; exact b y hy⟩

/-- The base jets on a smaller disk. -/
theorem baseJets_mono {n : ℕ} {K r s : ℝ} {B : EPlane → ℝ} (h : AuxGraph.BaseJets n K r B) (hs : s ≤ r) :
    AuxGraph.BaseJets n K s B :=
  ⟨h.smooth.mono (ball_subset_ball hs),fun j hj x hx => h.bound j hj x (ball_subset_ball hs hx),
    h.value,h.slope⟩

theorem middle_linear {half : Bool} {α K r₀ k t η : ℝ} {B : Plane → ℝ}
    (m : BridgeTail.MiddleGraph half α K r₀ k t η B) (hr : 0 < r₀) :
    ∀ x ∈ ball (0:Plane) r₀, |B x| ≤ K*‖x‖ := by
  intro x hx
  have h := (convex_ball (0:Plane) r₀).norm_image_sub_le_of_norm_fderiv_le (f := B) (C := K)
    (fun y hy => (m.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    (fun y hy => by simpa only [norm_iteratedFDeriv_one] using m.jets (j := 1) (by norm_num) hy)
    (mem_ball_self hr) hx
  rwa [m.value,sub_zero,sub_zero,Real.norm_eq_abs] at h

/-- The scaled size of the middle graph on the ring. -/
theorem middle_ring_norm {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k t η : ℝ) (B : Plane → ℝ), BridgeTail.MiddleGraph true α K r₀ k t η B →
      ∀ R : ℝ, 0 < R → 16*R ≤ 1 → 16*R ≤ r₀ →
        MemScaledHolder (matchingRing true R) 4 α R (pull B) ∧
        scaledHolderNorm (matchingRing true R) 4 α R (pull B) ≤ C*R^2 := by
  obtain ⟨C,middle⟩ := BridgeTail.middle_ring true ha ha1 (show 0 < 8*K by positivity)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro k t η B m R hR h₁ h₂
  obtain ⟨mb,nb⟩ := m.ball_norm (show 0 < 16*R by positivity) h₁ h₂
  obtain ⟨mb,nb⟩ := middle R B hR m.value mb nb
  exact BridgeTail.ring_undilate true (f := pull B) hR (sq_nonneg R) mb (nb.trans (le_max_left _ _))
    fun y _ => by field_simp

/-- The denominator of the chart is at least `1/4` on the unit ball. -/
theorem denom_quarter {Y : ExteriorAmbient} (hY : ‖Y‖ ≤ 1) : 1/4 ≤ sphereChartDenom Y := by
  have h2 : ‖(2:ℕ) • sphereChartXAxis‖ = 2 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul]; simp [sphereChartXAxis]
  have h := norm_sub_norm_le ((2:ℕ) • sphereChartXAxis) Y
  rw [h2,norm_sub_rev] at h
  rw [sphereChartDenom_eq_fourth_sq_distance_to_pole]
  have : 1 ≤ ‖Y-(2:ℕ) • sphereChartXAxis‖ := by linarith
  nlinarith

/-- The gap of the matched data is the half gap read in the marked chart. -/
theorem half_gap_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ τ : ℝ, 0 < τ →
    Real.sqrt τ ≤ ε → ∀ {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData (realizationCriticalParameter d) U V) (α K : ℝ) (j : V)
    (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K j B v →
    let c := realizationCriticalParameter d
    let θ := Real.Angle.toReal (A.boundaryAngle j)
    let ρ := Real.sqrt τ
    ∀ (B' : Plane → ℝ) (W : Plane → Plane), EqOn (uncurry B) B' (closedBall 0 (4*ρ)) →
      (∀ x : Plane, ‖x‖ ≤ 32*ρ → 0 ≤ x.1 →
        nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ 0 ≤ (W x).1) →
      ∀ z ∈ BridgeTail.ringP true ρ, v z = heightGraphAreaDensity (pull B') z*
        finiteDoublingVerticalHalfGapPullback θ τ d A (W (z.re,z.im)) := by
  obtain ⟨r,_,hr,_,chart⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  refine ⟨r/32,by positivity,?_⟩
  intro d hd hd1 τ ht hτ U V _ _ A α K j B v hdata c θ ρ B' W eB hW z hz
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hτ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hgap⟩ := hdata
  have nz : ‖((z.re,z.im) : Plane)‖ ≤ ‖z‖ := sup_le z
  have hz4 := hz.2.1
  obtain ⟨_,w,_,h₁,h₂,_,h₄⟩ := hgap (z.re,z.im) (ring_collar hρ hz)
  obtain ⟨e₁,e₂,_⟩ := hW (z.re,z.im) (by linarith) (hz.2.2 rfl).le
  have ew : w = W (z.re,z.im) := (chart d hd hd1 (A.boundaryAngle j)).1
    (by rw [mem_ball_zero_iff]; linarith) (by rw [mem_ball_zero_iff]; linarith) (h₂.trans e₁.symm)
  have eG : (fun z : ℂ => uncurry B (z.re,z.im)) =ᶠ[𝓝 z] pull B' := by
    filter_upwards [(BridgeTail.ringP_open true hρ).mem_nhds hz] with y hy
    exact eB (by rw [mem_closedBall_zero_iff]; exact (sup_le y).trans hy.2.1.le)
  have h₅ : v z = heightGraphAreaDensity (fun z : ℂ => uncurry B (z.re,z.im)) z*
    finiteDoublingVerticalHalfGapPullback θ τ d A w := h₄
  rw [h₅,ew]
  unfold heightGraphAreaDensity
  rw [eG.fderiv_eq]

end SteklovLean.Realization.Finite.InitialError
