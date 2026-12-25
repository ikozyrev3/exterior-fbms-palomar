module

public import SteklovLean.Realization.Finite.BridgeFullGapWideAnnulus
public import SteklovLean.Realization.Finite.BridgeProjectionWideComposition

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- On each moving physical projection patch the actual balanced full-pole
field has a uniformly controlled scaled Hölder representative. -/
theorem forceBall_full_gap_wide_center_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hk : 1 ≤ k) :
    ∃ r₀ T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          ∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ T →
            let p := (A.fullPole i).1
            ∀ y₀ : ℝ × ℝ, r/2 ≤ ‖y₀‖ → ‖y₀‖ ≤ 2*r →
              let a := τ*A.fullWeight i
              let cp := (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i)
              let θ := Real.Angle.toReal p.2
              let G := physicalForceGradient (realizationCriticalParameter d) p.1 θ a
                (finiteDoublingFullRadialForce d A i) (finiteDoublingFullAngularForce d A i)
              let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
              let U : Set (ℝ × ℝ) := Metric.ball y₀ (r/8)
              let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (Metric.ball 0 (16*r))
              let v := fun x : Plane =>
                let h := polePlaneCoordinates x
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z)-
                  a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2)
              let w := v ∘ inversePoleCoordinatesCLM ∘ g
              MemScaledHolder U k α r w ∧
              scaledHolderNorm U k α r w ≤ C*a*(1+|Real.log r|)*r^2 ∧
              ∀ y ∈ U, ∃! q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
                q ≠ p ∧ cylinderPoleCoordinates p q = g y ∧
                physicalProjectedCoordinates p q = annulusRadius (realizationCriticalParameter d) p.1 • y ∧
                projectedRadius p q = annulusRadius (realizationCriticalParameter d) p.1*physicalRadiusFlatDisplacement y ∧
                let h := cylinderPoleCoordinates p q
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                w y = finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q)-
                  inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z) := by
  obtain ⟨r₀,T₀,C₀,hr₀,hchosen,hT₀,hC₀,hbranch⟩ := forceBall_full_gap_uniform_wide_holder γ b k 80 (by norm_num) hα hα1
  obtain ⟨δ,K,hδ,hK,hcomp⟩ := physical_projection_wide_center_composition k hα hα1 hk
  obtain ⟨δ',C',hδ',hC',hcyl⟩ := physical_projection_inverse_wide_center_cylinder k hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let T := min T₀ (min δ (min δ' (1/32)))
  have hT : 0 < T := by dsimp [T]; positivity
  let B : ℝ := 8^(k+1)
  let L : ℝ := 1+|Real.log 8|
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨r₀,T,B*K*C₀*L,hr₀,hchosen,hT,by positivity,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with d hb hgeo hd hd1 F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,hres,hscale,hw,hpos,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,?_⟩
  intro i r hr hrT p y₀ hy₀l hy₀u a cp θ G f U g v w
  have hr₀' : r/8 ≤ T₀ := by have hh := hrT.trans (min_le_left T₀ _); linarith
  have hrδ : r ≤ δ := hrT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ' : r ≤ δ' := hrT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrs : r ≤ 1/32 := hrT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmargin : 16*r < (p.1 : ℝ)-Real.artanh (realizationCriticalParameter d) := by
    have hh := (hgeo (-2) (by norm_num)).1
    have hp := abs_le.mp (hpos i)
    dsimp [p] at *
    linarith
  have hwide := hfull i (r/8) (by positivity) hr₀'
  have hcompose := hcomp p.1 r hr hrδ y₀ hy₀l hy₀u
  have hcylinder := hcyl (realizationCriticalParameter d) hc.1 hc.2 p r hr hrδ' hmargin y₀ hy₀l hy₀u
  have hnorm := hcompose.2 v hwide.1
  have ha : 0 ≤ a := by
    dsimp [a]
    have hh := hw i
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hlog : 1+|Real.log (r/8)| ≤ L*(1+|Real.log r|) := by
    rw [Real.log_div hr.ne' (by norm_num : (8:ℝ) ≠ 0)]
    have habs := abs_sub (Real.log r) (Real.log 8)
    dsimp [L]
    nlinarith [abs_nonneg (Real.log r),abs_nonneg (Real.log 8),
      mul_nonneg (abs_nonneg (Real.log r)) (abs_nonneg (Real.log 8))]
  have hscaleN := scaledHolderNorm_radius_le hnorm.1 hr (Λ := 8) (by norm_num)
    (by linarith : r ≤ 8*(r/8))
  refine ⟨hnorm.1.change_radius hr,?_,?_⟩
  · calc
      _ ≤ B*scaledHolderNorm U k α (r/8) w := hscaleN
      _ ≤ B*(K*scaledHolderNorm (closedAnnulus (r/8) (80*(r/8))) k α (r/8) v) := mul_le_mul_of_nonneg_left hnorm.2 hB.le
      _ ≤ B*(K*(C₀*a*(1+|Real.log (r/8)|)*(r/8)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwide.2.1 hK.le) hB.le
      _ ≤ (B*K*C₀*L)*a*(1+|Real.log r|)*r^2 := by
        have hsq : (r/8)^2 ≤ r^2 := by nlinarith [sq_nonneg r]
        have hlog0 : 0 ≤ 1+|Real.log (r/8)| := by positivity
        have hmul := mul_le_mul hlog hsq (sq_nonneg (r/8)) (by positivity : 0 ≤ L*(1+|Real.log r|))
        nlinarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ B*K*C₀*a by positivity)]
  · intro y hy
    obtain ⟨q,hq,hunique⟩ := hcylinder.1 y hy
    have hx := hcompose.1 hy
    have he := hwide.2.2 (inversePoleCoordinatesCLM (g y)) hx q hq.1 (by rw [poleCoordinates_inverse]; exact hq.2.1)
    refine ⟨q,⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,he⟩,?_⟩
    intro q' hq'
    exact hunique q' ⟨hq'.1,hq'.2.1,hq'.2.2.1,hq'.2.2.2.1⟩
end SteklovLean.Realization.Finite.BridgeScale


