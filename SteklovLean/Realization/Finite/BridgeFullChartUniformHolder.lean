module

public import SteklovLean.Realization.Finite.BridgeFullChartDifferentiable

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

theorem forceBall_full_chart_uniform_local_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          ∀ i : ZMod γ, ∀ w : ℝ × ℝ,
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
            0 < r → r ≤ T →
            let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let R := fun x => f (p+x)-f p-fderiv ℝ f p x
            let D := Metric.ball w δ
            MemScaledHolder D k α r R ∧ scaledHolderNorm D k α r R ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_chart_local_holder_of_geometric_separation γ b k hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let σ := min T 1
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσT : σ ≤ T := min_le_left _ _
  have hσ1 : σ ≤ 1 := min_le_right _ _
  refine ⟨r₀,σ/4,C,hr₀,hchosen,by positivity,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num)] with d hb hgeo F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (by linarith)),?_⟩
  intro i w a p r hr hrT δ f R D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let U := Metric.ball p σ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+‖articlePoleRelativePlaneCLM‖))).2
    have hh := norm_nonneg articlePoleRelativePlaneCLM
    nlinarith
  have hwr : ‖w‖ ≤ r := nativeFixedSource_radius_bounds a w |>.1
  have hmap (x : ℝ × ℝ) (hx : x ∈ D) : p+x ∈ U := by
    have hx' : ‖x-w‖ < δ := by simpa [D,Metric.mem_ball,dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x-w‖+‖w‖ := by simpa using norm_add_le (x-w) w
    change dist (p+x) p < σ
    have he : dist (p+x) p = ‖x‖ := by simp [dist_eq_norm]
    rw [he]
    linarith
  have hfar (y : ℝ × ℝ) (hy : y ∈ U) :
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+y.1 := by
    have hn : ‖y-p‖ < σ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hfst : |y.1-a| ≤ σ := (by simpa [p,Real.norm_eq_abs] using norm_fst_le (y-p) : |y.1-a| ≤ ‖y-p‖).trans hn.le
    have ha : |a| ≤ 1 := hpos i
    have hy1 : |y.1| ≤ 2 := by
      have hh := abs_add_le (y.1-a) a
      have he : y.1-a+a = y.1 := by ring
      rw [he] at hh
      linarith
    exact (hgeo y.1 hy1).1
  have hsep (y : ℝ × ℝ) (hy : y ∈ U) (j : ZMod γ) (hji : j ≠ i) :
      0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+y.1)
          ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2)) := by
    have hn : ‖y-p‖ < σ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hsnd : |y.2-p.2| ≤ T := ((by simpa [Real.norm_eq_abs] using norm_snd_le (y-p) : |y.2-p.2| ≤ ‖y-p‖).trans hn.le).trans hσT
    have hh := hgap i j (Ne.symm hji) (y.2-p.2) (realizationCriticalHeight d+y.1) hsnd
    have he : p.2+(y.2-p.2) = y.2 := by ring
    change 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates _ _ (p.2+(y.2-p.2)) _) at hh
    rw [he] at hh
    exact hh
  have hrT' : r ≤ T := by linarith
  exact hfull i w hr hrT' U Metric.isOpen_ball (Metric.mem_ball_self hσ) hmap hfar hsep

end SteklovLean.Realization.Finite.BridgeScale


