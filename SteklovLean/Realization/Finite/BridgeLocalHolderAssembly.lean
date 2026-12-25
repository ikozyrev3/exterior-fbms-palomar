module

public import SteklovLean.Realization.Finite.BridgeSelectedPoleHolder
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison
public import SteklovLean.Realization.Finite.ScaledHolderTranslation
public import SteklovLean.Realization.Finite.ScaledOpenRestriction

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- Assemble a smooth centred remainder with a punctured self remainder on
an actual local ball. The smooth field is translated from absolute source
coordinates; its norm is first restricted and then rescaled. -/
theorem translated_smooth_add_local_holder {k : ℕ} {α r δ A B : ℝ}
    (p w : ℝ × ℝ) (f g : ℝ × ℝ → ℝ)
    (hr : 0 < r) (_hδ : 0 < δ) (hδr : δ ≤ r) (hw : ‖w‖ ≤ r)
    (hf : MemScaledHolder (Metric.ball p (2*r)) k α (2*r) f)
    (hfB : scaledHolderNorm (Metric.ball p (2*r)) k α (2*r) f ≤ A*r^2)
    (hg : MemScaledHolder (Metric.ball w δ) k α r g)
    (hgB : scaledHolderNorm (Metric.ball w δ) k α r g ≤ B*r^2) :
    let D := Metric.ball w δ
    MemScaledHolder D k α r (fun x => f (p+x)+g x) ∧
      scaledHolderNorm D k α r (fun x => f (p+x)+g x) ≤ (A+B)*r^2 := by
  let S := Metric.ball p (2*r)
  let U := (fun x : ℝ × ℝ => p+x) ⁻¹' S
  let D := Metric.ball w δ
  have hoU : IsOpen U := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have hsub : D ⊆ U := by
    intro x hx
    change dist (p+x) p < 2*r
    have hx' : ‖x-w‖ < δ := by simpa [D,Metric.mem_ball,dist_eq_norm] using hx
    have hnorm : ‖x‖ ≤ ‖x-w‖+‖w‖ := by
      have hh := norm_add_le (x-w) w
      simpa using hh
    have he : dist (p+x) p = ‖x‖ := by simp [dist_eq_norm]
    rw [he]
    linarith
  have ht : MemScaledHolder U k α (2*r) (fun x => f (p+x)) :=
    (memScaledHolder_translation_iff S f p k α (2*r)).2 hf
  have htB : scaledHolderNorm U k α (2*r) (fun x => f (p+x)) ≤ A*r^2 := by
    rw [scaledHolderNorm_translation S f p k α (2*r) hf]
    exact hfB
  have hrest := ht.restrict_open Metric.isOpen_ball hoU hsub
  have hrestB := (scaledHolderNorm_restrict_le Metric.isOpen_ball hoU hsub ht).trans htB
  have hsmall := hrest.change_radius hr
  have hsmallB : scaledHolderNorm D k α r (fun x => f (p+x)) ≤ A*r^2 := by
    have h := scaledHolderNorm_radius_le hrest hr (Λ := 1) (by norm_num) (by linarith : r ≤ 1*(2*r))
    have h' : scaledHolderNorm D k α r (fun x => f (p+x)) ≤
        scaledHolderNorm D k α (2*r) (fun x => f (p+x)) := by simpa using h
    exact h'.trans hrestB
  have hu : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
  refine ⟨hsmall.add hg hu,?_⟩
  have h := scaledHolderNorm_add_le hu hsmall hg
  calc
    _ ≤ scaledHolderNorm D k α r (fun x => f (p+x)) + scaledHolderNorm D k α r g := h
    _ ≤ A*r^2+B*r^2 := add_le_add hsmallB hgB
    _ = (A+B)*r^2 := by ring

/-- The actual smooth finite field and complete selected self error admit a
single weighted scaled Holder estimate on each puncture-centred ball, on one
common balanced branch. -/
theorem forceBall_full_local_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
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
            let bg := fun x : ℝ × ℝ => τ*(A.background/d * upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x.1))
            let bd := fun x : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x
            let rest := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let rem := fun f : (ℝ × ℝ → ℝ) => fun x => f x-f p-fderiv ℝ f p (x-p)
            let g := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
              (τ*A.fullWeight i)*nativeForceCentredError d a x
            let D := Metric.ball w δ
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T₀,C₀,C₁,hr₀,hchosen,hT₀,hC₀,hC₁,hbranch⟩ := forceBall_selected_self_scaled_holder γ b k hα hα1
  refine ⟨r₀,T₀/2,4*C₀+C₁,hr₀,hchosen,by positivity,by positivity,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hsmooth,hself⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (by linarith)),?_⟩
  intro i w a p r hr hrT δ bg bd rest rem g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let q := τ*A.fullWeight i
  let f := fun x => rem bg x+rem bd x+τ*rem rest x
  let v := fun x => q*nativeForceCentredError d a x
  have hq : 0 ≤ q := by
    dsimp [q,τ]
    have hh := hw i
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h2 : 2*r ≤ T₀ := by linarith
  have hf := hsmooth i (2*r) (by positivity) h2
  have hv := hself i w hr (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+‖articlePoleRelativePlaneCLM‖))).2
    have hh := norm_nonneg articlePoleRelativePlaneCLM
    nlinarith
  have hwr : ‖w‖ ≤ r := nativeFixedSource_radius_bounds a w |>.1
  have hfB : scaledHolderNorm (Metric.ball p (2*r)) k α (2*r) f ≤ (4*C₀*q)*r^2 := by
    have hh := hf.2
    convert hh using 1 <;> dsimp [q] <;> ring
  have hvB : scaledHolderNorm D k α r v ≤ (C₁*q*(1+|Real.log r|))*r^2 := hv.2
  have h := translated_smooth_add_local_holder p w f v hr hδ hδr hwr hf.1 hfB hv.1 hvB
  have he : g = (fun x => f (p+x)+v x) := by funext x; dsimp [g,f,v,q]
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  have hlog : 1 ≤ 1+|Real.log r| := by linarith [abs_nonneg (Real.log r)]
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*C₀*q*r^2 by positivity)
  dsimp [q] at *
  nlinarith

end SteklovLean.Realization.Finite.BridgeScale


