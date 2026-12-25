module

public import SteklovLean.Realization.Finite.BridgeGapUniformNeighborhood
public import SteklovLean.Realization.Finite.BridgeOtherPoleScaledHolder
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- The actual sum of all other full poles has a common scaled Holder
Taylor-remainder bound at every full pole over one balanced force ball. -/
theorem forceBall_other_poles_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ L T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L ∧
          ∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ T →
            let p := (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d,doublingAngle z.1 i)
            let f := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let g := fun x => f x-f p-fderiv ℝ f p (x-p)
            let D := Metric.ball p r
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤ C*L*r^2 := by
  classical
  obtain ⟨r₀,L,ε,hr₀,hchosen,hL,hε,hbranch⟩ := forceBall_exists_uniform_other_pole_neighborhood γ b
  obtain ⟨C,hC,hholder⟩ := interiorPole_finite_fixed_gap_scaled_holder k hα hα1 2 (ε/2) (by norm_num) (by positivity)
  let T := min 1 (ε/4)
  have hT : 0 < T := by dsimp [T]; positivity
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTε : T ≤ ε/2 := (min_le_right (1:ℝ) (ε/4)).trans (by linarith)
  refine ⟨r₀,L,T,C,hr₀,hchosen,hL,hT,hC,?_⟩
  filter_upwards [hbranch,hholder] with d hb hh F hF
  obtain ⟨z,hz,hres,hscale,hw,hgap,hpos,hbg,hbd,hfull⟩ := hb F hF
  have hgapT : ∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
      0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates t ((criticalFiniteDoublingData d z.1 z.2.2.2).fullPole j).1.1
          (doublingAngle z.1 i+θ) ((criticalFiniteDoublingData d z.1 z.2.2.2).fullPole j).1.2) := by
    intro i j hij θ t hθ
    exact (by positivity : 0 < ε/2).trans_le (hgap i j hij θ t (hθ.trans hTε))
  refine ⟨z,hz,hres,hscale,hw,hpos,hgapT,hbg,hbd,hfull,?_⟩
  intro i r hr hrT p f g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let xp := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
  let θ := doublingAngle z.1 i
  have hxp : |xp| ≤ 1 := hpos i
  have hpoint (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) :
      |x.1-xp| ≤ T ∧ |x.2-θ| ≤ T := by
    have hn : ‖x-p‖ ≤ T := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    constructor
    · exact (by simpa [p,xp,Real.norm_eq_abs] using norm_fst_le (x-p) : |x.1-xp| ≤ ‖x-p‖) |>.trans hn
    · exact (by simpa [p,θ,Real.norm_eq_abs] using norm_snd_le (x-p) : |x.2-θ| ≤ ‖x-p‖) |>.trans hn
  have htarget (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) : |x.1| ≤ (2:ℝ) := by
    have hh' := abs_add_le (x.1-xp) xp
    have he : x.1-xp+xp = x.1 := by ring
    rw [he] at hh'
    have hb := (hpoint x hx).1
    linarith
  have hsource : ∀ j : {j : ZMod γ // j ≠ i}, |((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d| ≤ (2:ℝ) := by
    intro j
    linarith [hpos j.1]
  have hsep (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) (j : {j : ZMod γ // j ≠ i}) :
      ε/2 ≤ articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+x.1)
          (realizationCriticalHeight d+(((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d))
          x.2 ((A.fullPole j.1).1.2)) := by
    have hh' := hgap i j.1 (Ne.symm j.2) (x.2-θ) (realizationCriticalHeight d+x.1) ((hpoint x hx).2.trans hTε)
    have he : θ+(x.2-θ) = x.2 := by ring
    rw [he] at hh'
    simpa using hh'
  have hweight : (∑ j : {j : ZMod γ // j ≠ i}, |A.fullWeight j.1|) ≤ L := by
    have he : (∑ j : {j : ZMod γ // j ≠ i}, |A.fullWeight j.1|) =
        ∑ j ∈ Finset.univ.erase i, |A.fullWeight j| := by
      symm
      exact Finset.sum_subtype (s := Finset.univ.erase i) (p := fun j : ZMod γ => j ≠ i)
        (F := inferInstance) (by intro j; simp) _
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)).trans hfull
  have h := hh _ _ (fun j : {j : ZMod γ // j ≠ i} => A.fullWeight j.1) p T hT
    htarget hsource hsep r hr (hrT.trans hT1) hrT
  refine ⟨h.1,?_⟩
  exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hC.le) (sq_nonneg _))


/-- The waist-weighted sum of all other full poles has a common scaled Holder
Taylor-remainder bound at every full pole over one balanced force ball. -/
theorem forceBall_weighted_other_poles_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ L T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L ∧
          ∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ T →
            let p := (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d,doublingAngle z.1 i)
            let f := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let g := fun x => waist γ b r₀ d F * (f x-f p-fderiv ℝ f p (x-p))
            let D := Metric.ball p r
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤ C*L*(waist γ b r₀ d F*A.fullWeight i)*r^2 := by
  obtain ⟨r₀,L,T,C,hr₀,hchosen,hL,hT,hC,hbranch⟩ := forceBall_other_poles_scaled_holder γ b k hα hα1
  refine ⟨r₀,L,T,2*C,hr₀,hchosen,hL,hT,by positivity,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hbg,hbd,hfull,hother⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,hgap,hbg,hbd,hfull,?_⟩
  intro i r hr hrT p f g D
  let τ := waist γ b r₀ d F
  let g₀ := fun x : ℝ × ℝ => f x-f p-fderiv ℝ f p (x-p)
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hw' : 1/2 ≤ (criticalFiniteDoublingData d z.1 z.2.2.2).fullWeight i := hw i
  have h := hother i r hr hrT
  have hg : g = τ • g₀ := by funext x; rfl
  rw [hg]
  refine ⟨h.1.const_smul Metric.isOpen_ball.uniqueDiffOn τ,?_⟩
  rw [scaledHolderNorm_smul D Metric.isOpen_ball.uniqueDiffOn h.1 τ,Real.norm_eq_abs,abs_of_nonneg hτ]
  calc
    _ ≤ τ*(C*L*r^2) := mul_le_mul_of_nonneg_left h.2 hτ
    _ ≤ (2*C)*L*(τ*(criticalFiniteDoublingData d z.1 z.2.2.2).fullWeight i)*r^2 := by
      have hh : 0 ≤ (2*(criticalFiniteDoublingData d z.1 z.2.2.2).fullWeight i-1)*(τ*C*L*r^2) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith

end SteklovLean.Realization.Finite.BridgeScale


