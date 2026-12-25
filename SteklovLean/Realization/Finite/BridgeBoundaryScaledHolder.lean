module

public import SteklovLean.Realization.Finite.BridgeBoundaryFiniteCriticalJets
public import SteklovLean.Realization.Finite.BridgeCenteredScaledHolder
public import SteklovLean.Realization.Finite.ScaledHolderLinear
public import SteklovLean.Realization.Finite.UniformGeometryActualFieldJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- Every positive target jet of the actual finite boundary chart has the
uniform critical d^9 gain for bounded height offsets. -/
theorem boundaryPole_native_positive_uniform_jets {J : Type*} [Fintype J]
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : J → AddCircle (2*Real.pi), ∀ w : J → ℝ,
        ∀ x : ℝ × ℝ, |x.1| ≤ M →
        ‖iteratedFDeriv ℝ (n+1) (finiteDoublingBoundaryPoleSumLift d v w) x‖ ≤
          C*d^9*(∑ j, |w j|) := by
  obtain ⟨C,hC,hbound⟩ := finiteBoundaryTwoAnglePolePullbackSum_positive_critical_jets (J := J) n (K := Icc (-M) M) isCompact_Icc
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM] with d hb hg v w x hx
  let beta : J → ℝ := fun j => Real.Angle.toReal (v j : Real.Angle)
  have hrep : ∀ j, (beta j : AddCircle (2*Real.pi)) = v j := fun j => Real.Angle.coe_toReal _
  let f := finiteDoublingBoundaryPoleSumLift d v w
  let g := finiteBoundaryTwoAnglePolePullbackSum d v beta w
  have hlocal : f =ᶠ[𝓝 x] g := by
    have hfar := (hg x.1 hx).1
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_fst)).mem_nhds hfar] with y hy
    have h1 := finiteDoublingBoundaryPoleSumLift_eq_native_extensions v w y hy
    have h2 := finiteBoundaryTwoAnglePolePullbackSum_eq_native_extensions (x := y.1) (theta := y.2) v beta w hrep hy
    exact h1.trans h2.symm
  have he := (hlocal.iteratedFDeriv ℝ (n+1)).eq_of_nhds
  have hh := hb v beta w hrep x.1 (abs_le.mp hx) x.2
  rw [he]
  exact hh

/-- The centered actual boundary-pole sum has a quadratic scaled Holder
bound with its d^9 critical gain and its true sum of source weights. -/
theorem boundaryPole_native_scaled_holder {J : Type*} [Fintype J] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (v : J → AddCircle (2*Real.pi)) (w : J → ℝ) (p : ℝ × ℝ) (T : ℝ), 0 < T →
        (∀ x ∈ Metric.closedBall p T, |x.1| ≤ M) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
          let f := finiteDoublingBoundaryPoleSumLift d v w
          let g := fun x => f x-f p-fderiv ℝ f p (x-p)
          let D := Metric.ball p r
          MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
            C*d^9*(∑ j, |w j|)*r^2 := by
  classical
  have hex (j : Fin (k+1)) := boundaryPole_native_positive_uniform_jets (J := J) (j.1+1) M hM
  choose B hB hbound using hex
  let D := 1+∑ j : Fin (k+1), B j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ j : Fin (k+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    dsimp [D]; linarith
  have hBD (j : Fin (k+1)) : B j ≤ D := by
    have hh : B j ≤ ∑ l : Fin (k+1), B l :=
      Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ j)
    dsimp [D]; linarith
  let K := (k:ℝ)+1+(2:ℝ)^(1-α)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨K*D,by positivity,?_⟩
  have hall := Filter.eventually_all.mpr hbound
  filter_upwards [hall,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hg hdpos hdhalf v w p T hT htarget r hr hr1 hrT f g S
  change 0 < d at hdpos
  let W := ∑ i, |w i|
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsf (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) : ContDiffAt ℝ ∞ f x :=
    finiteBoundaryPoleSumLift_contDiffAt_far d v w x hdpos hdhalf (hg x.1 (htarget x hx)).1
  have hjet (j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k+2) (x : ℝ × ℝ)
      (hx : x ∈ Metric.closedBall p T) : ‖iteratedFDeriv ℝ j f x‖ ≤ D*d^9*W := by
    let l : Fin (k+1) := ⟨j-2,by omega⟩
    have he : l.1+1+1 = j := by dsimp [l]; omega
    have hh := hd l v w x (htarget x hx)
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBD l) (pow_nonneg hdpos.le _)) hW)
  have hh := centered_remainder_scaled_holder k hα hα1 f p (by positivity : 0 ≤ D*d^9*W) hT hsf hjet r hr hr1 hrT
  refine ⟨hh.1,?_⟩
  exact hh.2.trans_eq (by dsimp [K]; ring)


/-- The waist-weighted centered actual boundary-pole sum has a quadratic scaled Holder
bound with its d^9 critical gain and its true sum of source weights. -/
theorem boundaryPole_native_weighted_scaled_holder {J : Type*} [Fintype J] (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (v : J → AddCircle (2*Real.pi)) (w : J → ℝ) (p : ℝ × ℝ) (T τ : ℝ), 0 < T → 0 ≤ τ →
        (∀ x ∈ Metric.closedBall p T, |x.1| ≤ M) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
          let f := finiteDoublingBoundaryPoleSumLift d v w
          let g := fun x => τ*(f x-f p-fderiv ℝ f p (x-p))
          let D := Metric.ball p r
          MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
            τ*C*d^9*(∑ j, |w j|)*r^2 := by
  obtain ⟨C,hC,hbound⟩ := boundaryPole_native_scaled_holder (J := J) k hα hα1 M hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd v w p T τ hT hτ htarget r hr hr1 hrT f g D
  let g₀ := fun x : ℝ × ℝ => f x-f p-fderiv ℝ f p (x-p)
  have hh := hd v w p T hT htarget r hr hr1 hrT
  have he : g = τ • g₀ := by funext x; rfl
  rw [he]
  refine ⟨hh.1.const_smul Metric.isOpen_ball.uniqueDiffOn τ,?_⟩
  rw [scaledHolderNorm_smul D Metric.isOpen_ball.uniqueDiffOn hh.1 τ,Real.norm_eq_abs,abs_of_nonneg hτ]
  calc
    _ ≤ τ*(C*d^9*(∑ j, |w j|)*r^2) := mul_le_mul_of_nonneg_left hh.2 hτ
    _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeScale


