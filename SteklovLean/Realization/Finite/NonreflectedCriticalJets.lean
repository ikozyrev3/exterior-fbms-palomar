module

public import SteklovLean.Realization.Finite.NonreflectedScaling
public import SteklovLean.Realization.Finite.SelfForceAllOrdersBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual coordinate-section iterated derivatives depend only on the
joint germ, with no differentiability assumption or assigned jets. -/
theorem coordinate_iteratedDeriv_eventuallyEq {E : Type*} [TopologicalSpace E]
    (n : ℕ) (f g : E → ℝ) (a : E → ℝ → E) (e : E → ℝ) (z : E)
    (hfg : f =ᶠ[𝓝 z] g) (ha : ∀ p, Continuous (a p)) (he : ∀ p, a p (e p) = p) :
    (fun p => iteratedDeriv n (fun t => f (a p t)) (e p)) =ᶠ[𝓝 z]
      (fun p => iteratedDeriv n (fun t => g (a p t)) (e p)) := by
  filter_upwards [hfg.eventually_nhds] with p hp
  have ht : Tendsto (a p) (𝓝 (e p)) (𝓝 p) := by
    simpa only [he p] using ((ha p).continuousAt (x := e p)).tendsto
  have hp' : f =ᶠ[𝓝 p] g := hp
  exact (hp'.comp_tendsto ht).iteratedDeriv_eq n

/-- Locality of ALL actual mixed derivatives, including their parameter. -/
theorem parameterMixedDerivative_eventuallyEq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m r l : ℕ) (f g : P → ℝ → ℝ → ℝ → ℝ) (z : P × ((ℝ × ℝ) × ℝ))
    (hfg : (fun y : P × ((ℝ × ℝ) × ℝ) => f y.1 y.2.1.1 y.2.1.2 y.2.2) =ᶠ[𝓝 z]
      (fun y : P × ((ℝ × ℝ) × ℝ) => g y.1 y.2.1.1 y.2.1.2 y.2.2)) :
    (fun y : P × ((ℝ × ℝ) × ℝ) => parameterMixedDerivative m r l f y.1 y.2.1.1 y.2.1.2 y.2.2) =ᶠ[𝓝 z]
      (fun y : P × ((ℝ × ℝ) × ℝ) => parameterMixedDerivative m r l g y.1 y.2.1.1 y.2.1.2 y.2.2) := by
  have hL := coordinate_iteratedDeriv_eventuallyEq l _ _
    (fun y : P × ((ℝ × ℝ) × ℝ) => fun t => (y.1,((y.2.1.1,y.2.1.2),t)))
    (fun y => y.2.2) z hfg (by intro p; fun_prop) (by intro p; rfl)
  have hR := coordinate_iteratedDeriv_eventuallyEq r _ _
    (fun y : P × ((ℝ × ℝ) × ℝ) => fun t => (y.1,((y.2.1.1,t),y.2.2)))
    (fun y => y.2.1.2) z hL (by intro p; fun_prop) (by intro p; rfl)
  exact coordinate_iteratedDeriv_eventuallyEq m _ _
    (fun y : P × ((ℝ × ℝ) × ℝ) => fun t => (y.1,((t,y.2.1.2),y.2.2)))
    (fun y => y.2.1.1) z hR (by intro p; fun_prop) (by intro p; rfl)

/-- Constants are transported through the genuine nested derivatives. -/
theorem parameterMixedDerivative_const_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m r l : ℕ) (C : ℝ) (f : P → ℝ → ℝ → ℝ → ℝ) (p : P) (x xp phi : ℝ) :
    parameterMixedDerivative m r l (fun q u v theta => C * f q u v theta) p x xp phi =
      C * parameterMixedDerivative m r l f p x xp phi := by
  unfold parameterMixedDerivative
  simp only [iteratedDeriv_const_mul_field]

/-- ACTUAL mixed derivatives of the ORIGINAL nonreflected error inherit
its exact normalized scale by a proved LOCAL off-diagonal germ identity. -/
theorem interiorNonreflectedError_mixed_eq_normalized (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0) (T x xp phi : ℝ)
    (hA : 0 ≤ T - Real.artanh c + c⁻¹)
    (hne : Complex.exp ((x : ℂ) + (phi : ℂ) * Complex.I) ≠ Complex.exp (xp : ℂ)) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => interiorNonreflectedError c (T + u) (T + v) theta) phi) xp) x =
      (Real.exp (-2 * T) * (1 + (T - Real.artanh c + c⁻¹))) *
        parameterMixedDerivative m r l nonreflectedNormalizedFamily
          (Real.exp (-2 * T),(T - Real.artanh c + c⁻¹) / (1 + (T - Real.artanh c + c⁻¹))) x xp phi := by
  let C := Real.exp (-2 * T) * (1 + (T - Real.artanh c + c⁻¹))
  let p := (Real.exp (-2 * T),(T - Real.artanh c + c⁻¹) / (1 + (T - Real.artanh c + c⁻¹)))
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u v theta => interiorNonreflectedError c (T + u) (T + v) theta
  let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ u v theta => C * nonreflectedNormalizedFamily p u v theta
  have hF : Continuous (fun y : ℝ × ((ℝ × ℝ) × ℝ) =>
      Complex.exp ((y.2.1.1 : ℂ) + (y.2.2 : ℂ) * Complex.I)) := by fun_prop
  have hG : Continuous (fun y : ℝ × ((ℝ × ℝ) × ℝ) => Complex.exp (y.2.1.2 : ℂ)) := by fun_prop
  have hfg : (fun y : ℝ × ((ℝ × ℝ) × ℝ) => f y.1 y.2.1.1 y.2.1.2 y.2.2) =ᶠ[𝓝 ((0 : ℝ),((x,xp),phi))]
      (fun y : ℝ × ((ℝ × ℝ) × ℝ) => g y.1 y.2.1.1 y.2.1.2 y.2.2) := by
    filter_upwards [(isOpen_ne_fun hF hG).mem_nhds hne] with y hy
    exact interiorNonreflectedError_eq_normalized hc hc1 hd T _ _ _ hA hy
  have he := (parameterMixedDerivative_eventuallyEq m r l f g ((0 : ℝ),((x,xp),phi)) hfg).eq_of_nhds
  change parameterMixedDerivative m r l f 0 x xp phi = _
  rw [he]
  exact parameterMixedDerivative_const_mul m r l C (fun _ : ℝ => nonreflectedNormalizedFamily p) 0 x xp phi

/-- The ACTUAL source scaling parameters lie in the compact square and
the extracted factor has the required (1+T)*d^20 upper bound. -/
theorem nonreflectedCriticalParameters_eventually :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      let c := realizationCriticalParameter d
      let T := realizationCriticalHeight d
      let A := T - Real.artanh c + c⁻¹
      0 ≤ T ∧ 0 ≤ A ∧
      (Real.exp (-2 * T),A / (1 + A)) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      0 ≤ Real.exp (-2 * T) * (1 + A) ∧
      Real.exp (-2 * T) * (1 + A) ≤ 3 * (1 + T) * d ^ (20 : ℕ) := by
  obtain ⟨C,hC,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hgeometry 0 (by norm_num), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hdom hd0 hdhalf
  dsimp only
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)
  have hhalf := realizationCriticalParameter_ge_half hdhalf.le
  have ht0 : 0 ≤ Real.artanh (realizationCriticalParameter d) := Real.artanh_nonneg hc.1.le
  have hgap := (hdom 0 (by simp)).1
  have hT : 0 ≤ realizationCriticalHeight d := by linarith
  have hinv0 : 0 ≤ (realizationCriticalParameter d)⁻¹ := inv_nonneg.mpr hc.1.le
  have hinv : (realizationCriticalParameter d)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hc.1).mpr
    linarith
  let A := realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) + (realizationCriticalParameter d)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hAup : 1 + A ≤ 3 * (1 + realizationCriticalHeight d) := by dsimp [A]; linarith
  have hb0 : 0 ≤ A / (1 + A) := by positivity
  have hb1 : A / (1 + A) ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + A)).mpr (by linarith)
  have hq1 : Real.exp (-2 * realizationCriticalHeight d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hscale : Real.exp (-2 * (realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d))) = d ^ (20 : ℕ) := by
    simpa using realizationCriticalHeight_exp_shift (show 0 < d from hd0) 0
  have hqsmall : Real.exp (-2 * realizationCriticalHeight d) ≤ d ^ (20 : ℕ) := by
    rw [← hscale]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨hT,hA,⟨⟨(Real.exp_pos _).le,hq1⟩,⟨hb0,hb1⟩⟩,by positivity, ?_⟩
  calc
    _ ≤ d ^ (20 : ℕ) * (3 * (1 + realizationCriticalHeight d)) :=
      mul_le_mul hqsmall hAup (by positivity) (pow_nonneg (show (0 : ℝ) ≤ d from le_of_lt hd0) 20)
    _ = _ := by ring


/-- The ACTUAL original nonreflected error has the claimed source rate
at EVERY fixed mixed order, uniformly on any compact off-diagonal set.
Both source and evaluation heights are differentiated in their moving coordinates. -/
theorem interiorNonreflectedError_mixed_critical_compact_bound (m r l : ℕ) {K : Set ((ℝ × ℝ) × ℝ)}
    (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ) + (z.2 : ℂ) * Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => interiorNonreflectedError (realizationCriticalParameter d)
          (realizationCriticalHeight d + u) (realizationCriticalHeight d + v) theta) z.2) z.1.2) z.1.1| ≤
            C * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := nonreflectedNormalizedMixed_compact_bound m r l hK hsep
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [nonreflectedCriticalParameters_eventually, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hparams hd0 hdhalf
  intro z hz
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact ne_of_gt hd0
  dsimp only at hparams
  rw [interiorNonreflectedError_mixed_eq_normalized m r l hc.1 hc.2 hcrit _ _ _ _ hparams.2.1 (hsep z hz),
    abs_mul, abs_of_nonneg hparams.2.2.2.1]
  have hb := hbound _ hparams.2.2.1 z hz
  calc
    _ ≤ (Real.exp (-2 * realizationCriticalHeight d) *
        (1 + (realizationCriticalHeight d - Real.artanh (realizationCriticalParameter d) +
          (realizationCriticalParameter d)⁻¹))) * C :=
      mul_le_mul_of_nonneg_left hb hparams.2.2.2.1
    _ ≤ (3 * (1 + realizationCriticalHeight d) * d ^ (20 : ℕ)) * C :=
      mul_le_mul_of_nonneg_right hparams.2.2.2.2 hC.le
    _ = _ := by ring


end SteklovLean.Realization.Finite


