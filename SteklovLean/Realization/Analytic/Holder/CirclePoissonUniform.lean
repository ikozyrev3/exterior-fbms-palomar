module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonContinuous

@[expose] public section

/-! # Uniform Poisson boundary convergence for arbitrary continuous circle data
The proof uses the genuine mode response, the contraction bound, and the
Stone–Weierstrass density of complex trigonometric polynomials.
-/
noncomputable section
open scoped ComplexConjugate Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Filter
local instance localInstance_d28659cd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Extension outside valid radii by the identity, solely to state a limit
without proof-dependent function arguments. -/
def circlePoissonFamily (r : ℝ) :
    C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  if h : 0 ≤ r ∧ r < 1 then circlePoissonContinuousCLM h.1 h.2 else ContinuousLinearMap.id ℝ _

theorem circlePoissonFamily_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circlePoissonFamily r = circlePoissonContinuousCLM hr0 hr1 := by
  simp only [circlePoissonFamily, dite_eq_left (show 0 ≤ r ∧ r < 1 from ⟨hr0, hr1⟩)]

theorem norm_circlePoissonFamily_apply_le (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ)) :
    ‖circlePoissonFamily r F‖ ≤ ‖F‖ := by
  unfold circlePoissonFamily
  split_ifs with h
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_circlePoissonContinuousCLM_le h.1 h.2) (norm_nonneg F))
  · exact le_rfl

def circleComplexRealPart (F : C(AddCircle (2 * Real.pi), ℂ)) :
    C(AddCircle (2 * Real.pi), ℝ) := ⟨fun x => (F x).re, Complex.continuous_re.comp F.continuous⟩

theorem realPart_add (F G : C(AddCircle (2 * Real.pi), ℂ)) :
    circleComplexRealPart (F + G) = circleComplexRealPart F + circleComplexRealPart G := by ext x; rfl

theorem realPart_smul_pair (c : ℂ) (n : ℕ) :
    circleComplexRealPart (c • (fourier (n : ℤ) : C(AddCircle (2 * Real.pi), ℂ))) =
      ⟨realCirclePair (2 * Real.pi) n c.re (-c.im), continuous_realCirclePair _ _ _ _⟩ := by
  ext x
  change (c * fourier (n : ℤ) x).re = realCirclePair (2 * Real.pi) n c.re (-c.im) x
  simp only [Complex.mul_re, realCirclePair, circleCosine, circleSine]
  ring

theorem realPart_smul_neg_pair (c : ℂ) (n : ℕ) :
    circleComplexRealPart (c • (fourier (-(n : ℤ)) : C(AddCircle (2 * Real.pi), ℂ))) =
      ⟨realCirclePair (2 * Real.pi) n c.re c.im, continuous_realCirclePair _ _ _ _⟩ := by
  ext x
  change (c * fourier (-(n : ℤ)) x).re = realCirclePair (2 * Real.pi) n c.re c.im x
  rw [fourier_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, realCirclePair, circleCosine, circleSine]
  ring

theorem tendsto_family_pair (n : ℕ) (a b : ℝ) :
    Tendsto (fun r => circlePoissonFamily r
      (⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩ : C(AddCircle (2 * Real.pi), ℝ)))
      (𝓝[<] 1) (𝓝 ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩) := by
  let P : C(AddCircle (2 * Real.pi), ℝ) := ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩
  have h : Tendsto (fun r : ℝ => r^n • P) (𝓝[<] 1) (𝓝 P) := by
    simpa only [Pi.pow_apply, id_eq, one_pow, one_smul] using!
      (((continuous_id.pow n).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => P) (𝓝[<] (1 : ℝ)) (𝓝 P))
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1),
    (show ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r from
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with r hr1 hr0
  rw [circlePoissonFamily_eq hr0.le hr1]
  exact (circlePoissonContinuousCLM_pair hr0.le hr1 n a b).symm

/-- Convergence on the dense complex Fourier span, after every complex
scalar and real-part projection. -/
theorem tendsto_circlePoissonFamily_realPart_polynomial
    (F : C(AddCircle (2 * Real.pi), ℂ))
    (hF : F ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) (c : ℂ) :
    Tendsto (fun r => circlePoissonFamily r (circleComplexRealPart (c • F)))
      (𝓝[<] 1) (𝓝 (circleComplexRealPart (c • F))) := by
  induction hF using Submodule.span_induction generalizing c with
  | mem F hF =>
      obtain ⟨n, rfl⟩ := hF
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [realPart_smul_pair]; exact tendsto_family_pair n c.re (-c.im)
      · rw [realPart_smul_neg_pair]; exact tendsto_family_pair n c.re c.im
  | zero =>
      have hz : circleComplexRealPart (c • (0 : C(AddCircle (2 * Real.pi), ℂ))) = 0 := by ext x; simp [circleComplexRealPart]
      simp only [hz, map_zero]
      exact tendsto_const_nhds
  | add F G hF hG ihF ihG =>
      simp only [smul_add, realPart_add, map_add]
      exact (ihF c).add (ihG c)
  | smul a F hF ih =>
      simpa only [smul_smul] using ih (c * a)

theorem norm_circleComplexRealPart_le (F : C(AddCircle (2 * Real.pi), ℂ)) :
    ‖circleComplexRealPart F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro x
  exact Complex.abs_re_le_norm (F x) |>.trans (F.norm_coe_le_norm x)

/-- The genuine Poisson integrals converge uniformly for every continuous
real circle function, with no Fourier summability hypothesis. -/
theorem tendsto_circlePoissonFamily (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Tendsto (fun r => circlePoissonFamily r F) (𝓝[<] 1) (𝓝 F) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have hG : circleComplexRealPart G = F := by ext x; rfl
  have hd : Dense (↑(Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
      Set C(AddCircle (2 * Real.pi), ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    rfl
  obtain ⟨P, hP, hclose⟩ := hd.exists_dist_lt G (show 0 < ε / 3 by positivity)
  let Q := circleComplexRealPart P
  have hq : ‖F - Q‖ < ε / 3 := by
    have he : F - Q = circleComplexRealPart (G - P) := by ext x; simp [Q, circleComplexRealPart, G]
    rw [he]
    exact (norm_circleComplexRealPart_le (G - P)).trans_lt (by simpa only [dist_eq_norm] using hclose)
  have hp : Tendsto (fun r => circlePoissonFamily r Q) (𝓝[<] 1) (𝓝 Q) := by
    simpa only [one_smul] using tendsto_circlePoissonFamily_realPart_polynomial P hP 1
  have he := hp.eventually (Metric.ball_mem_nhds Q (show 0 < ε / 3 by positivity))
  filter_upwards [he] with r hr
  change dist (circlePoissonFamily r Q) Q < ε / 3 at hr
  rw [dist_eq_norm] at hr ⊢
  have hcontract : ‖circlePoissonFamily r F - circlePoissonFamily r Q‖ ≤ ‖F - Q‖ := by
    rw [← map_sub]
    exact norm_circlePoissonFamily_apply_le r (F - Q)
  have htri : ‖circlePoissonFamily r F - F‖ ≤
      ‖F - Q‖ + (‖circlePoissonFamily r Q - Q‖ + ‖Q - F‖) :=
    (norm_sub_le_norm_sub_add_norm_sub (circlePoissonFamily r F) (circlePoissonFamily r Q) F).trans
      (add_le_add hcontract (norm_sub_le_norm_sub_add_norm_sub (circlePoissonFamily r Q) Q F))
  rw [norm_sub_rev Q F] at htri
  linarith


end Steklov.Realization.Analytic.Holder
