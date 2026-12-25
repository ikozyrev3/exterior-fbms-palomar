module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreSeparation
public import SteklovLean.Realization.Analytic.FilledGreenLogHyperbolicFormula
public import SteklovLean.Realization.Analytic.FilledHomogeneousEndNormalization
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingFullPoleFieldFamily
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfCentreAngles

@[expose] public section

/-! Transfer the exact Fourier singular decomposition to the full-pole fields
provided by the §4 interface. This is the local bridge needed before
extracting the physical regular-constant matrix in §7. -/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

/-- The exponential argument of the cylindrical logarithmic singularity when
the receiver is written in physical complex coordinates at a source of scale
`k`. The reflection of the real part matches the absolute vertical distance
in the exact cylinder kernel. -/
def articlePhysicalLogExpArgument (k : ℝ) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (-|z.re|, z.im) / (k : ℂ)

theorem articlePhysicalLogExpArgument_norm {k : ℝ} (hk : 0 < k) (z : ℂ) :
    ‖articlePhysicalLogExpArgument k z‖ = ‖z‖ / k := by
  have hreflect : ‖Complex.equivRealProdCLM.symm (-|z.re|, z.im)‖ = ‖z‖ := by
    simp [Complex.norm_def, Complex.normSq_apply, Complex.equivRealProdCLM_symm_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [articlePhysicalLogExpArgument, norm_div, hreflect]
  simp [Complex.norm_def, abs_of_pos hk]

theorem articlePhysicalLogExpArgument_eq_scaled_pair {k : ℝ} (hk : 0 < k) (z : ℂ) :
    articlePhysicalLogExpArgument k z =
      Complex.equivRealProdCLM.symm (-|z.re / k|, z.im / k) := by
  apply Complex.ext
  · simp [articlePhysicalLogExpArgument, Complex.equivRealProdCLM_symm_apply,
      abs_div, abs_of_pos hk, Complex.div_ofReal, Complex.ofReal_div]
    ring
  · simp [articlePhysicalLogExpArgument, Complex.equivRealProdCLM_symm_apply,
      Complex.div_ofReal, Complex.ofReal_div]

theorem articlePhysicalLogExpArgument_continuous (k : ℝ) :
    Continuous (articlePhysicalLogExpArgument k) := by
  unfold articlePhysicalLogExpArgument
  fun_prop

/-- The norm of the exponential cylinder singularity is asymptotic to the
physical radius. This is the universal analytic input for converting the
article's cylinder logarithm to its physical local coordinate. -/
theorem tendsto_norm_one_sub_exp_div_norm_zero :
    Tendsto (fun z : ℂ => ‖(1 : ℂ) - Complex.exp z‖ / ‖z‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℝ)) := by
  have hslope : Tendsto
      (fun z : ℂ => z⁻¹ • (Complex.exp z - 1))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa [Complex.exp_zero] using
      (Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope_zero
  have hnormRaw := (continuous_norm.tendsto (1 : ℂ)).comp hslope
  have hnorm : Tendsto (fun z : ℂ => ‖z⁻¹ • (Complex.exp z - 1)‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, norm_one] using hnormRaw
  have heq : (fun z : ℂ => ‖z⁻¹ • (Complex.exp z - 1)‖) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ => ‖(1 : ℂ) - Complex.exp z‖ / ‖z‖) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [smul_eq_mul, norm_mul, norm_inv, norm_sub_rev]
    rw [div_eq_mul_inv]
    ring
  exact (tendsto_congr' heq).mp hnorm

/-- At a physical local coordinate `z`, the exact cylinder singularity
differs from `log ‖z‖ - log k` by a term tending to zero. The source height is
arbitrary; only the positive chart scale is used. -/
theorem tendsto_filledGreenLogSingularReal_physical_radius_remainder
    {k s : ℝ} (hk : 0 < k) :
    Tendsto
      (fun z : ℂ => filledGreenLogSingularReal (s + z.re / k) s (z.im / k) -
        Real.log ‖z‖ + Real.log k)
      (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
  let w : ℂ → ℂ := articlePhysicalLogExpArgument k
  have hw0 : w 0 = 0 := by simp [w, articlePhysicalLogExpArgument]
  have hw_cont : Continuous w := articlePhysicalLogExpArgument_continuous k
  have hw_to : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hw0] using (hw_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw_ne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), w z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro heq
    have heq' : articlePhysicalLogExpArgument k z = 0 := by simpa [w] using heq
    have hzNorm : ‖z‖ / k = 0 := by
      rw [← articlePhysicalLogExpArgument_norm hk z, heq']
      simp
    have hnorm : ‖z‖ = 0 := (div_eq_zero_iff).mp hzNorm |>.resolve_right (ne_of_gt hk)
    exact hz (norm_eq_zero.mp hnorm)
  have hw : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_to, hw_ne⟩
  have hratio := (tendsto_norm_one_sub_exp_div_norm_zero.comp hw)
  have hlogratio : Tendsto
      (fun z : ℂ => Real.log
        (‖(1 : ℂ) - Complex.exp (w z)‖ / ‖w z‖))
      (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    simpa only [Function.comp_def, Real.log_one] using h
  have heq : (fun z : ℂ => Real.log ‖(1 : ℂ) - Complex.exp (w z)‖ -
      Real.log ‖z‖ + Real.log k) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ => Real.log
        (‖(1 : ℂ) - Complex.exp (w z)‖ / ‖w z‖)) := by
    have hIoo : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hq : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),
        0 < ‖(1 : ℂ) - Complex.exp (w z)‖ / ‖w z‖ := by
      filter_upwards [hratio.eventually hIoo] with z hz
      simpa only [Function.comp_def] using hz.1
    filter_upwards [self_mem_nhdsWithin, hq] with z hz hqz
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hwnorm : ‖w z‖ = ‖z‖ / k := articlePhysicalLogExpArgument_norm hk z
    have hwnormpos : 0 < ‖w z‖ := by rw [hwnorm]; positivity
    have hnum : 0 < ‖(1 : ℂ) - Complex.exp (w z)‖ :=
      (div_pos_iff_of_pos_right hwnormpos).mp hqz
    have hlogw : Real.log ‖w z‖ = Real.log ‖z‖ - Real.log k := by
      rw [hwnorm, Real.log_div (ne_of_gt hznorm) (ne_of_gt hk)]
    rw [Real.log_div (ne_of_gt hnum) (ne_of_gt hwnormpos), hlogw]
    ring
  have hkernel : (fun z : ℂ => filledGreenLogSingularReal (s + z.re / k) s (z.im / k) -
      Real.log ‖z‖ + Real.log k) =
      (fun z : ℂ => Real.log ‖(1 : ℂ) - Complex.exp (w z)‖ -
        Real.log ‖z‖ + Real.log k) := by
    funext z
    congr 2
    unfold filledGreenLogSingularReal
    have habs : |(s + z.re / k) - s| = |z.re / k| := by
      congr 1
      ring
    have hscaledPair : (⟨-|z.re / k|, z.im / k⟩ : ℂ) =
        Complex.equivRealProdCLM.symm (-|z.re / k|, z.im / k) := by
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
    rw [habs, hscaledPair, ← articlePhysicalLogExpArgument_eq_scaled_pair hk z]
  have hcombined :
      (fun z : ℂ => filledGreenLogSingularReal (s + z.re / k) s (z.im / k) -
        Real.log ‖z‖ + Real.log k) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ => Real.log
        (‖(1 : ℂ) - Complex.exp (w z)‖ / ‖w z‖)) := by
    filter_upwards [heq] with z hz
    rw [congrFun hkernel z]
    exact hz
  exact (tendsto_congr' hcombined).mpr hlogratio

/-- The same physical-radius comparison with the receiver angle represented
in `AddCircle`; this is the form used by the full-pole adapter. -/
theorem tendsto_filledGreenLogSingularOnCircle_physical_radius_remainder
    {k s : ℝ} (hk : 0 < k) :
    Tendsto
      (fun z : ℂ => filledGreenLogSingularOnCircle (s + z.re / k) s
          ((z.im / k : ℝ) : AddCircle (2 * Real.pi)) -
        Real.log ‖z‖ + Real.log k)
      (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
  have h := tendsto_filledGreenLogSingularReal_physical_radius_remainder
    (k := k) (s := s) hk
  simpa only [filledGreenLogSingularOnCircle_coe] using h


/-- The direct logarithmic singularity is continuous in height at every
nonzero angular separation from its source. -/
theorem filledGreenLogSingularOnCircle_continuousAt_height_of_angle_ne
    {s : ℝ} {θ φ : AddCircle (2 * Real.pi)} (hθ : θ ≠ φ) :
    ContinuousAt (fun t : ℝ =>
      filledGreenLogSingularOnCircle t s (θ - φ)) s := by
  obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk_surjective (θ - φ)
  have hnorm : 0 < ‖(1 : ℂ) - Complex.exp (⟨-|s-s|, ψ⟩ : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hexp : Complex.exp (⟨-|s-s|, ψ⟩ : ℂ) = 1 := by
      exact (sub_eq_zero.mp hz).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have him : ψ = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simpa using h
    have hzero : (ψ : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨n, by rw [zsmul_eq_mul, him]⟩
    have hdiff : θ - φ = 0 := by simpa [hψ] using hzero
    exact hθ (sub_eq_zero.mp hdiff)
  have hnormCont : ContinuousAt
      (fun t : ℝ => ‖(1 : ℂ) - Complex.exp (⟨-|t-s|, ψ⟩ : ℂ)‖) s := by
    have harg : Continuous (fun t : ℝ =>
        Complex.ofReal (-|t-s|) + Complex.ofReal ψ * Complex.I) := by fun_prop
    have hargEq (t : ℝ) :
        (⟨-|t-s|, ψ⟩ : ℂ) = Complex.ofReal (-|t-s|) + Complex.ofReal ψ * Complex.I := by
      apply Complex.ext <;> simp
    have hnormAux : Continuous (fun t : ℝ =>
        ‖(1 : ℂ) - Complex.exp
          (Complex.ofReal (-|t-s|) + Complex.ofReal ψ * Complex.I)‖) := by
      fun_prop
    have heq : (fun t : ℝ => ‖(1 : ℂ) - Complex.exp (⟨-|t-s|, ψ⟩ : ℂ)‖) =
        (fun t => ‖(1 : ℂ) - Complex.exp
          (Complex.ofReal (-|t-s|) + Complex.ofReal ψ * Complex.I)‖) := by
      funext t
      rw [hargEq]
    rw [heq]
    exact hnormAux.continuousAt
  have hlogCont : ContinuousAt
      (fun t : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (⟨-|t-s|, ψ⟩ : ℂ)‖) s :=
    ContinuousAt.comp (f := fun t : ℝ =>
      ‖(1 : ℂ) - Complex.exp (⟨-|t-s|, ψ⟩ : ℂ)‖) (g := Real.log) (x := s)
      (Real.continuousAt_log (ne_of_gt hnorm)) hnormCont
  have heq : (fun t : ℝ => filledGreenLogSingularOnCircle t s (θ - φ)) =
      (fun t => Real.log ‖(1 : ℂ) - Complex.exp (⟨-|t-s|, ψ⟩ : ℂ)‖) := by
    funext t
    rw [← hψ, filledGreenLogSingularOnCircle_coe]
    rfl
  rw [heq]
  exact hlogCont

/-- Positive angular separation and bounded vertical separation keep the
cylindrical logarithmic singularity uniformly bounded, including when the
two heights coincide. -/
theorem abs_filledGreenLogSingularOnCircle_le_of_angular_gap
    {t s δ M : ℝ} (θ φ : AddCircle (2 * Real.pi))
    (hδ : 0 < δ) (hangle : δ ≤ dist θ φ) (hM : |t - s| ≤ M) :
    |filledGreenLogSingularOnCircle t s (θ - φ)| ≤
      max |Real.log δ| |Real.log (max M Real.pi)| +
        |Real.log (Real.exp Real.pi + Real.pi) + Real.pi / 2 + Real.log 2| +
        |-Real.log (1 - Real.exp (-Real.pi)) + Real.log 2| := by
  let D := max M Real.pi
  let K₁ := Real.log (Real.exp Real.pi + Real.pi) + Real.pi / 2 + Real.log 2
  let K₂ := -Real.log (1 - Real.exp (-Real.pi)) + Real.log 2
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (t - s)) hM
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hangleUpper : dist θ φ ≤ Real.pi := by
    calc
      dist θ φ = ‖θ - φ‖ := by rw [dist_eq_norm]
      _ ≤ |2 * Real.pi| / 2 :=
        AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := θ - φ) (by positivity)
      _ = Real.pi := by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
  have hdistFormula : dist (t, θ) (s, φ) = max |t - s| (dist θ φ) := by
    rw [Prod.dist_eq, Real.dist_eq]
  have hdistLower : δ ≤ dist (t, θ) (s, φ) := by
    rw [hdistFormula]
    exact le_trans hangle (le_max_right _ _)
  have hdistUpper : dist (t, θ) (s, φ) ≤ D := by
    rw [hdistFormula]
    exact max_le_max hM hangleUpper
  have hdistPos : 0 < dist (t, θ) (s, φ) := lt_of_lt_of_le hδ hdistLower
  have hlogLower : Real.log δ ≤ Real.log (dist (t, θ) (s, φ)) :=
    Real.log_le_log hδ hdistLower
  have hlogUpper : Real.log (dist (t, θ) (s, φ)) ≤ Real.log D :=
    Real.log_le_log hdistPos hdistUpper
  let B := max |Real.log δ| |Real.log D|
  have hlogAbs : |Real.log (dist (t, θ) (s, φ))| ≤ B := by
    apply abs_le.mpr
    constructor
    · calc
        -B ≤ -|Real.log δ| := neg_le_neg (le_max_left _ _)
        _ ≤ Real.log δ := neg_abs_le _
        _ ≤ Real.log (dist (t, θ) (s, φ)) := hlogLower
    · exact hlogUpper.trans (le_abs_self _ |>.trans (le_max_right _ _))
  have hpoint := filledGreenLogSingularOnCircle_abs_le_quotient_log_distance
    t s θ φ
  have hbound : |filledGreenLogSingularOnCircle t s (θ - φ)| ≤
      B + |K₁| + |K₂| := by
    calc
      _ ≤ |Real.log (dist (t, θ) (s, φ))| + K₁ + K₂ := hpoint
      _ ≤ B + |K₁| + |K₂| := by
        have hK₁ : K₁ ≤ |K₁| := le_abs_self _
        have hK₂ : K₂ ≤ |K₂| := le_abs_self _
        linarith [hlogAbs]
  simpa [D, K₁, K₂, B] using hbound

/-- The diagonal physical regular coefficient extracted from the actual
full-pole field along its outgoing radial coordinate. -/
noncomputable def articleDoublingFullPoleDiagonalRegularCoefficient
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (d : ℝ) (j : Fin γ) : ℝ :=
  articleFullPhysicalRegularCoefficient (filledDoublingC d) d
    (filledDoublingA d)
    (articleDoublingFullCentreHeight P.centres d j)
    (articleDoublingFullCentreHeight P.centres d j) 0 True

/-- The actual full-pole field splits into the article's cylinder logarithmic
singularity and its continuous regular part away from the pole's radial line.
The interface supplies only the exact §4 pole-field formula. -/
theorem articleDoublingFullPoleField_eq_log_singular_add_regularPart
    {γ : ℕ}
    (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    {d t : ℝ} (j : Fin γ) (θ : AddCircle (2 * Real.pi))
    (hd₀ : 0 < d)
    (hc : 1 / 2 ≤ filledDoublingC d) (hc1 : filledDoublingC d ≤ 1)
    (hd : d ≤ 1 / 2)
    (ht : filledDoublingA d ≤ t)
    (hs : filledDoublingA d ≤ articleDoublingFullCentreHeight P.centres d j)
    (hts : t ≠ articleDoublingFullCentreHeight P.centres d j) :
    P.poleField d j t θ =
      filledGreenLogSingularOnCircle t
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) +
      filledGreenLogRegularPartOnCircle (filledDoublingC d) d
        (filledDoublingA d) t
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) := by
  rw [P.poleField_eq_formula d hd₀ hd j t θ ht hts]
  exact articleFullBoundedPoleField_eq_log_singular_add_regularPart
    hc hc1 hd ht hs hts θ (P.angles.angle d j)

/-- Extend the decomposition to a receiver at the source's height but a
different angle. Continuity is used only away from the source point; the
identity follows by taking a limit of the distinct-height decomposition. -/
theorem articleDoublingFullPoleField_eq_log_singular_add_regularPart_same_height
    {γ : ℕ}
    (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    {d : ℝ} (j : Fin γ) (θ : AddCircle (2 * Real.pi))
    (hd₀ : 0 < d)
    (hc : 1 / 2 ≤ filledDoublingC d) (hc1 : filledDoublingC d ≤ 1)
    (hd : d ≤ 1 / 2)
    (hsa : filledDoublingA d < articleDoublingFullCentreHeight P.centres d j)
    (hθ : θ ≠ P.angles.angle d j) :
    P.poleField d j (articleDoublingFullCentreHeight P.centres d j) θ =
      filledGreenLogSingularOnCircle
        (articleDoublingFullCentreHeight P.centres d j)
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) +
      filledGreenLogRegularPartOnCircle (filledDoublingC d) d
        (filledDoublingA d)
        (articleDoublingFullCentreHeight P.centres d j)
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) := by
  let a := filledDoublingA d
  let s := articleDoublingFullCentreHeight P.centres d j
  let φ := P.angles.angle d j
  let path : ℝ → ((Set.Ici a × Set.Ioi a) × AddCircle (2 * Real.pi)) :=
    fun ε => ((⟨max a (s + ε), by
      change a ≤ max a (s + ε)
      exact le_max_left _ _⟩, ⟨s, hsa⟩), θ - φ)
  let reg : ((Set.Ici a × Set.Ioi a) × AddCircle (2 * Real.pi)) → ℝ :=
    fun p => filledGreenLogRegularPartOnCircle (filledDoublingC d) d a
      p.1.1 p.1.2 p.2
  have hpath : ContinuousAt path 0 := by
    have hcont : Continuous path := by fun_prop
    exact hcont.continuousAt
  have hregCont := continuous_filledGreenLogRegularPartOnCircle_joint
    (a := a) hc hc1 hd
  have hregLimit : Tendsto (fun ε : ℝ => reg (path ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (filledGreenLogRegularPartOnCircle (filledDoublingC d) d a s s (θ - φ))) := by
    have h := (hregCont.continuousAt.comp hpath).tendsto
    have h' : Tendsto (fun ε : ℝ => reg (path ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (filledGreenLogRegularPartOnCircle (filledDoublingC d) d a s s (θ - φ))) := by
      simpa [Function.comp_def, reg, path, a, s, φ, max_eq_right hsa.le] using
        h.mono_left (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
    simpa [reg, path, a, s, φ, max_eq_right hsa.le] using h'
  have hmax : (fun ε : ℝ => max a (s + ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => s + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := by simpa using hε
    rw [max_eq_right]
    linarith
  have hregular : Tendsto
      (fun ε : ℝ => filledGreenLogRegularPartOnCircle (filledDoublingC d) d a
        (s + ε) s (θ - φ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (filledGreenLogRegularPartOnCircle (filledDoublingC d) d a s s (θ - φ))) := by
    have heq : (fun ε : ℝ => reg (path ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => filledGreenLogRegularPartOnCircle (filledDoublingC d) d a
          (s + ε) s (θ - φ)) := by
      filter_upwards [hmax] with ε hε
      simp [reg, path, a, s, φ, hε]
    exact (tendsto_congr' heq).mp hregLimit
  have hsingAt :=
    filledGreenLogSingularOnCircle_continuousAt_height_of_angle_ne (s := s) hθ
  have hcoord : ContinuousAt (fun ε : ℝ => s + ε) 0 := by fun_prop
  have hsingular : Tendsto
      (fun ε : ℝ => filledGreenLogSingularOnCircle (s + ε) s (θ - φ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (filledGreenLogSingularOnCircle s s (θ - φ))) := by
    have hsingAt' : ContinuousAt
        (fun t : ℝ => filledGreenLogSingularOnCircle t s (θ - φ)) (s + 0) := by
      simpa using hsingAt
    simpa [Function.comp_def] using (ContinuousAt.comp (f := fun ε : ℝ => s + ε)
      (g := fun t : ℝ => filledGreenLogSingularOnCircle t s (θ - φ))
      (x := 0) hsingAt' hcoord).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  have hfieldAt := P.poleField_continuousAt_off_source d hd₀ hd j s θ hsa (by
    intro h
    exact hθ (congrArg Prod.snd h))
  have hfield : Tendsto (fun ε : ℝ => P.poleField d j (s + ε) θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (P.poleField d j s θ)) := by
    have hcoord' : ContinuousAt (fun ε : ℝ => (s + ε, θ)) 0 := by fun_prop
    have hfieldAt' : ContinuousAt
        (fun p : ℝ × AddCircle (2 * Real.pi) => P.poleField d j p.1 p.2)
        (s + 0, θ) := by simpa using hfieldAt
    simpa [Function.comp_def] using (ContinuousAt.comp (f := fun ε : ℝ => (s + ε, θ))
      (g := fun p : ℝ × AddCircle (2 * Real.pi) => P.poleField d j p.1 p.2)
      (x := 0) hfieldAt' hcoord').tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  have heq : (fun ε : ℝ => P.poleField d j (s + ε) θ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => filledGreenLogSingularOnCircle (s + ε) s (θ - φ) +
        filledGreenLogRegularPartOnCircle (filledDoublingC d) d a
          (s + ε) s (θ - φ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := by simpa using hε
    have ht : a ≤ s + ε := le_trans hsa.le (le_add_of_nonneg_right hε'.le)
    have hts : s + ε ≠ s := by linarith
    have hdecomp := articleDoublingFullPoleField_eq_log_singular_add_regularPart
      P j θ hd₀ hc hc1 hd ht hsa.le hts
    simpa [a, s, φ] using hdecomp
  have hsum := hsingular.add hregular
  have hsum' : Tendsto
      (fun ε : ℝ => filledGreenLogSingularOnCircle (s + ε) s (θ - φ) +
        filledGreenLogRegularPartOnCircle (filledDoublingC d) d a
          (s + ε) s (θ - φ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (filledGreenLogSingularOnCircle s s (θ - φ) +
        filledGreenLogRegularPartOnCircle (filledDoublingC d) d a s s (θ - φ))) := by
    simpa using hsum
  have hfield' := (tendsto_congr' heq).mp hfield
  exact tendsto_nhds_unique hfield' hsum'

/-- The full-pole field has the same logarithmic decomposition at every point
off the source, including equal-height points with a different angle. -/
theorem articleDoublingFullPoleField_eq_log_singular_add_regularPart_off_source
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    {d t : ℝ} (j : Fin γ) (θ : AddCircle (2 * Real.pi))
    (hd₀ : 0 < d)
    (hc : 1 / 2 ≤ filledDoublingC d) (hc1 : filledDoublingC d ≤ 1)
    (hd : d ≤ 1 / 2)
    (ht : filledDoublingA d ≤ t)
    (hs : filledDoublingA d < articleDoublingFullCentreHeight P.centres d j)
    (hoff : (t, θ) ≠ (articleDoublingFullCentreHeight P.centres d j,
      P.angles.angle d j)) :
    P.poleField d j t θ =
      filledGreenLogSingularOnCircle t
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) +
      filledGreenLogRegularPartOnCircle (filledDoublingC d) d
        (filledDoublingA d) t
        (articleDoublingFullCentreHeight P.centres d j)
        (θ - P.angles.angle d j) := by
  by_cases hts : t = articleDoublingFullCentreHeight P.centres d j
  · subst t
    have hθ : θ ≠ P.angles.angle d j := by
      intro heq
      exact hoff (Prod.ext rfl heq)
    exact articleDoublingFullPoleField_eq_log_singular_add_regularPart_same_height
      P j θ hd₀ hc hc1 hd hs hθ
  · exact articleDoublingFullPoleField_eq_log_singular_add_regularPart
      P j θ hd₀ hc hc1 hd ht hs.le hts


/-- Full-centre decomposition for distinct angular centres, with no restriction
on whether their longitudinal coordinates agree. -/
theorem articleDoublingFullPoleField_eq_log_singular_add_regularPart_full_centres
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    {d : ℝ} (i j : Fin γ) (hd₀ : 0 < d)
    (hc : 1 / 2 ≤ filledDoublingC d) (hc1 : filledDoublingC d ≤ 1)
    (hd : d ≤ 1 / 2)
    (hti : filledDoublingA d < articleDoublingFullCentreHeight P.centres d i)
    (htj : filledDoublingA d < articleDoublingFullCentreHeight P.centres d j)
    (hangle : P.angles.angle d i ≠ P.angles.angle d j) :
    P.poleField d j (articleDoublingFullCentreHeight P.centres d i)
        (P.angles.angle d i) =
      filledGreenLogSingularOnCircle
        (articleDoublingFullCentreHeight P.centres d i)
        (articleDoublingFullCentreHeight P.centres d j)
        (P.angles.angle d i - P.angles.angle d j) +
      filledGreenLogRegularPartOnCircle (filledDoublingC d) d
        (filledDoublingA d)
        (articleDoublingFullCentreHeight P.centres d i)
        (articleDoublingFullCentreHeight P.centres d j)
        (P.angles.angle d i - P.angles.angle d j) := by
  by_cases hheight : articleDoublingFullCentreHeight P.centres d i =
      articleDoublingFullCentreHeight P.centres d j
  · rw [hheight]
    exact articleDoublingFullPoleField_eq_log_singular_add_regularPart_same_height
      P j (P.angles.angle d i) hd₀ hc hc1 hd htj hangle
  · exact articleDoublingFullPoleField_eq_log_singular_add_regularPart
      P j (P.angles.angle d i) hd₀ hc hc1 hd hti.le htj.le hheight


/-- The radial coefficient extracted from the actual pole is the formula-level
physical coefficient used by the full/full Green-matrix calculation. -/
theorem articleDoublingFullPoleDiagonalRegularCoefficient_eq_candidate
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (d : ℝ) (j : Fin γ) :
    articleDoublingFullPoleDiagonalRegularCoefficient P d j =
      articleDoublingFullFullRegularConstant P.centres P.angles d j j := by
  simpa [articleDoublingFullPoleDiagonalRegularCoefficient] using
    articleDoublingFullFullPhysicalCoefficient_eq_candidate
      P.centres P.angles d j j

/-- The actual full-pole diagonal regular coefficient has the `2 c_*`
scaled limit from the full/full block of `prop:matrixdouble`. -/
theorem articleDoublingFullPoleDiagonalRegularCoefficient_tendsto
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (j : Fin γ) :
    Tendsto (fun d : ℝ => d * articleDoublingFullPoleDiagonalRegularCoefficient P d j)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
  have h := articleDoublingFullFullRegularConstant_tendsto P.centres P.angles j j
  have heq : (fun d : ℝ => d * articleDoublingFullPoleDiagonalRegularCoefficient P d j) =
      fun d => d * articleDoublingFullFullRegularConstant P.centres P.angles d j j := by
    funext d
    rw [articleDoublingFullPoleDiagonalRegularCoefficient_eq_candidate]
  exact heq ▸ h

/-- The actual off-diagonal full-pole field values at the other full centres
have the same `2 c_*` scaled limit as the formula-level regular matrix. The
logarithmic singularity is uniformly bounded by angular separation, even on
the subsequence where the two centres have equal heights. -/
theorem articleDoublingFullPoleField_off_diagonal_tendsto
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (i j : Fin γ) (hij : i ≠ j) :
    Tendsto
      (fun d : ℝ => d * P.poleField d j
        (articleDoublingFullCentreHeight P.centres d i) (P.angles.angle d i))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
  let ti : ℝ → ℝ := fun d => articleDoublingFullCentreHeight P.centres d i
  let tj : ℝ → ℝ := fun d => articleDoublingFullCentreHeight P.centres d j
  let θ : ℝ → AddCircle (2 * Real.pi) := fun d => P.angles.angle d i
  let φ : ℝ → AddCircle (2 * Real.pi) := fun d => P.angles.angle d j
  let sing : ℝ → ℝ := fun d =>
    filledGreenLogSingularOnCircle (ti d) (tj d) (θ d - φ d)
  let regular : ℝ → ℝ := fun d =>
    filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d)
      (ti d) (tj d) (θ d - φ d)
  have hregularCandidate := articleDoublingFullFullRegularConstant_tendsto
    P.centres P.angles i j
  have hregularEq : (fun d : ℝ => d * regular d) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => d * articleDoublingFullFullRegularConstant P.centres P.angles d i j) := by
    filter_upwards [] with d
    simp [regular, ti, tj, θ, φ, articleDoublingFullFullRegularConstant, hij]
  have hregular : Tendsto (fun d : ℝ => d * regular d)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) :=
    (tendsto_congr' hregularEq).mpr hregularCandidate
  obtain ⟨δ, hδ, hseparation⟩ :=
    exact_doubling_full_centres_eventually_uniformly_angle_separated P.angles
  have hangle : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      δ ≤ dist (P.angles.angle d i) (P.angles.angle d j) := by
    filter_upwards [hseparation] with d hsep
    exact hsep i j hij
  have hlocal := exact_doubling_centres_eventually_unit_bounded P.centres
  have hheightGap : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), |ti d - tj d| ≤ 2 := by
    filter_upwards [hlocal] with d hshifts
    have hi := hshifts i
    have hj := hshifts j
    have hdiff : |P.centres.shift d i - P.centres.shift d j| ≤
        |P.centres.shift d i| + |P.centres.shift d j| := abs_sub _ _
    have hgap : |P.centres.shift d i - P.centres.shift d j| ≤ 2 := by
      rw [abs_le] at hi hj
      rw [abs_le]
      constructor <;> linarith [hdiff]
    simpa [ti, tj, articleDoublingFullCentreHeight] using hgap
  let B := max |Real.log δ| |Real.log (max 2 Real.pi)|
  let K₁ := Real.log (Real.exp Real.pi + Real.pi) + Real.pi / 2 + Real.log 2
  let K₂ := -Real.log (1 - Real.exp (-Real.pi)) + Real.log 2
  let C := B + |K₁| + |K₂|
  have hC : 0 ≤ C := by dsimp [C, B, K₁, K₂]; positivity
  have hsingBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), |sing d| ≤ C := by
    filter_upwards [hangle, hheightGap] with d hθ hheight
    have hpoint := abs_filledGreenLogSingularOnCircle_le_of_angular_gap
      (θ d) (φ d) hδ hθ hheight
    simpa [sing, ti, tj, θ, φ, C, B, K₁, K₂] using hpoint
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hupper : Tendsto (fun d : ℝ => d * C)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using hid.mul_const C
  have hlower : Tendsto (fun d : ℝ => -(d * C))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, neg_zero, neg_one_mul] using hupper.const_mul (-1)
  have hsingScaled : Tendsto (fun d : ℝ => d * sing d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [self_mem_nhdsWithin, hsingBound] with d hd hbound
      have hdpos : 0 ≤ d := le_of_lt (by simpa using hd)
      calc
        -(d * C) = d * (-C) := by ring
        _ ≤ d * sing d := mul_le_mul_of_nonneg_left (abs_le.mp hbound).1 hdpos
    · filter_upwards [self_mem_nhdsWithin, hsingBound] with d hd hbound
      have hdpos : 0 ≤ d := le_of_lt (by simpa using hd)
      exact mul_le_mul_of_nonneg_left (abs_le.mp hbound).2 hdpos
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  have hstrict : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      filledDoublingA d < ti d ∧ filledDoublingA d < tj d := by
    filter_upwards [hlocal, hsmall, self_mem_nhdsWithin] with d hshifts hdhalf hd0
    have hdpos : 0 < d := by simpa using hd0
    have hi := filled_doubling_full_centre_height_lower_of_local_shift
      hdpos hdhalf (abs_le.mp (hshifts i)).1
    have hj := filled_doubling_full_centre_height_lower_of_local_shift
      hdpos hdhalf (abs_le.mp (hshifts j)).1
    constructor <;> dsimp [ti, tj, articleDoublingFullCentreHeight] <;> linarith
  have hdecomp : (fun d : ℝ => d * P.poleField d j (ti d) (θ d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => d * sing d + d * regular d) := by
    filter_upwards [hsmall, hstrict, hangle, self_mem_nhdsWithin]
      with d hdhalf hheight hsep hd0
    have hdpos : 0 < d := by simpa using hd0
    have hangleNe : θ d ≠ φ d := by
      intro heq
      have hsep' : δ ≤ dist (θ d) (φ d) := by simpa [θ, φ] using hsep
      have hzero : δ ≤ 0 := by simpa [heq, dist_self] using hsep'
      exact (not_le_of_gt hδ) hzero
    have hc : 1 / 2 ≤ filledDoublingC d := filledDoublingC_lower hdhalf
    have hc1 : filledDoublingC d ≤ 1 :=
      (filledDoublingC_upper hdpos.le).trans (by norm_num)
    have hfield := articleDoublingFullPoleField_eq_log_singular_add_regularPart_full_centres
      P i j hdpos hc hc1 hdhalf hheight.1 hheight.2 hangleNe
    have hmul := congrArg (fun x : ℝ => d * x) hfield
    simpa [sing, regular, ti, tj, θ, φ, mul_add] using hmul
  have hsum := hsingScaled.add hregular
  have hsum' : Tendsto (fun d : ℝ => d * sing d + d * regular d)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
    simpa only [zero_add] using hsum
  simpa [ti, θ] using (tendsto_congr' hdecomp).mpr hsum'


/-- Full centres eventually lie beyond the article conjugation collar, with
the exact twelve-unit threshold used by the radial `Ω_C` normalization. -/
theorem eventually_articleDoublingFullCentreHeight_ge_A_add_twelve
    {γ : ℕ}
    (data : Interface.ExactDoublingCentreOffsets (Fin γ)) (i : Fin γ) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      filledDoublingA d + 12 ≤ articleDoublingFullCentreHeight data d i := by
  have hlogInv : Tendsto (fun d : ℝ => Real.log (1 / d))
      (𝓝[>] (0 : ℝ)) atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact h.congr' (by filter_upwards [] with d; simp [one_div])
  have hlogLarge : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      2 ≤ Real.log (1 / d) := hlogInv.eventually_ge_atTop 2
  have hshift := tendsto_articleDoublingFullCentreShift_zero data i
  have hinterval : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hshiftLower : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), -1 ≤ data.shift d i := by
    filter_upwards [hshift.eventually hinterval]
      with d hd
    exact le_of_lt hd.1
  filter_upwards [hlogLarge, hshiftLower] with d hdlog hdshift
  unfold articleDoublingFullCentreHeight filledDoublingT
  have hlarge : 12 ≤ 10 * Real.log (1 / d) + data.shift d i := by
    linarith
  linarith

/-- A full pole evaluated at a boundary centre has the `1` half/full entry
of the positive-genus rank-one matrix. The zero Fourier mode gives the limit;
the first and higher modes have a uniform bound once the full centre is beyond
the twelve-unit collar. -/
theorem articleDoublingFullPoleField_at_boundary_receiver_tendsto
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (j : Fin γ) (receiverAngle : ℝ → AddCircle (2 * Real.pi)) :
    Tendsto
      (fun d : ℝ => d * P.poleField d j (filledDoublingA d) (receiverAngle d))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let s : ℝ → ℝ := fun d => articleDoublingFullCentreHeight P.centres d j
  let tail : ℝ → ℝ := fun d => ∑' n : ℕ,
    filledHigherGreen ((n + 2 : ℕ) : ℝ) (filledDoublingC d) d
      (filledDoublingA d) (filledDoublingA d) (s d) *
        Holder.circleCosine (2 * Real.pi) (n + 2)
          (receiverAngle d - P.angles.angle d j)
  let remainder : ℝ → ℝ := fun d =>
    2 * (filledFirstGreen (filledDoublingC d) (filledDoublingA d)
        (filledDoublingA d) (s d) *
      Holder.circleCosine (2 * Real.pi) 1
        (receiverAngle d - P.angles.angle d j)) + 2 * tail d
  let Ctail : ℝ :=
    (∑' n : ℕ, 14 / ((n + 2 : ℕ) : ℝ) ^ 2) + Real.log 2 + 1
  let C : ℝ := 14 + 2 * Ctail
  have hCtail : 0 ≤ Ctail := by
    dsimp [Ctail]
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hheight : Tendsto s (𝓝[>] (0 : ℝ)) atTop := by
    simpa [s] using tendsto_articleDoublingFullCentreHeight_atTop P.centres j
  have hzeroField : Tendsto (fun d : ℝ => Neck.zeroField (s d))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    Neck.tendsto_zeroField_atTop.comp hheight
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  have hfar := eventually_articleDoublingFullCentreHeight_ge_A_add_twelve
    P.centres j
  have hzeroEq : (fun d : ℝ => d * filledZeroGreen
      (filledDoublingC d) d (filledDoublingA d) (filledDoublingA d) (s d)) =ᶠ[
        𝓝[>] (0 : ℝ)] (fun d => Neck.zeroField (s d)) := by
    filter_upwards [hsmall, hfar, self_mem_nhdsWithin] with d hd hsd hd0
    have hdpos : 0 < d := by simpa using hd0
    have hAs : filledDoublingA d ≤ s d := by linarith
    have hrad : filledRadialField (filledDoublingC d) d
        (filledDoublingA d) (filledDoublingA d) = 1 := by
      unfold filledRadialField
      have htanh : Real.tanh (filledDoublingA d) = filledDoublingC d := by
        simpa only [Neck.zeroField] using zeroField_filledDoublingA hdpos.le hd
      rw [htanh]
      have hcrit : d = 1 - 2 * (filledDoublingC d) ^ 2 :=
        filledDoubling_critical_relation hd
      simp only [sub_self, mul_zero, sub_zero]
      nlinarith [hcrit]
    rw [filledZeroGreen_eq_left hAs (filledDoublingC d) d (filledDoublingA d)]
    unfold filledZeroGreenLeft
    rw [hrad]
    field_simp [hdpos.ne']
  have hzero : Tendsto (fun d : ℝ => d * filledZeroGreen
      (filledDoublingC d) d (filledDoublingA d) (filledDoublingA d) (s d))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (tendsto_congr' hzeroEq).mpr hzeroField
  have hremBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), |remainder d| ≤ C := by
    filter_upwards [hsmall, hfar, self_mem_nhdsWithin] with d hd hsd hd0
    have hdpos : 0 < d := by simpa using hd0
    have hAs : filledDoublingA d ≤ s d := by linarith
    have hgap : 1 ≤ |filledDoublingA d - s d| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hAs)]
      linarith
    have hfirst := abs_filledFirstGreen_bound
      (filledDoublingC_lower hd) (filledDoublingA_nonneg hd)
      (zeroField_filledDoublingA hdpos.le hd) le_rfl hAs
    have hcos := Holder.abs_circleCosine_le_one (2 * Real.pi) 1
      (receiverAngle d - P.angles.angle d j)
    have hfirstBound : |filledFirstGreen (filledDoublingC d) (filledDoublingA d)
        (filledDoublingA d) (s d) * Holder.circleCosine (2 * Real.pi) 1
          (receiverAngle d - P.angles.angle d j)| ≤ 7 := by
      rw [abs_mul]
      have hexp : Real.exp (-|filledDoublingA d - s d|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := abs_nonneg (filledDoublingA d - s d); linarith)
      calc
        _ ≤ (7 * Real.exp (-|filledDoublingA d - s d|)) * 1 :=
          mul_le_mul hfirst hcos (abs_nonneg _) (by positivity)
        _ ≤ 7 := by nlinarith
    obtain ⟨ψ, hψ, hangle⟩ :=
      exists_short_circle_difference_representative (receiverAngle d)
        (P.angles.angle d j)
    have hmode (n : ℕ) :
        Holder.circleCosine (2 * Real.pi) (n + 2)
            (receiverAngle d - P.angles.angle d j) =
          Real.cos (((n + 2 : ℕ) : ℝ) * ψ) := by
      rw [← hangle]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        circleCosine_nat_real (n + 2) ψ
    have htailBound : |tail d| ≤ Ctail := by
      dsimp [tail, Ctail]
      simp_rw [hmode]
      exact abs_tsum_filledHigherGreen_far_bound
        (filledDoublingC_lower hd)
        ((filledDoublingC_upper hdpos.le).trans (by norm_num)) hd
        le_rfl hAs hgap ψ
    change abs (2 * (filledFirstGreen (filledDoublingC d) (filledDoublingA d)
        (filledDoublingA d) (s d) *
      Holder.circleCosine (2 * Real.pi) 1
        (receiverAngle d - P.angles.angle d j)) + 2 * tail d) ≤ C
    calc
      abs (2 * (filledFirstGreen (filledDoublingC d) (filledDoublingA d)
            (filledDoublingA d) (s d) *
          Holder.circleCosine (2 * Real.pi) 1
            (receiverAngle d - P.angles.angle d j)) + 2 * tail d)
        ≤ abs (2 * (filledFirstGreen (filledDoublingC d) (filledDoublingA d)
            (filledDoublingA d) (s d) *
          Holder.circleCosine (2 * Real.pi) 1
            (receiverAngle d - P.angles.angle d j))) + abs (2 * tail d) := abs_add_le _ _
      _ = 2 * abs (filledFirstGreen (filledDoublingC d) (filledDoublingA d)
            (filledDoublingA d) (s d) *
          Holder.circleCosine (2 * Real.pi) 1
            (receiverAngle d - P.angles.angle d j)) + 2 * abs (tail d) := by
          simp [abs_mul]
      _ ≤ 2 * 7 + 2 * Ctail := add_le_add
          (mul_le_mul_of_nonneg_left hfirstBound (by norm_num))
          (mul_le_mul_of_nonneg_left htailBound (by norm_num))
      _ = C := by dsimp [C]; norm_num
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hupper : Tendsto (fun d : ℝ => d * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_mul, mul_zero] using hid.mul_const C
  have hlower : Tendsto (fun d : ℝ => -(d * C)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, neg_zero] using hupper.neg
  have hremScaled : Tendsto (fun d : ℝ => d * remainder d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [self_mem_nhdsWithin, hremBound] with d hd hbound
      have hdpos : 0 < d := by simpa using hd
      calc
        -(d * C) = d * (-C) := by ring
        _ ≤ d * remainder d :=
          mul_le_mul_of_nonneg_left (abs_le.mp hbound).1 hdpos.le
    · filter_upwards [self_mem_nhdsWithin, hremBound] with d hd hbound
      have hdpos : 0 < d := by simpa using hd
      exact mul_le_mul_of_nonneg_left (abs_le.mp hbound).2 hdpos.le
  have hdecomp : (fun d : ℝ => d * P.poleField d j
      (filledDoublingA d) (receiverAngle d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d => d * filledZeroGreen (filledDoublingC d) d
        (filledDoublingA d) (filledDoublingA d) (s d) + d * remainder d) := by
    filter_upwards [hsmall, hfar, self_mem_nhdsWithin] with d hd hsd hd0
    have hdpos : 0 < d := by simpa using hd0
    have hformula := P.poleField_eq_formula d hdpos hd j
      (filledDoublingA d) (receiverAngle d) le_rfl (by
        intro h
        change _ ≤ articleDoublingFullCentreHeight P.centres d j at hsd
        linarith)
    have hdecomp : articleFullBoundedPoleField (filledDoublingC d) d
        (filledDoublingA d) (filledDoublingA d) (s d)
        (receiverAngle d) (P.angles.angle d j) =
        filledZeroGreen (filledDoublingC d) d (filledDoublingA d)
          (filledDoublingA d) (s d) + remainder d := by
      rw [articleFullBoundedPoleField_eq_two_pi_filledFullGreenKernel]
      unfold filledFullGreenKernel
      field_simp [Real.pi_ne_zero]
      dsimp [remainder, tail]
      ring_nf
    rw [hformula, hdecomp]
    ring
  have hsum := hzero.add hremScaled
  have hsum' : Tendsto
      (fun d : ℝ => d * filledZeroGreen (filledDoublingC d) d
        (filledDoublingA d) (filledDoublingA d) (s d) + d * remainder d)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [add_zero] using hsum
  exact (tendsto_congr' hdecomp).mpr hsum'

/-- The actual §4 full-pole field, sampled at the exact finite half-centres,
with half-centres as rows and full poles as columns. -/
noncomputable def articleDoublingHalfFullPoleFieldMatrix
    {γ b : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (H : Interface.ExactDoublingHalfCentreAngles b) (d : ℝ) :
    Matrix (Fin b) (Fin γ) ℝ := fun i j =>
      P.poleField d j (filledDoublingA d) (H.angle d i)

/-- Every half/full entry of the actual full-pole field has the `1` scaling
limit in `prop:matrixdouble`. This is the raw field block at the article's
boundary receiver height; it does not identify the separately normalized
monopole matrix. -/
theorem articleDoublingHalfFullPoleFieldMatrix_entry_tendsto
    {γ b : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (H : Interface.ExactDoublingHalfCentreAngles b) (i : Fin b) (j : Fin γ) :
    Tendsto (fun d : ℝ => d * articleDoublingHalfFullPoleFieldMatrix P H d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa [articleDoublingHalfFullPoleFieldMatrix] using
    articleDoublingFullPoleField_at_boundary_receiver_tendsto P j
      (fun d => H.angle d i)


/-- The `Ω_C`-conjugated bounded full pole. Its input is the exact shifted
Fourier field `I_p + w(t_j) Υ/d`; multiplication by the article's actual
radial `Ω_C` gives the §7 conjugated field. -/
noncomputable def articleDoublingOmegaConjugatedFullPoleField
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (d : ℝ) (j : Fin γ) (t : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  filledDoublingArticleOmega d (t, 0) * P.poleField d j t θ


/-- The finite full/full block of the conjugated, end-normalized full pole
fields. Diagonal entries use their physical regular coefficients; off-diagonal
entries evaluate the actual conjugated field at the receiving centre. -/
noncomputable def articleDoublingOmegaConjugatedFullPoleRegularMatrix
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ) (d : ℝ) :
    Matrix (Fin γ) (Fin γ) ℝ := fun i j =>
      if i = j then articleDoublingFullPoleDiagonalRegularCoefficient P d i
      else articleDoublingOmegaConjugatedFullPoleField P d j
        (articleDoublingFullCentreHeight P.centres d i) (P.angles.angle d i)

/-- The conjugated full/full regular-value block has the same rank-one scaling
limit, because the exact article weight is one at every receiving full centre
for all sufficiently small `d`. -/
theorem articleDoublingOmegaConjugatedFullPoleRegularMatrix_entry_tendsto
    {γ : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ) (i j : Fin γ) :
    Tendsto
      (fun d : ℝ => d * articleDoublingOmegaConjugatedFullPoleRegularMatrix P d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * doublingModelCStar)) := by
  by_cases hij : i = j
  · have hval (d : ℝ) : articleDoublingOmegaConjugatedFullPoleRegularMatrix P d i j =
        articleDoublingFullPoleDiagonalRegularCoefficient P d i := by
      simp [articleDoublingOmegaConjugatedFullPoleRegularMatrix, hij]
    have heq :
        (fun d : ℝ => d * articleDoublingOmegaConjugatedFullPoleRegularMatrix P d i j) =
        (fun d => d * articleDoublingFullPoleDiagonalRegularCoefficient P d i) := by
      funext d
      rw [hval d]
    rw [heq]
    exact articleDoublingFullPoleDiagonalRegularCoefficient_tendsto P i
  · have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
      have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
        eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
    have hfar := eventually_articleDoublingFullCentreHeight_ge_A_add_twelve P.centres i
    have hOmega : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
        filledDoublingArticleOmega d
          (articleDoublingFullCentreHeight P.centres d i, 0) = 1 := by
      filter_upwards [hsmall, hfar, self_mem_nhdsWithin] with d hdsmall hfar hd
      have hd₀ : 0 ≤ d := le_of_lt (by simpa using hd)
      exact filledDoublingArticleOmega_far_height hd₀ hdsmall hfar 0
    have heq :
        (fun d : ℝ => d * articleDoublingOmegaConjugatedFullPoleRegularMatrix P d i j) =ᶠ[
          𝓝[>] (0 : ℝ)]
        (fun d => d * P.poleField d j
          (articleDoublingFullCentreHeight P.centres d i) (P.angles.angle d i)) := by
      filter_upwards [hOmega] with d hΩ
      simp [articleDoublingOmegaConjugatedFullPoleRegularMatrix, hij,
        articleDoublingOmegaConjugatedFullPoleField, hΩ]
    exact (tendsto_congr' heq).mpr
      (articleDoublingFullPoleField_off_diagonal_tendsto P i j hij)


end Steklov.Realization.Analytic
