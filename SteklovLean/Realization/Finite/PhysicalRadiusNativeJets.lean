module

public import SteklovLean.Realization.Finite.BoundarySquarePhysicalClosedHolder
public import SteklovLean.Realization.Finite.BridgeScaledLogAllJets
public import SteklovLean.Realization.Finite.NativeQuadraticPhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The exact correction between projected and flat logarithmic radii. -/
def physicalRadiusNativeCorrection (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.log (1+physicalRadiusLogIncrement t q)/2-Real.tanh t/2*q.1

/-- All native jets of the literal radius correction have quadratic scaling. -/
theorem physicalRadiusNativeCorrection_jets (t : ℝ) :
    NativeQuadraticJets (physicalRadiusNativeCorrection t) ∧
    NativePuncturedSmooth (physicalRadiusNativeCorrection t) := by
  have hlocal (n : ℕ) : ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧
      ∀ q : ℝ × ℝ, 0 < ‖q‖ → ‖q‖ ≤ δ →
        ContDiffAt ℝ ∞ (physicalRadiusNativeCorrection t) q ∧
        ∀ j ≤ n, ‖q‖^j*‖iteratedFDeriv ℝ j (physicalRadiusNativeCorrection t) q‖ ≤ B*‖q‖^2 := by
    obtain ⟨δ₀,B,hδ₀,hB,hbound⟩ := scaledPhysicalLogParameter_spatial_jets_quadratic n
    obtain ⟨δ₁,C,hδ₁,hC,hsmooth⟩ := scaledPhysicalLogParameter_uniform_joint_jets n
    let δ := min δ₀ δ₁
    refine ⟨δ,B,lt_min hδ₀ hδ₁,hB,?_⟩
    intro q hq hqδ
    let r : ℝ := ‖q‖
    let x : ℝ × ℝ := r⁻¹ • q
    have hr : 0 < r := hq
    have hscale : r • x = q := by simp [x, smul_smul, hr.ne']
    have hx : ‖x‖ = 1 := by simp [x, norm_smul, r, hr.ne']
    have hxne : x ≠ 0 := by intro h; simp [h] at hx
    have hr₀ : |r| ≤ δ₀ := by rw [abs_of_pos hr]; exact hqδ.trans (min_le_left _ _)
    have hr₁ : |r| ≤ δ₁ := by rw [abs_of_pos hr]; exact hqδ.trans (min_le_right _ _)
    have hu : Real.tanh t ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
    let G : ℝ × ℝ → ℝ := fun y => scaledPhysicalLogParameter (Real.tanh t) r y
    have hG : ContDiffAt ℝ ∞ G x := by
      have h := (hsmooth (Real.tanh t) hu r hr₁ x (by rw [hx]; norm_num) (by rw [hx]; norm_num)).1
      have hm : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (Real.tanh t,r,y)) x := by fun_prop
      simpa [G,Function.comp_def] using h.comp x hm
    have he : (fun y => G (r⁻¹ • y)) =ᶠ[𝓝 q] physicalRadiusNativeCorrection t := by
      filter_upwards [eventually_ne_nhds (show q ≠ 0 from norm_pos_iff.mp hq)] with y hy
      have hyx : r⁻¹ • y ≠ 0 := by
        intro hh
        have := congrArg (fun z : ℝ × ℝ => r • z) hh
        simp [smul_smul,hr.ne'] at this
        exact hy this
      have hh := scaledPhysicalLogParameter_exact t r hr.ne' (r⁻¹ • y) hyx
      simpa [G,physicalRadiusNativeCorrection,smul_smul,hr.ne'] using hh
    have hF : ContDiffAt ℝ ∞ (physicalRadiusNativeCorrection t) q := by
      have hm : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => r⁻¹ • y) q := by fun_prop
      have hc : ContDiffAt ℝ ∞ (fun y => G (r⁻¹ • y)) q := by
        have hG' : ContDiffAt ℝ ∞ G (r⁻¹ • q) := by simpa [x] using hG
        simpa [Function.comp_def] using hG'.comp q hm
      exact hc.congr_of_eventuallyEq he.symm
    refine ⟨hF,?_⟩
    intro j hj
    have hEq : (fun y => G y) =ᶠ[𝓝 x] (fun y => physicalRadiusNativeCorrection t (r • y)) := by
      filter_upwards [eventually_ne_nhds hxne] with y hy
      simpa [G,physicalRadiusNativeCorrection] using scaledPhysicalLogParameter_exact t r hr.ne' y hy
    have hb := hbound t r hr₀ x (by rw [hx]; norm_num) (by rw [hx]; norm_num) j hj
    rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds] at hb
    have hdil := ScaledHolder.norm_iteratedFDerivWithin_dilation (Set.univ : Set (ℝ × ℝ))
      uniqueDiffOn_univ (physicalRadiusNativeCorrection t) hr j (x := x) (Set.mem_univ _)
    simp only [preimage_univ,iteratedFDerivWithin_univ] at hdil
    rw [hdil,hscale] at hb
    simpa [r,abs_of_pos hr] using hb
  constructor
  · intro n
    obtain ⟨δ,B,hδ,hB,h⟩ := hlocal n
    refine ⟨B,lt_of_lt_of_le zero_lt_one hB,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) hδ] with q hq hp
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (by intro he; simp [he] at hp)
    have hqδ : ‖q‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hq
    obtain ⟨hs,hj⟩ := h q hq0 hqδ
    refine ⟨hs.of_le (by simp),?_⟩
    intro j hj'
    have hh := hj j hj'
    have hn : 0 ≤ B*‖q‖^2*|Real.log ‖q‖| := by positivity
    nlinarith
  · intro n
    obtain ⟨δ,B,hδ,hB,h⟩ := hlocal n
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) hδ] with q hq hne hside
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hne
    have hqδ : ‖q‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hq
    exact ((h q hq0 hqδ).1.of_le (by simp)).contDiffWithinAt

/-- The same correction is controlled on the genuine closed physical
half-annulus, for any specified local inverse chart. -/
theorem physicalRadiusNativeCorrection_fixedPhysical_closed_holder {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ t : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      let P : ℂ → ℝ := fun z => physicalRadiusNativeCorrection t
        (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤
          C*r^2*(1+|Real.log r|) := by
  have h := physicalRadiusNativeCorrection_jets t
  obtain ⟨C,hC,hjets⟩ := nativeQuadratic_physical_jets _ h.1 hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)) (k+1)
  have hs := nativeQuadratic_physical_halfAnnulus_contDiff _ h.2 hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) (k+1)
  exact halfPlane_allJets_closed_holder k hC hα hα1 hjets hs

/-- Away from the pole the correction is exactly the geometric logarithmic
radius difference, including the normal linear term. -/
theorem physicalRadiusNativeCorrection_eq_radius {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 →
      physicalRadiusNativeCorrection t q =
        Real.log (annulusPhysicalPoleRadius c t θ q) -
        Real.log (physicalRadiusFlatDisplacement q) - Real.log (annulusRadius c t) -
        Real.tanh t / 2 * q.1 := by
  filter_upwards [annulusPhysicalPoleRadius_eventually_pos hc hc1 t θ] with q hq hne
  have he := annulusPhysicalPoleRadius_log_identity hc hc1 t θ hne (hq hne)
  dsimp [physicalRadiusNativeCorrection]
  linarith


end SteklovLean.Realization.Finite
