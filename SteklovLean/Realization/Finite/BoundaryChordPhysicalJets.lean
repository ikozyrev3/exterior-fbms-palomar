module

public import SteklovLean.Realization.Finite.BoundaryChordUniformHolder
public import SteklovLean.Realization.Finite.BoundaryChordUniformParameter
public import SteklovLean.Realization.Finite.BoundaryPoleProjectedPhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- All native jets of the genuine centered annulus chord logarithm have
quadratic scaling, including the boundary rays. -/
theorem nativeChordLogRemainder_jets {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    NativeQuadraticJets (nativeChordLogRemainder c t θ) ∧
    NativePuncturedSmooth (nativeChordLogRemainder c t θ) := by
  have hlocal (n : ℕ) : ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧
      ∀ q : ℝ × ℝ, 0 < ‖q‖ → ‖q‖ ≤ δ →
        ContDiffAt ℝ ∞ (nativeChordLogRemainder c t θ) q ∧
        ∀ j ≤ n, ‖q‖^j*‖iteratedFDeriv ℝ j (nativeChordLogRemainder c t θ) q‖ ≤ B*‖q‖^2 := by
    obtain ⟨δ₀,B,hδ₀,hB,hbound⟩ := chordNativeLogCorrection_uniform_spatial_jets_quadratic n
    obtain ⟨δ₁,hδ₁,hpos⟩ := scaledChordFactorParameter_uniform_positive
    let δ := min δ₀ δ₁
    refine ⟨δ,B,lt_min hδ₀ hδ₁,hB,?_⟩
    intro q hq hqδ
    let r : ℝ := ‖q‖
    let x : ℝ × ℝ := r⁻¹ • q
    have hr : 0 < r := hq
    have hscale : r • x = q := by simp [x,smul_smul,hr.ne']
    have hx : ‖x‖ = 1 := by simp [x,norm_smul,r,hr.ne']
    have hxne : x ≠ 0 := by intro h; simp [h] at hx
    have hr₀ : r ≤ δ₀ := hqδ.trans (min_le_left _ _)
    have hr₁ : |r| ≤ δ₁ := by rw [abs_of_pos hr]; exact hqδ.trans (min_le_right _ _)
    have hu : Real.tanh t ∈ Icc (-1) 1 := abs_le.mp (Real.abs_tanh_lt_one t).le
    have hp : 0 < scaledChordNativeSquaredFactor t r x := by
      have hh := hpos (Real.tanh t) hu r hr₁ x (by rw [hx]; norm_num) (by rw [hx]; norm_num)
      rw [scaledChordFactorParameter_exact] at hh
      linarith
    have hparam := (scaledChordNativeSquaredFactor_contDiffAt t r x hxne).continuousAt
    have hepos : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 < scaledChordNativeSquaredFactor t r y := by
      have hh := hparam.comp (continuousAt_const.prodMk continuousAt_id)
      exact hh.eventually (isOpen_Ioi.mem_nhds hp)
    let G : ℝ × ℝ → ℝ := fun y => scaledChordNativeLogCorrection t r y
    have hG : ContDiffAt ℝ ∞ G x := by
      have hh := scaledChordNativeLogCorrection_analyticAt t r x hxne hp
      have hm : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (r,y)) x := by fun_prop
      simpa [G,Function.comp_def] using (hh.contDiffAt (n := ∞)).comp x hm
    have hEq : (fun y => G y) =ᶠ[𝓝 x] (fun y => nativeChordLogRemainder c t θ (r • y)) := by
      filter_upwards [eventually_ne_nhds hxne,hepos] with y hy hp'
      have hh := scaledChordNativeLogCorrection_exact hc hc1 t θ r y hr hy hp'
      simpa [G,nativeChordLogRemainder,Prod.smul_fst,smul_eq_mul,mul_assoc] using hh.symm
    have hF : ContDiffAt ℝ ∞ (nativeChordLogRemainder c t θ) q := by
      have hm : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => r⁻¹ • y) q := by fun_prop
      have hG' : ContDiffAt ℝ ∞ G (r⁻¹ • q) := by simpa [x] using hG
      have hc' : ContDiffAt ℝ ∞ (fun y => G (r⁻¹ • y)) q := by
        simpa [Function.comp_def] using hG'.comp q hm
      have hmap : Tendsto (fun y : ℝ × ℝ => r⁻¹ • y) (𝓝 q) (𝓝 x) := by
        simpa [x] using hm.continuousAt.tendsto
      have heq := hmap.eventually hEq
      have heq' : (fun y => G (r⁻¹ • y)) =ᶠ[𝓝 q] nativeChordLogRemainder c t θ := by
        filter_upwards [heq] with y hy
        simpa [smul_smul,hr.ne'] using hy
      exact hc'.congr_of_eventuallyEq heq'.symm
    refine ⟨hF,?_⟩
    intro j hj
    have hb := hbound t c θ r hc hc1 hr hr₀ x (by rw [hx]; norm_num) (by rw [hx]; norm_num) j hj
    have hb' : ‖iteratedFDeriv ℝ j (fun y => nativeChordLogRemainder c t θ (r • y)) x‖ ≤ B*r^2 := by
      simpa [nativeChordLogRemainder,Prod.smul_fst,smul_eq_mul,mul_assoc] using hb
    have hdil := ScaledHolder.norm_iteratedFDerivWithin_dilation (Set.univ : Set (ℝ × ℝ))
      uniqueDiffOn_univ (nativeChordLogRemainder c t θ) hr j (x := x) (Set.mem_univ _)
    simp only [preimage_univ,iteratedFDerivWithin_univ] at hdil
    rw [hdil,hscale] at hb'
    simpa [r] using hb'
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

/-- The actual chord logarithm correction survives the true physical inverse
on every sufficiently small closed half-annulus. -/
theorem nativeChordLogRemainder_fixedPhysical_closed_holder {c : ℝ}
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
      let P : ℂ → ℝ := fun z => nativeChordLogRemainder c t θ
        (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ C*r^2*(1+|Real.log r|) := by
  have h := nativeChordLogRemainder_jets (show 0 < c by linarith) hc1 t θ
  obtain ⟨C,hC,hjets⟩ := nativeQuadratic_physical_jets _ h.1 hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)) (k+1)
  have hs := nativeQuadratic_physical_halfAnnulus_contDiff _ h.2 hc hc1 θ g hg hg0
    (hgeom.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) (k+1)
  exact halfPlane_allJets_closed_holder k hC hα hα1 hjets hs

/-- The literal ambient chord and original tangent-projected radius have
the same logarithm up to a controlled quadratic-log correction on the actual
closed physical half-annuli. -/
theorem nativeChord_sub_projected_fixedPhysical_closed_holder {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ t : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z =>
      Real.log ‖annulusPosition c (t+(W z).1) (θ+(W z).2)-annulusPosition c t θ‖ -
        Real.log (annulusPhysicalPoleRadius c t θ (W z))) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let F : ℂ → ℝ := fun z => nativeChordLogRemainder c t θ (W z)
  let P : ℂ → ℝ := fun z => physicalRadiusNativeCorrection t (W z)
  have hF : PhysicalQuadraticLogHolder k α F :=
    nativeChordLogRemainder_fixedPhysical_closed_holder hc hc1 θ t g hg hg0 hgeom k hα hα1
  have hP : PhysicalQuadraticLogHolder k α P :=
    physicalRadiusNativeCorrection_fixedPhysical_closed_holder hc hc1 θ t g hg hg0 hgeom k hα hα1
  have hsum := physicalQuadraticLogHolder_add hF (physicalQuadraticLogHolder_neg hP)
  apply hsum.congr_punctured_closed_germ
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hbase : nativeBoundaryHorizontal c θ 0 = 0 := by
    have hh := (mem_of_mem_nhds hgeom).1
    simpa [hg0] using hh
  filter_upwards [hpair.eventually hgeom,
    hWlim.eventually (physicalRadiusNativeCorrection_eq_radius (show 0 < c by linarith) hc1 t θ)] with z hz hcorr hzside hzne
  have hwne : W z ≠ 0 := by
    intro hw
    have he := hz.1
    change nativeBoundaryHorizontal c θ (W z) = (z.re,z.im) at he
    rw [hw,hbase] at he
    have hre : z.re = 0 := by have := congrArg Prod.fst he; simpa using this.symm
    have him : z.im = 0 := by have := congrArg Prod.snd he; simpa using this.symm
    exact hzne (Complex.ext hre him)
  have he := hcorr hwne
  dsimp [F,P,nativeChordLogRemainder] at *
  linarith


end SteklovLean.Realization.Finite
