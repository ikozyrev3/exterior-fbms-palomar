module

public import SteklovLean.Realization.Finite.BoundaryCubicCenteredJets
public import SteklovLean.Realization.Finite.BoundaryPhysicalGradientL1
public import SteklovLean.Realization.Finite.ScaledHolderAnnulusMeanValue

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Every weighted jet of the actual centered cubic principal mode is
 controlled after composition with a smooth centered side-preserving map. -/
theorem boundaryCubicCenteredPrincipal_smoothComposition_jets
    (W : ℂ → ℝ × ℝ) (hW : ContDiffAt ℝ ∞ W 0) (hW0 : W 0 = 0)
    (hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < (W z).1) (n : ℕ) :
    let P : ℝ × ℝ → ℝ := boundaryCubicCenteredPrincipal
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n (P ∘ W) z ∧ ∀ j ≤ n,
        ‖W z‖^j*‖iteratedFDeriv ℝ j (P ∘ W) z‖ ≤
          C*‖W z‖^2*(1+|Real.log ‖W z‖|) := by
  dsimp only
  let P : ℝ × ℝ → ℝ := boundaryCubicCenteredPrincipal
  obtain ⟨A,hA,hP⟩ := boundaryCubicCenteredPrincipal_open_weighted_jets n
  obtain ⟨ε,B,hε,hB,hWjets⟩ := smoothGerm_finite_jets_bound W hW n
  let D := max B 1
  have hD : 1 ≤ D := le_max_right _ _
  let C : ℝ := (n.factorial:ℝ)*A*D^n
  have hC : 0 < C := by dsimp [C]; positivity
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hWlim.eventually hP,hside,Metric.ball_mem_nhds (0:ℂ) hε,
    hWlim.eventually (Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1))] with z hzP hzside hzW hzsmall hzpos
  have hqpos : 0 < (W z).1 := hzside hzpos
  have hs : 0 < ‖W z‖ := norm_pos_iff.mpr (by
    intro he
    have hh := congrArg Prod.fst he
    simp at hh
    linarith)
  have hs1 : ‖W z‖ ≤ 1 := (show ‖W z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hzsmall).le
  have hp := hzP hqpos
  have hw := hWjets z hzW
  have hWn : ContDiffAt ℝ n W z := hw.1.of_le (by exact_mod_cast Nat.le_succ n)
  refine ⟨hp.1.comp z hWn,?_⟩
  intro j hj
  let M : ℝ := A*‖W z‖^2*(1+|Real.log ‖W z‖|) / ‖W z‖^j
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i P (W z)‖ ≤ M := by
    have hpow : ‖W z‖^j ≤ ‖W z‖^i := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
      rw [hk,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hs.le _) (pow_le_one₀ hs.le hs1)
    have he := hp.2 i (hi.trans hj)
    apply (le_div_iff₀ (pow_pos hs j)).mpr
    calc
      ‖iteratedFDeriv ℝ i P (W z)‖ * ‖W z‖^j ≤
          ‖W z‖^i * ‖iteratedFDeriv ℝ i P (W z)‖ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ A*‖W z‖^2*(1+|Real.log ‖W z‖|) := he
  have hmap (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i W z‖ ≤ D^i := by
    exact (hw.2 i (by omega)).trans ((le_max_left B 1).trans (le_self_pow₀ hD (by omega)))
  have hh := norm_iteratedFDeriv_comp_finite_germs j
    (hWn.of_le (by exact_mod_cast hj)) (hp.1.of_le (by exact_mod_cast hj)) M D hg hmap
  have hfact : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hdpow : D^j ≤ D^n := pow_le_pow_right₀ hD hj
  have haux : (j.factorial:ℝ)*D^j ≤ (n.factorial:ℝ)*D^n :=
    mul_le_mul hfact hdpow (by positivity) (by positivity)
  calc
    _ ≤ ‖W z‖^j*((j.factorial:ℝ)*M*D^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _ = ((j.factorial:ℝ)*D^j)*(A*‖W z‖^2*(1+|Real.log ‖W z‖|)) := by
      dsimp [M]
      field_simp
    _ ≤ ((n.factorial:ℝ)*D^n)*(A*‖W z‖^2*(1+|Real.log ‖W z‖|)) :=
      mul_le_mul_of_nonneg_right haux (by positivity)
    _ = C*‖W z‖^2*(1+|Real.log ‖W z‖|) := by dsimp [C]; ring


/-- Weighted jets measured at the physical radius under two-sided comparison. -/
theorem boundaryCubicCenteredPrincipal_physicalRadius_jets
    (W : ℂ → ℝ × ℝ) (hW : ContDiffAt ℝ ∞ W 0) (hW0 : W 0 = 0)
    (hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < (W z).1)
    {B K : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hupper : ∀ᶠ z : ℂ in 𝓝 0, ‖W z‖ ≤ B*‖z‖)
    (hlower : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖W z‖) (n : ℕ) :
    let P : ℝ × ℝ → ℝ := boundaryCubicCenteredPrincipal
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n (P ∘ W) z ∧ ∀ j ≤ n,
        ‖z‖^j*‖iteratedFDeriv ℝ j (P ∘ W) z‖ ≤
          C*‖z‖^2*(1+|Real.log ‖z‖|) := by
  dsimp only
  obtain ⟨A,hA,hjets⟩ := boundaryCubicCenteredPrincipal_smoothComposition_jets W hW hW0 hside n
  let C := A*K^n*B^2*(1+|Real.log K|)
  have hC : 0 < C := by dsimp [C]; positivity
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hjets,hupper,hlower,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1),
    hWlim.eventually (Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1))] with z hzjets hzu hzl hzs hqsmall hzpos
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (by intro he; simp [he] at hzpos)
  have hq : 0 < ‖W z‖ := by nlinarith [norm_nonneg (W z)]
  have hz1 : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hzs).le
  have hq1 : ‖W z‖ ≤ 1 := (show ‖W z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hqsmall).le
  have hlogz : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz.le hz1
  have hlogq : Real.log ‖W z‖ ≤ 0 := Real.log_nonpos hq.le hq1
  have hratio : ‖z‖/K ≤ ‖W z‖ := (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hzl)
  have hlog := Real.log_le_log (by positivity : 0 < ‖z‖/K) hratio
  rw [Real.log_div hz.ne' (by positivity : K ≠ 0)] at hlog
  have hlogbound : 1+|Real.log ‖W z‖| ≤ (1+|Real.log K|)*(1+|Real.log ‖z‖|) := by
    rw [abs_of_nonpos hlogz,abs_of_nonpos hlogq]
    nlinarith [le_abs_self (Real.log K),mul_nonneg (abs_nonneg (Real.log K)) (neg_nonneg.mpr hlogz)]
  have hq2 : ‖W z‖^2 ≤ B^2*‖z‖^2 := by nlinarith [sq_nonneg (B*‖z‖-‖W z‖), mul_nonneg (by linarith : 0 ≤ B) (norm_nonneg z)]
  have hp := hzjets hzpos
  refine ⟨hp.1,?_⟩
  intro j hj
  have hpow : ‖z‖^j ≤ K^n*‖W z‖^j := by
    calc
      _ ≤ (K*‖W z‖)^j := pow_le_pow_left₀ hz.le hzl _
      _ = K^j*‖W z‖^j := mul_pow _ _ _
      _ ≤ K^n*‖W z‖^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hj) (pow_nonneg hq.le _)
  have hprod : ‖W z‖^2*(1+|Real.log ‖W z‖|) ≤
      (B^2*‖z‖^2)*((1+|Real.log K|)*(1+|Real.log ‖z‖|)) :=
    mul_le_mul hq2 hlogbound (by positivity) (by positivity)
  calc
    _ ≤ (K^n*‖W z‖^j)*‖iteratedFDeriv ℝ j _ z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ K^n*(A*‖W z‖^2*(1+|Real.log ‖W z‖|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp.2 j hj) (pow_nonneg (by linarith) _)
    _ ≤ K^n*(A*((B^2*‖z‖^2)*((1+|Real.log K|)*(1+|Real.log ‖z‖|)))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hA.le) (pow_nonneg (by linarith) _)
    _ = C*‖z‖^2*(1+|Real.log ‖z‖|) := by dsimp [C]; ring


/-- The actual spherical horizontal inverse transports the centered
 cubic principal mode's weighted jets to physical Euclidean radius. -/
theorem boundaryCubicCenteredPrincipal_physical_jets {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) (n : ℕ) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let P := fun z : ℂ => boundaryCubicCenteredPrincipal (W z)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n P z ∧ ∀ j ≤ n,
        ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ C*‖z‖^2*(1+|Real.log ‖z‖|) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < (W z).1 := by
    filter_upwards [hpair.eventually hgeom] with z hz hzpos
    exact hz.2.mpr hzpos
  obtain ⟨L,U,hU,hLip⟩ := (hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  let B : ℝ := (L:ℝ)+1
  have hB : 1 ≤ B := by dsimp [B]; linarith [NNReal.coe_nonneg L]
  have hupper : ∀ᶠ z : ℂ in 𝓝 0, ‖W z‖ ≤ B*‖z‖ := by
    filter_upwards [hU] with z hz
    have hh := hLip.dist_le_mul z hz 0 (mem_of_mem_nhds hU)
    have hh' : ‖W z‖ ≤ (L:ℝ)*‖z‖ := by simpa [dist_eq_norm,hW0] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg z))
  obtain ⟨K,hK,hKl⟩ := nativeBoundaryPhysicalInverse_radius_lower (show 0 < c by linarith) hc1 θ g
    (hg.of_le (by simp)) hg0 (hgeom.mono (fun _ hx => hx.1))
  let T : ℝ := 2*K+1
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hlower : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ T*‖W z‖ := by
    filter_upwards [hpair.eventually hKl] with z hz
    have hzpair : ‖z‖ ≤ 2*‖(z.re,z.im)‖ := by
      have h1 : |z.re| ≤ ‖(z.re,z.im)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (z.re,z.im)
      have h2 : |z.im| ≤ ‖(z.re,z.im)‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (z.re,z.im)
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hh : ‖(z.re,z.im)‖ ≤ K*‖W z‖ := hz
    dsimp [T]
    nlinarith [norm_nonneg (W z)]
  simpa [W,Function.comp_def] using
    boundaryCubicCenteredPrincipal_physicalRadius_jets W hW hW0 hside hB hT hupper hlower n


/-- The centered cubic principal mode retains genuine smoothness on the
 punctured closed native half-plane. -/
theorem boundaryCubicCenteredPrincipal_punctured_halfPlane_contDiffWithin (n : ℕ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ n boundaryCubicCenteredPrincipal {x : ℝ × ℝ | 0 ≤ x.1} q := by
  filter_upwards [boundaryDampedCosinePowerSeries_three_punctured_closed_contDiffWithin] with q hq hne hside
  have hh := (hq hne hside).of_le (show (n:ℕ∞ω) ≤ ∞ by simp)
  change ContDiffWithinAt ℝ n (fun p : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 p.1 p.2 -
    boundaryDampedCosinePowerSeries 3 0 0 + boundaryDampedSquareSeries 0 0*p.1) _ q
  exact (hh.sub contDiffWithinAt_const).add (contDiffWithinAt_const.mul contDiffWithinAt_fst)

/-- The actual centered cubic mode is smooth to every finite order on
 each small closed physical half-annulus. -/
theorem boundaryCubicCenteredPrincipal_physical_halfAnnulus_contDiff
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1)) (n : ℕ) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let P := fun z : ℂ => boundaryCubicCenteredPrincipal (W z)
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ContDiffOn ℝ n P (complexHalfAnnulus (r/2) (3*r)) := by
  dsimp only
  let F : ℝ × ℝ → ℝ := boundaryCubicCenteredPrincipal
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  obtain ⟨K,hK,hKl⟩ := nativeBoundaryPhysicalInverse_radius_lower (show 0 < c by linarith) hc1 θ g
    (hg.of_le (by simp)) hg0 (hgeom.mono (fun _ hx => hx.1))
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0,
      (W z ≠ 0 → 0 ≤ (W z).1 → ContDiffWithinAt ℝ n F H (W z)) ∧
      (∀ᶠ y : ℂ in 𝓝 z, 0 ≤ y.re → 0 ≤ (W y).1) ∧
      ‖(z.re,z.im)‖ ≤ K*‖W z‖ ∧ ContDiffAt ℝ n W z := by
    filter_upwards [hWlim.eventually (boundaryCubicCenteredPrincipal_punctured_halfPlane_contDiffWithin n),
      (hpair.eventually hgeom).eventually_nhds,hpair.eventually hKl,
      (hW.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz hgerm hk hw
    refine ⟨hz,?_,hk,hw⟩
    filter_upwards [hgerm] with y hy hypos
    exact hy.2.mpr hypos
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hlocal
  refine ⟨δ/3,by positivity,?_⟩
  intro r hr hrδ z hz
  have hzsmall : ‖z‖ < δ := by
    have hh := hz.1.2
    linarith
  have hloc := hδsub (by simpa [Metric.mem_ball,dist_zero_right] using hzsmall)
  have hqne : W z ≠ 0 := by
    intro he
    have hpair0 : ‖(z.re,z.im)‖ = 0 := by
      have hh := hloc.2.2.1
      rw [he,norm_zero,mul_zero] at hh
      exact le_antisymm hh (norm_nonneg _)
    have hh : (z.re,z.im) = (0:ℝ × ℝ) := norm_eq_zero.mp hpair0
    have hz0 : z = 0 := by
      apply Complex.ext
      · have := congrArg Prod.fst hh; simpa using this
      · have := congrArg Prod.snd hh; simpa using this
    have : 0 < ‖z‖ := (half_pos hr).trans_le hz.1.1
    simp [hz0] at this
  have hside : 0 ≤ (W z).1 := (mem_of_mem_nhds hloc.2.1) hz.2
  have hFw : ContDiffWithinAt ℝ n F H (W z) := hloc.1 hqne hside
  have hpre : W ⁻¹' H ∈ 𝓝[complexHalfAnnulus (r/2) (3*r)] z := by
    filter_upwards [hloc.2.1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyS
    exact hy hyS.2
  have hh := hFw.comp_of_preimage_mem_nhdsWithin z hloc.2.2.2.contDiffWithinAt hpre
  simpa [F,W,Function.comp_def] using hh


end SteklovLean.Realization.Finite
