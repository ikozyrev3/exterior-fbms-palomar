module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalAssembly
public import SteklovLean.Realization.Finite.BoundaryPhysicalGradientL1
public import SteklovLean.Realization.Finite.BoundarySquarePhysicalClosedHolder
public import SteklovLean.Realization.Finite.QuadraticLogPoleJets
public import SteklovLean.Realization.Finite.SmoothGermScaledHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A smooth quadratic zero times the literal Euclidean logarithm has
uniformly controlled weighted jets of every prescribed finite order. -/
theorem quadraticLogPlane_finite_weighted_jets (f : Plane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ContDiffAt ℝ ∞ (fun y => f y*flatLogNormPole y) x ∧ ∀ j ≤ n,
        ‖x‖^j*‖iteratedFDeriv ℝ j (fun y => f y*flatLogNormPole y) x‖ ≤
          C*‖x‖^2*(1+|Real.log ‖x‖|) := by
  have hjet (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ‖x‖^j*‖iteratedFDeriv ℝ j (fun y => f y*flatLogNormPole y) x‖ ≤
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by
    obtain ⟨C,hC,hbound⟩ := exists_quadratic_factor_log_jet_bound f
      (fun _ _ => hf.contDiffAt) hf0 hfd j
    refine ⟨C,hC,?_⟩
    intro x hx hx1
    have hh := hbound x hx hx1
    have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg hx.le j)
    have he : ‖x‖^j*(C*(1+|Real.log ‖x‖|)*‖x‖^2/‖x‖^j) =
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by field_simp
    exact hm.trans_eq he
  have hall (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ 1 →
      ∀ j ≤ n, ‖x‖^j*‖iteratedFDeriv ℝ j (fun y => f y*flatLogNormPole y) x‖ ≤
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by
    induction n with
    | zero =>
      obtain ⟨C,hC,h⟩ := hjet 0
      refine ⟨C,hC,?_⟩
      intro x hx hx1 j hj
      have he : j = 0 := by omega
      subst j
      exact h x hx hx1
    | succ n ih =>
      obtain ⟨C,hC,h⟩ := ih
      obtain ⟨D,hD,hd⟩ := hjet (n+1)
      refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
      intro x hx hx1 j hj
      have hp : 0 ≤ ‖x‖^2*(1+|Real.log ‖x‖|) := by positivity
      rcases Nat.lt_or_eq_of_le hj with hj | hj
      · have hh := h x hx hx1 j (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left C D)) hp]
      · subst j
        have hh := hd x hx hx1
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_right C D)) hp]
  obtain ⟨C,hC,hbound⟩ := hall n
  refine ⟨C,hC,?_⟩
  intro x hx hx1
  exact ⟨hf.contDiffAt.mul (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hx) ∞),
    hbound x hx hx1⟩

/-- Quadratic-logarithmic weighted jets in the Euclidean pole plane. -/
def PlaneQuadraticJets (F : Plane → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Plane in 𝓝 0, 0 < ‖q‖ →
    ContDiffAt ℝ n F q ∧ ∀ j ≤ n,
      ‖q‖^j*‖iteratedFDeriv ℝ j F q‖ ≤ C*‖q‖^2*(1+|Real.log ‖q‖|)

/-- A smooth quadratic zero times the true logarithm satisfies these jets. -/
theorem quadraticLogPlane_quadraticJets (f : Plane → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0) :
    PlaneQuadraticJets (fun x => f x*flatLogNormPole x) := by
  intro n
  obtain ⟨C,hC,hbound⟩ := quadraticLogPlane_finite_weighted_jets f hf hf0 hfd n
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<1)] with x hx hxpos
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  obtain ⟨hs,hjets⟩ := hbound x hxpos hx1
  exact ⟨hs.of_le (by simp),hjets⟩

/-- Weighted jets are stable under smooth composition into the pole plane. -/
theorem planeQuadratic_smoothComposition_jets
    (F : Plane → ℝ) (hjets : PlaneQuadraticJets F)
    (W : ℂ → Plane) (hW : ContDiffAt ℝ ∞ W 0) (hW0 : W 0 = 0)
    (hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < ‖W z‖) (n : ℕ) :
    let P : Plane → ℝ := F
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n (P ∘ W) z ∧ ∀ j ≤ n,
        ‖W z‖^j*‖iteratedFDeriv ℝ j (P ∘ W) z‖ ≤
          C*‖W z‖^2*(1+|Real.log ‖W z‖|) := by
  dsimp only
  let P : Plane → ℝ := F
  obtain ⟨A,hA,hP⟩ := hjets n
  obtain ⟨ε,B,hε,hB,hWjets⟩ := smoothGerm_finite_jets_bound W hW n
  let D := max B 1
  have hD : 1 ≤ D := le_max_right _ _
  let C : ℝ := (n.factorial:ℝ)*A*D^n
  have hC : 0 < C := by dsimp [C]; positivity
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hWlim.eventually hP,hside,Metric.ball_mem_nhds (0:ℂ) hε,
    hWlim.eventually (Metric.ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<1))] with z hzP hzside hzW hzsmall hzpos
  have hs : 0 < ‖W z‖ := hzside hzpos
  have hs1 : ‖W z‖ ≤ 1 := (show ‖W z‖ < 1 by simpa [Metric.mem_ball,dist_zero_right] using hzsmall).le
  have hp := hzP hs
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


/-- Two-sided radius comparison transfers the jet weight to the physical radius. -/
theorem planeQuadratic_physicalRadius_jets
    (F : Plane → ℝ) (hjets : PlaneQuadraticJets F)
    (W : ℂ → Plane) (hW : ContDiffAt ℝ ∞ W 0) (hW0 : W 0 = 0)
    (hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < ‖W z‖)
    {B K : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hupper : ∀ᶠ z : ℂ in 𝓝 0, ‖W z‖ ≤ B*‖z‖)
    (hlower : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖W z‖) (n : ℕ) :
    let P : Plane → ℝ := F
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
      ContDiffAt ℝ n (P ∘ W) z ∧ ∀ j ≤ n,
        ‖z‖^j*‖iteratedFDeriv ℝ j (P ∘ W) z‖ ≤
          C*‖z‖^2*(1+|Real.log ‖z‖|) := by
  dsimp only
  obtain ⟨A,hA,hjets⟩ := planeQuadratic_smoothComposition_jets F hjets W hW hW0 hside n
  let C := A*K^n*B^2*(1+|Real.log K|)
  have hC : 0 < C := by dsimp [C]; positivity
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [hjets,hupper,hlower,Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1),
    hWlim.eventually (Metric.ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<1))] with z hzjets hzu hzl hzs hqsmall hzpos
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


/-- An actual smooth physical chart with two-sided radius control transports
any quadratic-zero logarithmic factor to closed physical half-annuli. -/
theorem quadraticLogPlane_smoothChart_closed_holder
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0)
    (W : ℂ → Plane) (hW : ContDiffAt ℝ ∞ W 0) (hW0 : W 0 = 0)
    {B K : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hupper : ∀ᶠ z : ℂ in 𝓝 0, ‖W z‖ ≤ B*‖z‖)
    (hlower : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖W z‖)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalQuadraticLogHolder k α (fun z => f (W z)*flatLogNormPole (W z)) := by
  let F : Plane → ℝ := fun y => f y*flatLogNormPole y
  have hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < ‖W z‖ := by
    filter_upwards [hlower] with z hz hzpos
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (by intro he; simp [he] at hzpos)
    nlinarith [norm_nonneg (W z)]
  obtain ⟨C,hC,hjets⟩ := planeQuadratic_physicalRadius_jets F (quadraticLogPlane_quadraticJets f hf hf0 hfd)
    W hW hW0 hside hB hK hupper hlower (k+1)
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖W z‖ ∧ ContDiffAt ℝ (k+1) W z := by
    filter_upwards [hlower,(hW.of_le (show ((k+1):ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz hw
    exact ⟨hz,hw⟩
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hlocal
  have hsmooth : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ContDiffOn ℝ (k+1) (fun z => F (W z)) (complexHalfAnnulus (r/2) (3*r)) := by
    refine ⟨δ/4,by positivity,?_⟩
    intro r hr hre z hz
    have hzδ : z ∈ Metric.ball 0 δ := by
      have hh := hz.1.2
      simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < δ by linarith)
    obtain ⟨hzlower,hWz⟩ := hδsub hzδ
    have hzpos : 0 < ‖z‖ := (half_pos hr).trans_le hz.1.1
    have hWpos : 0 < ‖W z‖ := by nlinarith [norm_nonneg (W z)]
    have hF : ContDiffAt ℝ (k+1) F (W z) :=
      ((hf.contDiffAt.mul (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hWpos) ∞)).of_le (by simp))
    exact (hF.comp z hWz).contDiffWithinAt
  exact halfPlane_allJets_closed_holder k hC hα hα1 hjets hsmooth

/-- The actual spherical inverse viewed in the Euclidean pole plane. -/
def nativeBoundaryPlaneInverse (c θ : ℝ) (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (z : ℂ) : Plane :=
  complexPlaneIsometry (Complex.equivRealProdCLM.symm
    (nativeBoundaryPhysicalInverse c θ g (z.re,z.im)))

/-- Both original native coordinates are retained exactly by the plane lift. -/
theorem nativeBoundaryPlaneInverse_coordinates (c θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (z : ℂ) :
    polePlaneCoordinates (nativeBoundaryPlaneInverse c θ g z) =
      nativeBoundaryPhysicalInverse c θ g (z.re,z.im) := by
  simp [nativeBoundaryPlaneInverse,polePlaneCoordinates,complexPlaneIsometry]

/-- The plane lift is smooth and has physical radius comparable to the
Euclidean radius in every constructed local spherical inverse. -/
theorem nativeBoundaryPlaneInverse_physical_germ {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x) :
    let V := nativeBoundaryPlaneInverse c θ g
    ContDiffAt ℝ ∞ V 0 ∧ V 0 = 0 ∧
      ∃ B K : ℝ, 1 ≤ B ∧ 1 ≤ K ∧
        (∀ᶠ z : ℂ in 𝓝 0, ‖V z‖ ≤ B*‖z‖) ∧
        (∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖V z‖) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let V : ℂ → Plane := nativeBoundaryPlaneInverse c θ g
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hV : ContDiffAt ℝ ∞ V 0 := by
    exact complexPlaneIsometry.contDiff.contDiffAt.comp 0
      (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp 0 hW)
  have hV0 : V 0 = 0 := by
    change complexPlaneIsometry (Complex.equivRealProdCLM.symm (W 0)) = 0
    rw [hW0]
    simp
  obtain ⟨L,U,hU,hLip⟩ := (hV.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  let B : ℝ := (L:ℝ)+1
  have hB : 1 ≤ B := by dsimp [B]; linarith [NNReal.coe_nonneg L]
  have hupper : ∀ᶠ z : ℂ in 𝓝 0, ‖V z‖ ≤ B*‖z‖ := by
    filter_upwards [hU] with z hz
    have hh := hLip.dist_le_mul z hz 0 (mem_of_mem_nhds hU)
    have hh' : ‖V z‖ ≤ (L:ℝ)*‖z‖ := by simpa [dist_eq_norm,hV0] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg z))
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  obtain ⟨K,hK,hKl⟩ := nativeBoundaryPhysicalInverse_radius_lower hc hc1 θ g
    (hg.of_le (by simp)) hg0 hgeom
  let T : ℝ := 2*K+1
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hlower : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ T*‖V z‖ := by
    filter_upwards [hpair.eventually hKl] with z hz
    have hzpair : ‖z‖ ≤ 2*‖(z.re,z.im)‖ := by
      have h1 : |z.re| ≤ ‖(z.re,z.im)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (z.re,z.im)
      have h2 : |z.im| ≤ ‖(z.re,z.im)‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (z.re,z.im)
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hwle : ‖W z‖ ≤ ‖V z‖ := by
      let u : ℂ := Complex.equivRealProdCLM.symm (W z)
      have hre : |(W z).1| ≤ ‖u‖ := by simpa [u] using Complex.abs_re_le_norm u
      have him : |(W z).2| ≤ ‖u‖ := by simpa [u] using Complex.abs_im_le_norm u
      have hn : ‖u‖ = ‖V z‖ := by simp [V,nativeBoundaryPlaneInverse,W,u]
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,← hn]
      exact max_le hre him
    have hh : ‖(z.re,z.im)‖ ≤ K*‖W z‖ := hz
    have hm := mul_le_mul_of_nonneg_left hwle hK.le
    dsimp [T]
    nlinarith [norm_nonneg (V z)]
  exact ⟨hV,hV0,B,T,hB,hT,hupper,hlower⟩

/-- The actual physical inverse transports a quadratic-zero logarithmic
factor on the pole plane to the closed physical half-annulus. -/
theorem quadraticLogPlane_actualPhysical_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalQuadraticLogHolder k α (fun z =>
      f (nativeBoundaryPlaneInverse c θ g z)*flatLogNormPole (nativeBoundaryPlaneInverse c θ g z)) := by
  obtain ⟨hV,hV0,B,K,hB,hK,hupper,hlower⟩ := nativeBoundaryPlaneInverse_physical_germ hc hc1 θ g hg hg0 hgeom
  exact quadraticLogPlane_smoothChart_closed_holder f hf hf0 hfd _ hV hV0 hB hK hupper hlower k hα hα1

/-- Exact exponential gauge defect as a quadratic-zero smooth function on
the Euclidean pole plane. -/
def boundaryGaugeQuadraticPlane (c : ℝ) (x : Plane) : ℝ :=
  Real.exp (-c*(polePlaneCoordinates x).1)-1+c*(polePlaneCoordinates x).1

theorem boundaryGaugeQuadraticPlane_zero_jet (c : ℝ) :
    ContDiff ℝ ∞ (boundaryGaugeQuadraticPlane c) ∧
      boundaryGaugeQuadraticPlane c 0 = 0 ∧ fderiv ℝ (boundaryGaugeQuadraticPlane c) 0 = 0 := by
  let U : Plane →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp polePlaneCoordinatesCLM
  have hU (x : Plane) : U x = (polePlaneCoordinates x).1 := rfl
  have hf : boundaryGaugeQuadraticPlane c = fun x => Real.exp (-c*U x)-1+c*U x := by
    funext x
    rfl
  rw [hf]
  refine ⟨((contDiff_const.mul U.contDiff).exp.sub contDiff_const).add (contDiff_const.mul U.contDiff),?_,?_⟩
  · simp
  · have hh := (((U.hasFDerivAt.const_mul (-c)).exp).sub (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) 0)).add
      (U.hasFDerivAt.const_mul c)
    convert hh.fderiv using 1 <;> simp

/-- The exact quadratic exponential gauge defect times the native radial
logarithm has the physical closed-half-annulus estimate to all orders. -/
theorem boundaryGaugeQuadraticLog_fixedPhysical_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z =>
      (Real.exp (-c*(W z).1)-1+c*(W z).1) *
        Real.log (Real.sqrt ((W z).1^2+(W z).2^2))) := by
  dsimp only
  obtain ⟨hf,hf0,hfd⟩ := boundaryGaugeQuadraticPlane_zero_jet c
  have hh := quadraticLogPlane_actualPhysical_closed_holder hc hc1 θ g hg hg0 hgeom
    (boundaryGaugeQuadraticPlane c) hf hf0 hfd k hα hα1
  have he : (fun z : ℂ => boundaryGaugeQuadraticPlane c (nativeBoundaryPlaneInverse c θ g z)*
      flatLogNormPole (nativeBoundaryPlaneInverse c θ g z)) =
    (fun z : ℂ => (Real.exp (-c*(nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).1)-1+
        c*(nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).1) *
      Real.log (Real.sqrt ((nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).1^2+
        (nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).2^2))) := by
    funext z
    have hn := polePlaneCoordinates_norm (nativeBoundaryPlaneInverse c θ g z)
    rw [nativeBoundaryPlaneInverse_coordinates] at hn
    simp only [boundaryGaugeQuadraticPlane,nativeBoundaryPlaneInverse_coordinates,flatLogNormPole,hn]
  rw [← he]
  exact hh


end SteklovLean.Realization.Finite
