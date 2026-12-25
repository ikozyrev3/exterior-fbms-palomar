module

public import SteklovLean.Realization.Finite.QuadraticLogPhysicalGerm

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A smooth quadratic-zero germ has the natural weighted bounds for all
its genuine derivatives on one sufficiently small Euclidean disk. -/
theorem smoothGerm_plane_quadratic_weighted_jets (f : Plane → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0) (n : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ x : Plane, ‖x‖ ≤ ε →
      ∀ j ≤ n, ‖x‖^j*‖iteratedFDeriv ℝ j f x‖ ≤ B*‖x‖^2 := by
  obtain ⟨δ,B,hδ,hB,hjets⟩ := smoothGerm_finite_jets_bound f hf (n+2)
  let ε := min (δ/2) 1
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  let T : Set Plane := Metric.closedBall 0 ε
  have hT0 : (0:Plane) ∈ T := by simp [T,hε.le]
  have hδsub : T ⊆ Metric.ball 0 δ := by
    intro x hx
    have hxε : ‖x‖ ≤ ε := by simpa [T,Metric.mem_closedBall,dist_zero_right] using hx
    have hεδ : ε < δ := by dsimp [ε]; linarith [min_le_left (δ/2) 1]
    simpa [Metric.mem_ball,dist_zero_right] using hxε.trans_lt hεδ
  have hdiff (x : Plane) (hx : x ∈ T) : DifferentiableAt ℝ f x :=
    ((hjets x (hδsub hx)).1.differentiableAt (by norm_num))
  have hd (x : Plane) (hx : x ∈ T) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hjets x (hδsub hx)).1.fderiv_right (m := 1) (by exact_mod_cast (show 1+1 ≤ n+2+1 by omega))).differentiableAt (by norm_num))
  have hess (x : Plane) (hx : x ∈ T) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hjets x (hδsub hx)).2 2 (by omega)
  have hlip (x : Plane) (hx : x ∈ T) (y : Plane) (hy : y ∈ T) :
      ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*‖x-y‖ :=
    (convex_closedBall (0:Plane) ε).norm_image_sub_le_of_norm_fderiv_le hd hess hy hx
  refine ⟨ε,B,hε,hB,?_⟩
  intro x hx j hj
  have hxT : x ∈ T := by simpa [T,Metric.mem_closedBall,dist_zero_right] using hx
  have hx1 : ‖x‖ ≤ 1 := hx.trans (min_le_right (δ/2) 1)
  by_cases hj0 : j = 0
  · subst j
    have hh := convex_taylor_remainder_bound (convex_closedBall (0:Plane) ε) f hdiff hB.le hlip hT0 hxT
    simpa [hf0,hfd,norm_iteratedFDeriv_zero] using hh
  · by_cases hj1 : j = 1
    · subst j
      have hh := hlip x hxT 0 hT0
      rw [hfd,sub_zero,sub_zero] at hh
      rw [norm_iteratedFDeriv_one]
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hh)]
    · have hj2 : 2 ≤ j := by omega
      have hp : ‖x‖^j ≤ ‖x‖^2 := pow_le_pow_of_le_one (norm_nonneg x) hx1 hj2
      have hh := (hjets x (hδsub hxT)).2 j (by omega)
      have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg (norm_nonneg x) j)
      have hp' := mul_le_mul_of_nonneg_left hp hB.le
      nlinarith


/-- The true product-jet estimate only needs the indicated finite regularity. -/
theorem iteratedFDeriv_mul_norm_bound_finite_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨U, hUu, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨V, hVv, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hv
  let W := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hWunique : UniqueDiffOn ℝ W := hWopen.uniqueDiffOn
  have hfw : ContDiffOn ℝ n f W := hfu.mono (fun _ hy => hUu hy.1)
  have hgw : ContDiffOn ℝ n g W := hgv.mono (fun _ hy => hVv hy.2)
  have hprod := norm_iteratedFDerivWithin_mul_le (N := (n : ℕ∞ω)) hfw hgw
    hWunique hxW (n := n) (by simp)
  have hwithinF (i : ℕ) : iteratedFDerivWithin ℝ i f W x = iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_of_isOpen i hWopen hxW
  have hwithinG (i : ℕ) : iteratedFDerivWithin ℝ i g W x = iteratedFDeriv ℝ i g x :=
    iteratedFDerivWithin_of_isOpen i hWopen hxW
  rw [iteratedFDerivWithin_of_isOpen n hWopen hxW] at hprod
  simpa only [hwithinF, hwithinG] using hprod

/-- A local quadratic-zero germ times the true log has all scaled jet bounds. -/
theorem smoothGerm_plane_quadratic_log_jet_bound (f : Plane → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : f 0 = 0) (hd0 : fderiv ℝ f 0 = 0) (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z : Plane, 0 < ‖z‖ → ‖z‖ ≤ ε →
      ‖iteratedFDeriv ℝ n (fun y => f y * flatLogNormPole y) z‖ ≤
        C * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n := by
  obtain ⟨ε,B,hε,hB,hfactor⟩ := smoothGerm_plane_quadratic_weighted_jets f hf h0 hd0 n
  obtain ⟨δ,hδ,hlocal⟩ := Metric.eventually_nhds_iff.mp ((hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
  let η := min ε (δ/2)
  have hη : 0 < η := lt_min hε (by positivity)
  let L : ℕ → ℝ := fun i => if hi : i = 0 then 1 else
    Classical.choose (exists_flatLogNormPole_jet_bound i (Nat.pos_of_ne_zero hi))
  have hL (i : ℕ) : 0 < L i ∧ ∀ z : Plane, 0 < ‖z‖ →
      ‖iteratedFDeriv ℝ i flatLogNormPole z‖ ≤ (L i * (1 + |Real.log ‖z‖|)) / ‖z‖^i := by
    by_cases hi : i = 0
    · subst i
      refine ⟨by simp [L], ?_⟩
      intro z hz
      simp only [norm_iteratedFDeriv_zero, flatLogNormPole, Real.norm_eq_abs,
        L, dite_true, pow_zero, div_one, one_mul]
      linarith
    · have hh := Classical.choose_spec (exists_flatLogNormPole_jet_bound i (Nat.pos_of_ne_zero hi))
      have hLi : 0 < L i := by simpa [L, hi] using hh.1
      refine ⟨hLi, ?_⟩
      intro z hz
      have hb := hh.2 z (norm_pos_iff.mp hz)
      have hb' : ‖iteratedFDeriv ℝ i flatLogNormPole z‖ ≤ L i / ‖z‖^i := by
        simpa [L, hi] using hb
      apply hb'.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [abs_nonneg (Real.log ‖z‖)]
  let C := 1 + ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B * L (n-i)
  have hnon (i : ℕ) : 0 ≤ (n.choose i : ℝ) * B * L (n-i) :=
    mul_nonneg (mul_nonneg (by positivity) hB.le) (hL _).1.le
  have hC : 0 < C := by
    dsimp [C]
    have := Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hnon i)
    linarith
  refine ⟨η,C,hη,hC,?_⟩
  intro z hz hz1
  have hzε : ‖z‖ ≤ ε := hz1.trans (min_le_left ε (δ/2))
  have hzδ : dist z 0 < δ := by
    have hh := hz1.trans (min_le_right ε (δ/2))
    simpa [dist_zero_right] using (show ‖z‖ < δ by linarith)
  have hfz : ContDiffAt ℝ n f z := hlocal hzδ
  have hgz := flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hz) n
  have hp := iteratedFDeriv_mul_norm_bound_finite_at f flatLogNormPole z n hfz hgz
  let D := (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n-i) flatLogNormPole z‖ := hp
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * B * L (n-i)) * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simp only [Finset.mem_range] at hi; omega
      have hfi : ‖iteratedFDeriv ℝ i f z‖ ≤ B*‖z‖^2/‖z‖^i := by
        apply (le_div_iff₀ (pow_pos hz i)).2
        simpa only [mul_comm] using hfactor z hzε i hi'
      have hh := mul_le_mul hfi ((hL (n-i)).2 z hz)
        (norm_nonneg _) (div_nonneg (mul_nonneg hB.le (sq_nonneg _)) (by positivity))
      calc
        _ ≤ (n.choose i : ℝ) * ((B * ‖z‖^2 / ‖z‖^i) *
              ((L (n-i) * (1 + |Real.log ‖z‖|)) / ‖z‖^(n-i))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by
          dsimp [D]
          rw [show ‖z‖^n = ‖z‖^i * ‖z‖^(n-i) by rw [← pow_add]; congr 1; omega]
          ring
    _ = (C-1) * D := by simp [C, Finset.sum_mul]
    _ ≤ _ := by
      have hh : C * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n = C * D := by
        dsimp [D]
        ring
      rw [hh]
      exact mul_le_mul_of_nonneg_right (by linarith) hD


/-- Every finite collection of jets of a local quadratic-log germ obeys
one common weighted estimate and has true punctured smoothness. -/
theorem smoothGerm_plane_quadraticLog_quadraticJets (f : Plane → ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0) :
    PlaneQuadraticJets (fun x => f x*flatLogNormPole x) := by
  have hjet (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : Plane in 𝓝 0, 0 < ‖x‖ →
      ‖x‖^j*‖iteratedFDeriv ℝ j (fun y => f y*flatLogNormPole y) x‖ ≤
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by
    obtain ⟨ε,C,hε,hC,hbound⟩ := smoothGerm_plane_quadratic_log_jet_bound f hf hf0 hfd j
    refine ⟨C,hC,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0:Plane) hε] with x hx hxpos
    have hxε : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have hh := hbound x hxpos hxε
    have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg hxpos.le j)
    have he : ‖x‖^j*(C*(1+|Real.log ‖x‖|)*‖x‖^2/‖x‖^j) =
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by field_simp
    exact hm.trans_eq he
  have hall (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : Plane in 𝓝 0, 0 < ‖x‖ →
      ∀ j ≤ n, ‖x‖^j*‖iteratedFDeriv ℝ j (fun y => f y*flatLogNormPole y) x‖ ≤
        C*‖x‖^2*(1+|Real.log ‖x‖|) := by
    induction n with
    | zero =>
      obtain ⟨C,hC,h⟩ := hjet 0
      refine ⟨C,hC,?_⟩
      filter_upwards [h] with x hx hxpos j hj
      have he : j = 0 := by omega
      subst j
      exact hx hxpos
    | succ n ih =>
      obtain ⟨C,hC,h⟩ := ih
      obtain ⟨D,hD,hd⟩ := hjet (n+1)
      refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
      filter_upwards [h,hd] with x hx hd hxpos j hj
      have hp : 0 ≤ ‖x‖^2*(1+|Real.log ‖x‖|) := by positivity
      rcases Nat.lt_or_eq_of_le hj with hj | hj
      · have hh := hx hxpos j (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left C D)) hp]
      · subst j
        have hh := hd hxpos
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_right C D)) hp]
  intro n
  obtain ⟨C,hC,hbound⟩ := hall n
  have hlocal : ∀ᶠ x : Plane in 𝓝 0, ContDiffAt ℝ n f x :=
    (hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hlocal] with x hx hs hxpos
  exact ⟨hs.mul (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hxpos) n),hx hxpos⟩

/-- Local quadratic-zero logarithmic germs retain their exact rate under the
constructed spherical physical inverse. -/
theorem smoothGerm_plane_quadraticLog_fixedPhysical_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (f : Plane → ℝ) (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalQuadraticLogHolder k α (fun z =>
      f (nativeBoundaryPlaneInverse c θ g z)*flatLogNormPole (nativeBoundaryPlaneInverse c θ g z)) := by
  let W := nativeBoundaryPlaneInverse c θ g
  let F : Plane → ℝ := fun y => f y*flatLogNormPole y
  obtain ⟨hW,hW0,B,K,hB,hK,hupper,hlower⟩ := nativeBoundaryPlaneInverse_physical_germ hc hc1 θ g hg hg0 hgeom
  have hside : ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re → 0 < ‖W z‖ := by
    filter_upwards [hlower] with z hz hzpos
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (by intro he; simp [he] at hzpos)
    nlinarith [norm_nonneg (W z)]
  obtain ⟨C,hC,hjets⟩ := planeQuadratic_physicalRadius_jets F
    (smoothGerm_plane_quadraticLog_quadraticJets f hf hf0 hfd) W hW hW0 hside hB hK hupper hlower (k+1)
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  have hfnear : ∀ᶠ x : Plane in 𝓝 0, ContDiffAt ℝ (k+1) f x :=
    (hf.of_le (show ((k+1):ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ≤ K*‖W z‖ ∧
      ContDiffAt ℝ (k+1) W z ∧ ContDiffAt ℝ (k+1) f (W z) := by
    filter_upwards [hlower,(hW.of_le (show ((k+1):ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hWlim.eventually hfnear] with z hz hw hfz
    exact ⟨hz,hw,hfz⟩
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hlocal
  have hsmooth : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ContDiffOn ℝ (k+1) (fun z => F (W z)) (complexHalfAnnulus (r/2) (3*r)) := by
    refine ⟨δ/4,by positivity,?_⟩
    intro r hr hre z hz
    have hzδ : z ∈ Metric.ball 0 δ := by
      have hh := hz.1.2
      simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < δ by linarith)
    obtain ⟨hzlower,hWz,hfz⟩ := hδsub hzδ
    have hzpos : 0 < ‖z‖ := (half_pos hr).trans_le hz.1.1
    have hWpos : 0 < ‖W z‖ := by nlinarith [norm_nonneg (W z)]
    have hF : ContDiffAt ℝ (k+1) F (W z) :=
      hfz.mul (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hWpos) (k+1))
    exact (hF.comp z hWz).contDiffWithinAt
  exact halfPlane_allJets_closed_holder k hC hα hα1 hjets hsmooth

/-- Any actual native smooth coefficient with a quadratic zero, times the
literal native radial logarithm, has the physical half-annular estimate. -/
theorem nativeSmoothQuadraticLog_fixedPhysical_closed_holder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x)
    (a : ℝ × ℝ → ℝ) (ha : ContDiffAt ℝ ∞ a 0) (ha0 : a 0 = 0) (had : fderiv ℝ a 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z => a (W z)*
      Real.log (Real.sqrt ((W z).1^2+(W z).2^2))) := by
  dsimp only
  let f : Plane → ℝ := fun x => a (polePlaneCoordinatesCLM x)
  have hf : ContDiffAt ℝ ∞ f 0 := by
    have ha' : ContDiffAt ℝ ∞ a (polePlaneCoordinatesCLM 0) := by simpa using ha
    have hh := ha'.comp 0 polePlaneCoordinatesCLM.contDiff.contDiffAt
    simpa [f,Function.comp_def] using hh
  have hf0 : f 0 = 0 := by simp [f,ha0]
  have hfd : fderiv ℝ f 0 = 0 := by
    have had' : HasFDerivAt a (0 : (ℝ × ℝ) →L[ℝ] ℝ) (polePlaneCoordinatesCLM 0) := by
      simp only [map_zero]
      rw [← had]
      exact ((ha.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := had'.comp 0 polePlaneCoordinatesCLM.hasFDerivAt
    convert hh.fderiv using 1 <;> simp [f,Function.comp_def]
  have hh := smoothGerm_plane_quadraticLog_fixedPhysical_closed_holder hc hc1 θ g hg hg0 hgeom
    f hf hf0 hfd k hα hα1
  have he : (fun z : ℂ => f (nativeBoundaryPlaneInverse c θ g z)*
      flatLogNormPole (nativeBoundaryPlaneInverse c θ g z)) =
    (fun z : ℂ => a (nativeBoundaryPhysicalInverse c θ g (z.re,z.im))*
      Real.log (Real.sqrt ((nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).1^2+
        (nativeBoundaryPhysicalInverse c θ g (z.re,z.im)).2^2))) := by
    funext z
    have hn := polePlaneCoordinates_norm (nativeBoundaryPlaneInverse c θ g z)
    rw [nativeBoundaryPlaneInverse_coordinates] at hn
    simp only [f,← polePlaneCoordinates_eq_clm,nativeBoundaryPlaneInverse_coordinates,flatLogNormPole,hn]
  rw [← he]
  exact hh


end SteklovLean.Realization.Finite
