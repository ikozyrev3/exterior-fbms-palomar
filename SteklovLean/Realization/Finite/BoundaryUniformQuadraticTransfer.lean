module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseHolder
public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BridgeAnnulusHolderFromJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Weighted quadratic jets survive a finite-order smooth coordinate
change with uniform derivative and two-sided radius bounds. -/
theorem quadraticJets_comp_point_bound
    (F : ℝ × ℝ → ℝ) (W : ℂ → ℝ × ℝ) (z : ℂ) (n : ℕ)
    {A D K U : ℝ} (hA : 0 < A) (hD : 1 ≤ D) (hK : 1 ≤ K) (hU : 0 ≤ U)
    (hW : ContDiffAt ℝ n W z) (hF : ContDiffAt ℝ n F (W z))
    (hq : 0 < ‖W z‖) (hq1 : ‖W z‖ ≤ 1)
    (hlower : ‖z‖ ≤ K*‖W z‖) (hupper : ‖W z‖ ≤ U*‖z‖)
    (hFj : ∀ i ≤ n, ‖W z‖^i*‖iteratedFDeriv ℝ i F (W z)‖ ≤ A*‖W z‖^2)
    (hWj : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i W z‖ ≤ D^i) :
    ContDiffAt ℝ n (F ∘ W) z ∧ ∀ j ≤ n,
      ‖z‖^j*‖iteratedFDeriv ℝ j (F ∘ W) z‖ ≤
        (n.factorial:ℝ)*A*D^n*K^n*U^2*‖z‖^2 := by
  refine ⟨hF.comp z hW,?_⟩
  intro j hj
  let M := A*‖W z‖^2 / ‖W z‖^j
  have hg (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i F (W z)‖ ≤ M := by
    have hp : ‖W z‖^j ≤ ‖W z‖^i := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hi
      rw [hl,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1)
    apply (le_div_iff₀ (pow_pos hq j)).mpr
    calc
      _ ≤ ‖W z‖^i*‖iteratedFDeriv ℝ i F (W z)‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ A*‖W z‖^2 := hFj i (hi.trans hj)
  have hh := norm_iteratedFDeriv_comp_finite_germs j
    (hW.of_le (by exact_mod_cast hj)) (hF.of_le (by exact_mod_cast hj)) M D hg
    (fun i hi hij => hWj i hi (hij.trans hj))
  have hfac : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hDp : D^j ≤ D^n := pow_le_pow_right₀ hD hj
  have hKp : ‖z‖^j ≤ K^n*‖W z‖^j := by
    calc
      _ ≤ (K*‖W z‖)^j := pow_le_pow_left₀ (norm_nonneg _) hlower _
      _ = K^j*‖W z‖^j := mul_pow _ _ _
      _ ≤ K^n*‖W z‖^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hj) (pow_nonneg hq.le _)
  have hUp : ‖W z‖^2 ≤ U^2*‖z‖^2 := by
    have hh := pow_le_pow_left₀ hq.le hupper 2
    simpa [mul_pow] using hh
  have hcoeff : (j.factorial:ℝ)*D^j ≤ (n.factorial:ℝ)*D^n :=
    mul_le_mul hfac hDp (by positivity) (by positivity)
  calc
    _ ≤ (K^n*‖W z‖^j)*‖iteratedFDeriv ℝ j (F ∘ W) z‖ :=
      mul_le_mul_of_nonneg_right hKp (norm_nonneg _)
    _ ≤ (K^n*‖W z‖^j)*((j.factorial:ℝ)*M*D^j) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = K^n*((j.factorial:ℝ)*D^j)*(A*‖W z‖^2) := by dsimp [M]; field_simp
    _ ≤ K^n*((n.factorial:ℝ)*D^n)*(A*(U^2*‖z‖^2)) := by
      gcongr
    _ = (n.factorial:ℝ)*A*D^n*K^n*U^2*‖z‖^2 := by ring

/-- Uniformly quadratic native jets transfer through the actual common
critical-branch inverse to physical half-annular Hölder norms. -/
theorem criticalBranch_uniformNativeQuadratic_physical_holder
    (F : ℝ → Real.Angle → (ℝ × ℝ) → ℝ) (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hF : ∃ η A : ℝ, 0 < η ∧ 1 ≤ A ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ q : ℝ × ℝ, 0 < ‖q‖ → ‖q‖ ≤ η →
        ContDiffAt ℝ (k+1) (F d φ) q ∧ ∀ i ≤ k+1,
          ‖q‖^i*‖iteratedFDeriv ℝ i (F d φ) q‖ ≤ A*‖q‖^2) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        let P := fun z : ℂ => F d φ (W (z.re,z.im))
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ P ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ P ≤ C*ρ^2 ∧
        ∀ z ∈ complexHalfAnnulus ρ (2*ρ), H (W (z.re,z.im)) = (z.re,z.im) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖ := by
  obtain ⟨η,A,hη,hA,hF⟩ := hF
  obtain ⟨r,ε,B,hr,hε,hB,hW⟩ := criticalBranch_physical_inverse_uniform_quadratic (k+1)
  let D := max B 1
  have hD : 1 ≤ D := le_max_right _ _
  let δ := min (ε/3) (min (η/9) (min (1/9) (1/(6*(B+1)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let N := ((k+1).factorial:ℝ)*A*D^(k+1)*(4:ℝ)^(k+1)*16
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*N*4
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let E := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+E w) (Metric.ball 0 r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  let L : ℂ →L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM.toContinuousLinearMap
  let V : ℂ → ℝ × ℝ := fun z => W (L z)
  let P : ℂ → ℝ := fun z => F d φ (V z)
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simpa [L,Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  have hLnorm (z : ℂ) : ‖L z‖ ≤ ‖z‖ := by
    exact (L.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  have hLlower (z : ℂ) : ‖z‖ ≤ 2*‖L z‖ := by
    have hr : |z.re| ≤ ‖L z‖ := by simpa [L,Real.norm_eq_abs] using norm_fst_le (L z)
    have hi : |z.im| ≤ ‖L z‖ := by simpa [L,Real.norm_eq_abs] using norm_snd_le (L z)
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  intro ρ hρ hρδ
  have hρε : 2*ρ ≤ ε := by have hh := hρδ.trans_le (min_le_left _ _); linarith
  have hρη : 8*ρ ≤ η := by have hh := (hρδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _); linarith
  have hρone : 8*ρ ≤ 1 := by have hh := ((hρδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _); linarith
  have hρsmall : 2*(B+1)*ρ ≤ 1/2 := by
    have hh := ((hρδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hh' := (lt_div_iff₀ (show 0 < 6*(B+1) by positivity)).mp hh
    nlinarith
  let S := complexHalfAnnulus ρ (2*ρ)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hρ (by linarith)
  have hlocal (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) P z ∧
      ∀ j ≤ k+1, ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ N*‖z‖^2 := by
    have hx : L z ∈ Metric.closedBall (0:ℝ × ℝ) ε := by
      simpa [Metric.mem_closedBall,dist_zero_right] using ((hLnorm z).trans (hz.1.2.trans hρε))
    have hw := hW d hd hdhalf φ (L z) hx
    change H (W (L z)) = L z ∧ ContDiffAt ℝ (k+1) W (L z) ∧
      (0 ≤ (W (L z)).1 ↔ 0 ≤ (L z).1) ∧ (0 < (W (L z)).1 ↔ 0 < (L z).1) ∧
      ‖W (L z)‖ ≤ 4*‖L z‖ ∧ ‖c • W (L z)-L z‖ ≤ B*‖L z‖^2 ∧
      ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j W (L z)‖ ≤ B at hw
    have hupper : ‖V z‖ ≤ 4*‖z‖ := hw.2.2.2.2.1.trans (by nlinarith [hLnorm z])
    have hsmall : B*‖L z‖ ≤ 1/2 := by
      have hh : ‖L z‖ ≤ 2*ρ := (hLnorm z).trans hz.1.2
      nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hh)]
    have htri : ‖L z‖ ≤ ‖c • W (L z)‖+‖c • W (L z)-L z‖ := by
      have hh := norm_sub_le (c • W (L z)) (c • W (L z)-L z)
      simpa using hh
    have hscale : ‖c • W (L z)‖ ≤ ‖W (L z)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1.le
    have hlower : ‖z‖ ≤ 4*‖V z‖ := by
      have hm := mul_nonneg (sub_nonneg.mpr hsmall) (norm_nonneg (L z))
      nlinarith [hLlower z,hw.2.2.2.2.2.1]
    have hzpos : 0 < ‖z‖ := hρ.trans_le hz.1.1
    have hq : 0 < ‖V z‖ := by nlinarith
    have hq1 : ‖V z‖ ≤ 1 := hupper.trans (by nlinarith [hz.1.2])
    have hqη : ‖V z‖ ≤ η := hupper.trans (by nlinarith [hz.1.2])
    have hf := hF d hd hdhalf φ (V z) hq hqη
    have hv : ContDiffAt ℝ (k+1) V z := hw.2.1.comp z L.contDiff.contDiffAt
    have hvj (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ k+1) :
        ‖iteratedFDeriv ℝ i V z‖ ≤ D^i := by
      have hp := finite_linear_pullback_jet_bound L i z (hw.2.1.of_le (by exact_mod_cast hij))
      have hl : ‖L‖^i ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg L) hL
      have hb := hw.2.2.2.2.2.2 i hij
      have hbi : B ≤ D^i := (le_max_left _ _).trans (le_self_pow₀ hD (by omega))
      calc
        _ ≤ ‖iteratedFDeriv ℝ i W (L z)‖*‖L‖^i := hp
        _ ≤ ‖iteratedFDeriv ℝ i W (L z)‖ := mul_le_of_le_one_right (norm_nonneg _) hl
        _ ≤ D^i := hb.trans hbi
    simpa [P,N,Function.comp_def, show (4:ℝ)^2 = 16 by norm_num] using quadraticJets_comp_point_bound (F d φ) V z (k+1)
      (show 0 < A by linarith) hD (show (1:ℝ) ≤ 4 by norm_num) (show (0:ℝ) ≤ 4 by norm_num)
      hv hf.1 hq hq1 hlower hupper hf.2 hvj
  have hu : ContDiffOn ℝ (k+1) P S := fun z hz => (hlocal z hz).1.contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ρ^j*‖iteratedFDerivWithin ℝ j P S z‖ ≤ (N*4)*ρ^2 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hlocal z hz).1.of_le (by exact_mod_cast hj)) hz]
    have hp : ρ^j ≤ ‖z‖^j := pow_le_pow_left₀ hρ.le hz.1.1 j
    have hs : ‖z‖^2 ≤ 4*ρ^2 := by nlinarith [sq_nonneg (‖z‖-2*ρ),norm_nonneg z,hz.1.2]
    calc
      _ ≤ ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ N*‖z‖^2 := (hlocal z hz).2 j hj
      _ ≤ (N*4)*ρ^2 := by nlinarith [mul_le_mul_of_nonneg_left hs hN.le]
  have hh := wide_halfAnnulus_scaled_holder_from_jets (u := P) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hρ (by positivity : 0 ≤ N*4*ρ^2) hu hj
  refine ⟨hh.1,hh.2.trans ?_,?_⟩
  · dsimp [C]
    norm_num
    ring_nf
    exact le_rfl
  · intro z hz
    have hx : L z ∈ Metric.closedBall (0:ℝ × ℝ) ε := by
      simpa [Metric.mem_closedBall,dist_zero_right] using ((hLnorm z).trans (hz.1.2.trans hρε))
    have hw := hW d hd hdhalf φ (L z) hx
    exact ⟨hw.1,hw.2.2.2.2.1⟩


end SteklovLean.Realization.Finite
