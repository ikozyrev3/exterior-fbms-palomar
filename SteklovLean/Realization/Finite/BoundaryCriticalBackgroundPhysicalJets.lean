module

public import SteklovLean.Realization.Finite.BoundaryCriticalBackgroundUniformJets
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The exact radial Jacobi field and the literal spherical denominator
cancel both first-order boundary terms. -/
theorem native_verticalBackground_center_jet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    let F := fun w : ℝ × ℝ => nativeBoundaryVerticalDenom c θ w *
      upsilon c (Real.artanh c+w.1)
    F 0 = 1 ∧ HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  dsimp only
  let U : ℝ × ℝ → ℝ := fun w => upsilon c (Real.artanh c+w.1)
  have hU0 : U 0 = 1 := by simp [U,upsilon_boundary hc hc1]
  have hdu : HasDerivAt (upsilon c) c (Real.artanh c) := by
    have hh := upsilon_derivative c (Real.artanh c)
    rw [radialW_boundary hc hc1] at hh
    convert hh using 1 <;> dsimp [criticality] <;> ring
  have hU : HasFDerivAt U (c • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have harg : HasFDerivAt (fun w : ℝ × ℝ => Real.artanh c+w.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_add (Real.artanh c)
    have hh := hdu.comp_hasFDerivAt_of_eq (0:ℝ × ℝ) harg (by simp)
    simpa [U,Function.comp_def] using hh
  obtain ⟨_,hD0,hD⟩ := nativeBoundaryVerticalDenom_jet hc hc1 θ
  constructor
  · change nativeBoundaryVerticalDenom c θ 0 * U 0 = 1
    rw [hD0,hU0]
    norm_num
  · have hh := hD.mul hU
    convert hh using 1
    rw [hD0,hU0]
    apply ContinuousLinearMap.ext
    intro x
    simp only [one_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,smul_eq_mul]
    ring

/-- For every finite order the true vertically normalized radial
background has uniformly bounded physical jets on one common chart. -/
theorem criticalBranch_verticalBackground_physical_uniform_jets (n : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 r) (c⁻¹ • x)
      let P := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x)*
        upsilon c (Real.artanh c+(W x).1)
      P 0 = 1 ∧ HasFDerivAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
        H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ ContDiffAt ℝ n P x ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j P x‖ ≤ C := by
  classical
  have hn (j : Fin (n+1)) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let c := realizationCriticalParameter d
        let F := fun v : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal v *
          upsilon c (Real.artanh c+v.1)
        ContDiffAt ℝ ((j:ℕ)+1) F w ∧ ‖iteratedFDeriv ℝ (j:ℕ) F w‖ ≤ C :=
    criticalBranch_verticalBackground_native_uniform_jets j
  choose ε B hε hB hnative using hn
  let ε₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty) ε
  let A := (∑ j : Fin (n+1), B j)+1
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact (Finset.lt_inf'_iff _).2 (fun j hj => hε j)
  have hεle (j : Fin (n+1)) : ε₀ ≤ ε j := Finset.inf'_le _ (Finset.mem_univ j)
  have hA : 0 < A := by
    dsimp [A]
    have hh : 0 ≤ ∑ j : Fin (n+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    linarith
  obtain ⟨r,δ₀,K,hr,hδ₀,hK,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets (n+1)
  let δ := min δ₀ (ε₀/8)
  let D := max K 1
  let C := (n.factorial:ℝ)*A*D^n
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : 1 ≤ D := le_max_right _ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let E := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+E w) (Metric.ball 0 r) (c⁻¹ • x)
  let F := fun v : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal v *
    upsilon c (Real.artanh c+v.1)
  let P : ℝ × ℝ → ℝ := fun x => F (W x)
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hball0 : (0:ℝ × ℝ) ∈ Metric.closedBall 0 δ₀ := by simp [hδ₀.le]
  have hw0 := hW d hd hdhalf φ 0 hball0
  have hw0' : H (W 0) = 0 ∧ ContDiffAt ℝ (n+1) W 0 ∧
      (0 ≤ (W 0).1 ↔ 0 ≤ (0:ℝ × ℝ).1) ∧ (0 < (W 0).1 ↔ 0 < (0:ℝ × ℝ).1) ∧
      ‖W 0‖ ≤ 4*‖(0:ℝ × ℝ)‖ ∧ ∀ j ≤ n+1, ‖iteratedFDeriv ℝ j W 0‖ ≤ K := hw0
  have hW0 : W 0 = 0 := by
    apply norm_eq_zero.mp
    simpa using hw0'.2.2.2.2.1
  have hn0 := native_verticalBackground_center_jet hc0 hc1 φ.toReal
  have hP0 : P 0 = 1 := by simpa [P,F,hW0] using hn0.1
  have hPder : HasFDerivAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hF : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by simpa [F,hW0] using hn0.2
    have hWd := (hw0'.2.1.differentiableAt (by simp)).hasFDerivAt
    simpa [P,Function.comp_def] using hF.comp 0 hWd
  refine ⟨hP0,hPder,?_⟩
  intro x hx
  have hx₀ : x ∈ Metric.closedBall (0:ℝ × ℝ) δ₀ := (Metric.closedBall_subset_closedBall (min_le_left _ _)) hx
  have hw := hW d hd hdhalf φ x hx₀
  change H (W x) = x ∧ ContDiffAt ℝ (n+1) W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ∀ j ≤ n+1, ‖iteratedFDeriv ℝ j W x‖ ≤ K at hw
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hwε : W x ∈ Metric.ball (0:ℝ × ℝ) ε₀ := by
    rw [Metric.mem_ball,dist_zero_right]
    have hδε : δ ≤ ε₀/8 := min_le_right _ _
    nlinarith [hw.2.2.2.2.1]
  have hFbound (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j F (W x)‖ ≤ A := by
    let i : Fin (n+1) := ⟨j,by omega⟩
    have hwi : W x ∈ Metric.ball (0:ℝ × ℝ) (ε i) := Metric.ball_subset_ball (hεle i) hwε
    have hh := (hnative i d hd hdhalf φ (W x) hwi).2
    have hi : B i ≤ ∑ k : Fin (n+1), B k := Finset.single_le_sum (fun k _ => (hB k).le) (Finset.mem_univ i)
    exact hh.trans (by dsimp [A]; linarith)
  let inth : Fin (n+1) := ⟨n,by omega⟩
  have hFn : ContDiffAt ℝ n F (W x) :=
    ((hnative inth d hd hdhalf φ (W x) (Metric.ball_subset_ball (hεle inth) hwε)).1).of_le (by exact_mod_cast (show n ≤ n+1 by omega))
  refine ⟨hw.1,hw.2.2.2.2.1,hFn.comp x (hw.2.1.of_le (by simp)),?_⟩
  intro j hj
  have hmap (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i W x‖ ≤ D^i := by
    exact (hw.2.2.2.2.2 i (hij.trans (hj.trans (Nat.le_succ n)))).trans
      ((le_max_left K 1).trans (le_self_pow₀ hD (by omega)))
  have hh := norm_iteratedFDeriv_comp_finite_germs j (hw.2.1.of_le (by exact_mod_cast (hj.trans (Nat.le_succ n))))
    (hFn.of_le (by exact_mod_cast hj)) A D (fun i hi => hFbound i (hi.trans hj)) hmap
  have hfac : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hpow : D^j ≤ D^n := pow_le_pow_right₀ hD hj
  have hprod : (j.factorial:ℝ)*D^j ≤ (n.factorial:ℝ)*D^n :=
    mul_le_mul hfac hpow (by positivity) (by positivity)
  calc
    _ ≤ (j.factorial:ℝ)*A*D^j := hh
    _ = ((j.factorial:ℝ)*D^j)*A := by ring
    _ ≤ ((n.factorial:ℝ)*D^n)*A := mul_le_mul_of_nonneg_right hprod hA.le
    _ = C := by dsimp [C]; ring


end SteklovLean.Realization.Finite
