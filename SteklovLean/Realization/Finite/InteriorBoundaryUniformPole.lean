module

public import SteklovLean.Realization.Finite.InteriorBoundaryUniformFirst
public import SteklovLean.Realization.Finite.InteriorBoundaryUniformHigher

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The explicit tangential Fourier jet is the true boundary derivative
of the original interior pole. -/
theorem interiorPole_boundary_tangential_fourier_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ =
      -2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.sin ψ -
        (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) p.1.1 (Real.artanh c)*
          Real.sin (((k+2:ℕ):ℝ)*ψ)) := by
  let M := interiorBoundarySmoothModel c p.1.1 ψ
  let L := fderiv ℝ M 0
  let U := interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c)
  let K := ∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) p.1.1 (Real.artanh c)*
    Real.sin (((k+2:ℕ):ℝ)*ψ)
  let R := robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)
  have hcurve : HasDerivAt (fun t : ℝ => M (0,t)) (L (0,1)) 0 := by
    have hM : HasFDerivAt M L 0 := (interiorBoundarySmoothModel_contDiff c p.1.1 ψ).differentiable (by simp) 0 |>.hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ => ((0,t):ℝ × ℝ)) (0,1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
    have h := hM.comp_hasDerivAt 0 hg
    simpa [Function.comp_def] using h
  have hcurve' : HasDerivAt (fun t : ℝ => M (0,t)) (-2*R*Real.sin ψ-K) 0 := by
    have hcos := (((hasDerivAt_id (0:ℝ)).const_add ψ).cos).const_mul (2*R)
    have hlin := (hasDerivAt_id (0:ℝ)).const_mul K
    have h := (hcos.add_const U).sub hlin
    convert h using 1
    · funext t
      dsimp [M,interiorBoundarySmoothModel,U,K,R]
      simp
    · simp
  have he : L (0,1) = -2*R*Real.sin ψ-K := hcurve.unique hcurve'
  rw [← interiorBoundarySmoothModel_tangential_eq_boundary_deriv hc hc1 p ψ]
  exact he

/-- Uniform quadratic expansion of the actual interior pole below a source
at least unit distance from the boundary, with its genuine Robin and
boundary-tangential first jet and the exponential source-distance factor. -/
theorem interiorPolePullback_boundary_far_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ (p : InteriorCylinderPole c), Real.artanh c+1 ≤ (p.1.1 : ℝ) →
      ∀ (ψ : ℝ) (w : ℝ × ℝ), 0 ≤ w.1 → ‖w‖ ≤ 1/2 →
      |interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2)-
        interiorCylinderPolePullback c p (Real.artanh c) ψ-
        c*interiorCylinderPolePullback c p (Real.artanh c) ψ*w.1-
        deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ*w.2| ≤
        C*Real.exp (-((p.1.1 : ℝ)-Real.artanh c))*‖w‖^2 := by
  obtain ⟨A,hA,hfirst⟩ := interiorBoundaryFirstMode_far_uniform_quadratic
  obtain ⟨B,hB,hhigher⟩ := interiorBoundaryHigherSeries_far_uniform_quadratic
  refine ⟨4*A+2*B,by positivity,?_⟩
  intro c hc hc1 p hp ψ w hw hnorm
  have hc0 : 0 < c := by linarith
  have hw1 : w.1 ≤ ‖w‖ := by
    have h := norm_fst_le w
    rw [Real.norm_eq_abs,abs_of_nonneg hw] at h
    exact h
  have hw2 : |w.2| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le w
  have ht : Real.artanh c+w.1 ∈ Icc (Real.artanh c) (Real.artanh c+1/2) := by
    constructor <;> linarith
  have hts : Real.artanh c+w.1 < (p.1.1 : ℝ) := by linarith [ht.2]
  have hf := hfirst c p.1.1 hc hc1 hp (Real.artanh c+w.1) (ψ+w.2) ψ ht
  have hh := hhigher c p.1.1 hc0 hc1 hp (Real.artanh c+w.1) (ψ+w.2) ψ ht
  simp only [add_sub_cancel_left] at hf hh
  have hzero := interiorCylinderPolePullback_below_series hc0 hc1 p le_rfl (by linarith [hp]) ψ
  have hpoint := interiorCylinderPolePullback_below_series hc0 hc1 p ht.1 hts (ψ+w.2)
  have htan := interiorPole_boundary_tangential_fourier_jet hc0 hc1 p ψ
  rw [hpoint,hzero,htan]
  let X := robinGreenLeftBranch c 1 p.1.1 (Real.artanh c+w.1)*Real.cos (ψ+w.2)-
    robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.cos ψ-
    c*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.cos ψ*w.1+
    robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.sin ψ*w.2
  let Y := interiorBoundaryHigherSeries c p.1.1 (ψ+w.2) (Real.artanh c+w.1)-
    interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c)-
    c*interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c)*w.1+
    (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) p.1.1 (Real.artanh c)*
      Real.sin (((k+2:ℕ):ℝ)*ψ))*w.2
  have heq : 2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c+w.1)*Real.cos (ψ+w.2)+
      interiorBoundaryHigherSeries c p.1.1 (ψ+w.2) (Real.artanh c+w.1)-
      (2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.cos ψ+
        interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c))-
      c*(2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.cos ψ+
        interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c))*w.1-
      (-2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c)*Real.sin ψ-
        (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) p.1.1 (Real.artanh c)*
          Real.sin (((k+2:ℕ):ℝ)*ψ)))*w.2 = 2*X+Y := by dsimp [X,Y]; ring
  rw [heq]
  have htri := abs_add_le (2*X) Y
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at htri
  have hw1s : w.1^2 ≤ ‖w‖^2 := (sq_le_sq₀ hw (norm_nonneg _)).2 hw1
  have hw2s : w.2^2 ≤ ‖w‖^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w.2) (norm_nonneg w)).2 hw2
  have hq : 0 ≤ w.1^2+w.2^2 := by positivity
  have hE : 0 ≤ Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) := (Real.exp_pos _).le
  change |X| ≤ A*Real.exp (-((p.1.1 : ℝ)-Real.artanh c))*(w.1^2+w.2^2) at hf
  change |Y| ≤ B*Real.exp (-((p.1.1 : ℝ)-Real.artanh c))*(w.1^2+w.2^2) at hh
  nlinarith [mul_nonneg (mul_nonneg hA.le hE) (sub_nonneg.mpr (show w.1^2+w.2^2 ≤ 2*‖w‖^2 by linarith)),
    mul_nonneg (mul_nonneg hB.le hE) (sub_nonneg.mpr (show w.1^2+w.2^2 ≤ 2*‖w‖^2 by linarith))]


end SteklovLean.Realization.Finite
