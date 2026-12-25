module

public import SteklovLean.Realization.Finite.InteriorBoundaryQuadraticModes

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem interiorBoundaryHigherSeries_joint_quadratic_majorant {s b : ℝ} (hb : b < s) :
    ∀ c : ℝ, 0 < c → c < 1 → Real.artanh c < s →
      ∀ t φ ψ : ℝ, t ∈ Icc (Real.artanh c) b →
      |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*
          Real.sin (((k+2:ℕ):ℝ)*ψ))*(φ-ψ)| ≤
      (∑' k : ℕ, 320*Real.exp (-(((k+2:ℕ):ℝ))*(s-b))*((((k+2:ℕ):ℝ))^2+2))*
        ((t-Real.artanh c)^2+(φ-ψ)^2) := by
  let n : ℕ → ℝ := fun k => ((k+2:ℕ):ℝ)
  let u : ℕ → ℝ := fun k => 320*Real.exp (-(n k)*(s-b))*((n k)^2+2)
  have hgap : 0 < s-b := sub_pos.mpr hb
  have hn (k : ℕ) : 2 ≤ n k := by dsimp [n]; exact_mod_cast (show 2 ≤ k+2 by omega)
  have hu : Summable u := by
    have hs2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 hgap).comp_injective
      (show Injective (fun k : ℕ => k+2) from fun _ _ h => Nat.add_right_cancel h)
    have hs0 := (Real.summable_exp_nat_mul_iff.mpr (show -(s-b) < 0 by linarith)).comp_injective
      (show Injective (fun k : ℕ => k+2) from fun _ _ h => Nat.add_right_cancel h)
    have h := (hs2.add (hs0.mul_left 2)).mul_left 320
    convert h using 1
    funext k
    dsimp only [u,n,Function.comp_def]
    have he : -(s-b)*(((k+2:ℕ):ℝ)) = -(((k+2:ℕ):ℝ))*(s-b) := by ring
    have he' : (((k+2:ℕ):ℝ)) * (-(s-b)) = -(((k+2:ℕ):ℝ))*(s-b) := by ring
    rw [he,he']
    ring
  have hu0 (k : ℕ) : 0 ≤ u k := by dsimp [u]; positivity
  intro c hc hc1 hs t φ ψ ht
  let q : ℝ := (t-Real.artanh c)^2+(φ-ψ)^2
  let f : ℝ → ℝ → ℕ → ℝ := fun x α k =>
    2*robinGreenLeftBranch c (k+2) s x*Real.cos ((n k)*α)
  let g : ℕ → ℝ := fun k => 2*(n k)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.sin ((n k)*ψ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hf (x α : ℝ) (hx : x ∈ Icc (Real.artanh c) b) : Summable (f x α) := by
    apply Summable.of_norm_bounded hu
    intro k
    rw [Real.norm_eq_abs]
    have hv := (robinGreenLeftBranch_value_deriv_decay hc hc1 (show 2 ≤ k+2 by omega)
      hx.1 (hx.2.trans hb.le)).1
    have he : Real.exp (-(n k)*((s:ℝ)-x)) ≤ Real.exp (-(n k)*(s-b)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ n k by linarith [hn k]) (show 0 ≤ b-x by linarith [hx.2])]
    have hv' : |robinGreenLeftBranch c (k+2) s x| ≤ 40*Real.exp (-(n k)*(s-b)) :=
      hv.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    have hcos := Real.abs_cos_le_one (n k*α)
    dsimp [f,u]
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hfac : 0 ≤ 40*Real.exp (-(n k)*(s-b)) := by positivity
    have hbig : 1 ≤ (n k)^2+2 := by nlinarith [sq_nonneg (n k)]
    have hh := mul_le_mul_of_nonneg_left hbig hfac
    nlinarith [mul_le_mul hv' hcos (abs_nonneg _) (by positivity : 0 ≤ 40*Real.exp (-(n k)*(s-b)))]
  have ha : Real.artanh c ∈ Icc (Real.artanh c) b := ⟨le_rfl,ht.1.trans ht.2⟩
  have hg : Summable g := by
    apply Summable.of_norm_bounded hu
    intro k
    rw [Real.norm_eq_abs]
    have hv := (robinGreenLeftBranch_value_deriv_decay hc hc1 (show 2 ≤ k+2 by omega) le_rfl hs.le).1
    have he : Real.exp (-(n k)*(s-Real.artanh c)) ≤ Real.exp (-(n k)*(s-b)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ n k by linarith [hn k]) (show 0 ≤ b-Real.artanh c by linarith [ht.1,ht.2])]
    have hv' : |robinGreenLeftBranch c (k+2) s (Real.artanh c)| ≤ 40*Real.exp (-(n k)*(s-b)) :=
      hv.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    have hsin := Real.abs_sin_le_one (n k*ψ)
    dsimp [g,u]
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by linarith [hn k] : 0 ≤ n k)]
    have hn2 : n k ≤ (n k)^2+2 := by nlinarith [hn k]
    have hfac : 0 ≤ 40*Real.exp (-(n k)*(s-b)) := by positivity
    have hh := mul_le_mul_of_nonneg_left hn2 hfac
    have hp := mul_le_mul hv' hsin (abs_nonneg _) hfac
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*n k by linarith [hn k])
    have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [hp',hh',hfac,hn2,hn k]
  have hpoint (k : ℕ) : ‖f t φ k-f (Real.artanh c) ψ k-
      c*f (Real.artanh c) ψ k*(t-Real.artanh c)+g k*(φ-ψ)‖ ≤ u k*q := by
    have hh := interiorBoundaryLeftMode_joint_quadratic hc hc1 hs hb ht (φ := φ) (ψ := ψ) (show 2 ≤ k+2 by omega)
    dsimp [f,g,u,q,n]
    have he : 2*robinGreenLeftBranch c (k+2) s t*Real.cos (((k+2:ℕ):ℝ)*φ)-
      2*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.cos (((k+2:ℕ):ℝ)*ψ)-
      c*(2*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.cos (((k+2:ℕ):ℝ)*ψ))*(t-Real.artanh c)+
      2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.sin (((k+2:ℕ):ℝ)*ψ)*(φ-ψ) =
      2*(robinGreenLeftBranch c (k+2) s t*Real.cos (((k+2:ℕ):ℝ)*φ)-
      robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.cos (((k+2:ℕ):ℝ)*ψ)-
      c*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.cos (((k+2:ℕ):ℝ)*ψ)*(t-Real.artanh c)+
      ((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*Real.sin (((k+2:ℕ):ℝ)*ψ)*(φ-ψ)) := by ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  have hmajor : Summable (fun k => u k*q) := hu.mul_right q
  have hsum := tsum_of_norm_bounded hmajor.hasSum hpoint
  rw [(((hf t φ ht).sub (hf (Real.artanh c) ψ ha)).sub
      ((hf (Real.artanh c) ψ ha).mul_left c |>.mul_right (t-Real.artanh c))).tsum_add
        (hg.mul_right (φ-ψ)),
    ((hf t φ ht).sub (hf (Real.artanh c) ψ ha)).tsum_sub
      ((hf (Real.artanh c) ψ ha).mul_left c |>.mul_right (t-Real.artanh c)),
    (hf t φ ht).tsum_sub (hf (Real.artanh c) ψ ha),tsum_mul_right,tsum_mul_left,
    tsum_mul_right,tsum_mul_right,Real.norm_eq_abs] at hsum
  change |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k, g k)*(φ-ψ)| ≤ (∑' k, u k)*q
  change |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k, g k)*(φ-ψ)| ≤ (∑' k, u k)*q at hsum
  exact hsum

/-- A single exponential majorant controls all higher-mode Taylor constants
when the interior source is at least unit distance from the boundary. -/
theorem interiorBoundaryHigherSeries_far_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ c s : ℝ, 0 < c → c < 1 → Real.artanh c+1 ≤ s →
      ∀ t φ ψ : ℝ, t ∈ Icc (Real.artanh c) (Real.artanh c+1/2) →
      |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*
          Real.sin (((k+2:ℕ):ℝ)*ψ))*(φ-ψ)| ≤
      C*Real.exp (-(s-Real.artanh c))*((t-Real.artanh c)^2+(φ-ψ)^2) := by
  let U : ℕ → ℝ := fun k => 320*Real.exp (-(((k+2:ℕ):ℝ))/2)*((((k+2:ℕ):ℝ))^2+2)
  have hU : Summable U := by
    have hs2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 (show (0:ℝ) < 1/2 by norm_num)).comp_injective
      (show Injective (fun k : ℕ => k+2) from fun _ _ h => Nat.add_right_cancel h)
    have hs0 := (Real.summable_exp_nat_mul_iff.mpr (show (-(1/2):ℝ) < 0 by norm_num)).comp_injective
      (show Injective (fun k : ℕ => k+2) from fun _ _ h => Nat.add_right_cancel h)
    have h := (hs2.add (hs0.mul_left 2)).mul_left 320
    convert h using 1
    funext k
    dsimp only [U,Function.comp_def]
    have he : -((1/2:ℝ))*(((k+2:ℕ):ℝ)) = -(((k+2:ℕ):ℝ))/2 := by ring
    rw [he]
    ring
  have hU0 (k : ℕ) : 0 ≤ U k := by dsimp [U]; positivity
  let C := Real.exp 1 * ((∑' k, U k)+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro c s hc hc1 hs t φ ψ ht
  let gap := s-Real.artanh c
  have hg : 1 ≤ gap := by dsimp [gap]; linarith
  let f : ℕ → ℝ := fun k => 320*Real.exp (-(((k+2:ℕ):ℝ))*(s-(Real.artanh c+1/2)))*((((k+2:ℕ):ℝ))^2+2)
  have hdom (k : ℕ) : f k ≤ Real.exp (1-gap)*U k := by
    let n : ℝ := ((k+2:ℕ):ℝ)
    have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ k+2 by omega)
    have hexp : Real.exp (-n*(s-(Real.artanh c+1/2))) ≤ Real.exp (1-gap)*Real.exp (-n/2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [gap]
      nlinarith [mul_nonneg (show 0 ≤ n-1 by linarith) (show 0 ≤ s-Real.artanh c-1 by linarith [hs])]
    dsimp [f,U,n]
    have hfac : 0 ≤ 320*((((k+2:ℕ):ℝ))^2+2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hexp hfac]
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le (fun k => by dsimp [f]; positivity) hdom
      (hU.mul_left (Real.exp (1-gap)))
  have hsum : (∑' k, f k) ≤ Real.exp (1-gap)*(∑' k, U k) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hdom hf (hU.mul_left _)
  have hconst : (∑' k, f k) ≤ C*Real.exp (-gap) := by
    have he : Real.exp (1-gap) = Real.exp 1*Real.exp (-gap) := by rw [← Real.exp_add]; congr 1 <;> ring
    rw [he] at hsum
    have hu : 0 ≤ ∑' k, U k := tsum_nonneg hU0
    dsimp [C]
    nlinarith [Real.exp_pos 1, Real.exp_pos (-gap),mul_nonneg (Real.exp_pos 1).le (Real.exp_pos (-gap)).le]
  have hh := interiorBoundaryHigherSeries_joint_quadratic_majorant
    (show Real.artanh c+1/2 < s by linarith) c hc hc1 (by linarith) t φ ψ ht
  change _ ≤ (∑' k, f k)*((t-Real.artanh c)^2+(φ-ψ)^2) at hh
  have hq : 0 ≤ (t-Real.artanh c)^2+(φ-ψ)^2 := by positivity
  exact hh.trans (mul_le_mul_of_nonneg_right hconst hq)


end SteklovLean.Realization.Finite
