module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SteklovLean.Realization.Assembly.EllipticDifference

@[expose] public section

/-!
# Third differences and constant elliptic coefficients

`form q B = q₁₁ B(e₁,e₁) + 2 q₁₂ B(e₁,e₂) + q₂₂ B(e₂,e₂)`. The third differences of `v` are bounded by the supremum of `v` and the supremum
of `form q (D²v)`, with a constant which depends only on the ellipticity of `q`.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric InnerProductSpace Laplacian
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The trace of a bilinear form with the coefficients `q = (q₁₁,q₁₂,q₂₂)`. -/
def form (q : ℝ × ℝ × ℝ) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : ℝ :=
  q.1*B (1,0) (1,0)+2*q.2.1*B (1,0) (0,1)+q.2.2*B (0,1) (0,1)

/-- Ellipticity with the constants `l`, `L`. -/
structure elliptic (l L : ℝ) (q : ℝ × ℝ × ℝ) : Prop where
  first : l ≤ q.1
  det : l ≤ q.1*q.2.2-q.2.1^2
  le : ‖q‖ ≤ L

section affine
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_affine {v : F → G} (x : F) (T : E →L[ℝ] F) {z : E} (h : DifferentiableAt ℝ v (x+T z)) :
    fderiv ℝ (fun y => v (x+T y)) z = (fderiv ℝ v (x+T z)).comp T :=
  (h.hasFDerivAt.comp z ((T.hasFDerivAt (x := z)).const_add x)).fderiv

/-- The second derivative after an affine map. -/
theorem fderiv_two_affine {v : F → G} (x : F) (T : E →L[ℝ] F) {z : E} (h : ContDiffAt ℝ 2 v (x+T z)) (a b : E) :
    fderiv ℝ (fderiv ℝ fun y => v (x+T y)) z a b = fderiv ℝ (fderiv ℝ v) (x+T z) (T a) (T b) := by
  have ev : fderiv ℝ (fun y => v (x+T y)) =ᶠ[𝓝 z] fun y => (fderiv ℝ v (x+T y)).comp T := by
    have c : ContinuousAt (fun y => x+T y) z := (continuous_const.add T.continuous).continuousAt
    filter_upwards [c.eventually (h.eventually (by simp))] with y hy
    exact fderiv_affine x T (hy.differentiableAt (by norm_num))
  have d : DifferentiableAt ℝ (fderiv ℝ v) (x+T z) := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d' : HasFDerivAt (fun y => fderiv ℝ v (x+T y)) ((fderiv ℝ (fderiv ℝ v) (x+T z)).comp T) z :=
    d.hasFDerivAt.comp z ((T.hasFDerivAt (x := z)).const_add x)
  rw [ev.fderiv_eq,(d'.clm_comp (hasFDerivAt_const T z)).fderiv]
  simp
end affine

/-- **Normalization of the coefficients.** -/
theorem normal_form {l L : ℝ} (hl : 0 < l) (hL : 0 < L) : ∃ m : ℝ, 1 ≤ m ∧ ∀ q, elliptic l L q → ∃ (T : ℂ →L[ℝ] Plane) (N : Plane →L[ℝ] ℂ),
    (∀ z, T (N z) = z) ∧ (∀ z, ‖T z‖ ≤ m*‖z‖) ∧ (∀ z, ‖N z‖ ≤ m*‖z‖) ∧
    ∀ B : Plane →L[ℝ] Plane →L[ℝ] ℝ, B (1,0) (0,1) = B (0,1) (1,0) → B (T 1) (T 1)+B (T Complex.I) (T Complex.I) = form q B := by
  set sl := Real.sqrt l
  have sl0 : 0 < sl := Real.sqrt_pos.mpr hl
  set sL := Real.sqrt (L/l)+1
  have hsL : 0 ≤ Real.sqrt (L/l) := Real.sqrt_nonneg _
  -- the bounds of the entries
  let m := 1+(Real.sqrt L+L/sl+Real.sqrt (L+L^2/l))+(1/sl+(1+L/l)*(1/Real.sqrt (l/L)))
  have hsLL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (L+L^2/l) := Real.sqrt_nonneg _
  have hd : 0 < Real.sqrt (l/L) := Real.sqrt_pos.mpr (div_pos hl hL)
  refine ⟨m,?_,fun q hq => ?_⟩
  · have : 0 ≤ (Real.sqrt L+L/sl+Real.sqrt (L+L^2/l))+(1/sl+(1+L/l)*(1/Real.sqrt (l/L))) := by positivity
    linarith
  obtain ⟨a,b,c⟩ := q
  have h₁ : l ≤ a := hq.first
  have h₂ : l ≤ a*c-b^2 := hq.det
  have h₄ := hq.le
  have ha : |a| ≤ L := (norm_fst_le (a,b,c)).trans h₄
  have hbc := (norm_snd_le (a,b,c)).trans h₄
  have hb : |b| ≤ L := (norm_fst_le (b,c)).trans hbc
  have hc : |c| ≤ L := (norm_snd_le (b,c)).trans hbc
  have a0 : 0 < a := hl.trans_le h₁
  have aL : a ≤ L := (le_abs_self a).trans ha
  set s := Real.sqrt a
  have s0 : 0 < s := Real.sqrt_pos.mpr a0
  have ss : s*s = a := Real.mul_self_sqrt a0.le
  have sls : sl ≤ s := Real.sqrt_le_sqrt h₁
  have sL' : s ≤ Real.sqrt L := Real.sqrt_le_sqrt aL
  set e := (a*c-b^2)/a
  have e₁ : l/L ≤ e := div_le_div₀ (hl.le.trans h₂) h₂ a0 aL
  have e0 : 0 < e := (div_pos hl hL).trans_le e₁
  have ee : e = c-b^2/a := by simp only [e]; field_simp
  have e₂ : e ≤ L+L^2/l := by
    rw [ee]
    have : 0 ≤ b^2/a := by positivity
    have : 0 ≤ L^2/l := by positivity
    linarith [le_abs_self c]
  set t := Real.sqrt e
  have t0 : 0 < t := Real.sqrt_pos.mpr e0
  have tt : t*t = e := Real.mul_self_sqrt e0.le
  have t₁ : Real.sqrt (l/L) ≤ t := Real.sqrt_le_sqrt e₁
  have t₂ : t ≤ Real.sqrt (L+L^2/l) := Real.sqrt_le_sqrt e₂
  let T : ℂ →L[ℝ] Plane := (s • Complex.reCLM).prod ((b/s) • Complex.reCLM+t • Complex.imCLM)
  let N₂ : Plane →L[ℝ] ℝ := (1/t) • (ContinuousLinearMap.snd ℝ ℝ ℝ-(b/a) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let N₁ : Plane →L[ℝ] ℝ := (1/s) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let N : Plane →L[ℝ] ℂ := N₁.smulRight (1:ℂ)+N₂.smulRight Complex.I
  have Tz (z : ℂ) : T z = (s*z.re,b/s*z.re+t*z.im) := by simp [T]
  have Nre (z : Plane) : (N z).re = 1/s*z.1 := by simp [N,N₁,N₂]
  have Nim (z : Plane) : (N z).im = 1/t*(z.2-b/a*z.1) := by simp [N,N₁,N₂]
  refine ⟨T,N,fun z => ?_,fun z => ?_,fun z => ?_,fun B hB => ?_⟩
  · rw [Tz,Nre,Nim]
    ext
    · simp only; field_simp
    · simp only
      rw [← ss]
      field_simp
      ring
  · rw [Tz]
    have r₁ := Complex.abs_re_le_norm z
    have r₂ := Complex.abs_im_le_norm z
    have n := norm_nonneg z
    have bs : |b/s| ≤ L/sl := by
      rw [abs_div,abs_of_pos s0]
      exact div_le_div₀ hL.le hb sl0 sls
    have k₁ : |s*z.re| ≤ Real.sqrt L*‖z‖ := by
      rw [abs_mul,abs_of_pos s0]; exact mul_le_mul sL' r₁ (abs_nonneg _) hsLL
    have k₂ : |b/s*z.re| ≤ L/sl*‖z‖ := by
      rw [abs_mul]; exact mul_le_mul bs r₁ (abs_nonneg _) (by positivity)
    have k₃ : |t*z.im| ≤ Real.sqrt (L+L^2/l)*‖z‖ := by
      rw [abs_mul,abs_of_pos t0]; exact mul_le_mul t₂ r₂ (abs_nonneg _) h3
    have p : 0 ≤ (1/sl+(1+L/l)*(1/Real.sqrt (l/L)))*‖z‖ := by positivity
    have p₁ : 0 ≤ Real.sqrt L*‖z‖ := by positivity
    have p₂ : 0 ≤ L/sl*‖z‖ := by positivity
    have p₃ : 0 ≤ Real.sqrt (L+L^2/l)*‖z‖ := by positivity
    have ex : m*‖z‖ = ‖z‖+(Real.sqrt L*‖z‖+L/sl*‖z‖+Real.sqrt (L+L^2/l)*‖z‖)+(1/sl+(1+L/l)*(1/Real.sqrt (l/L)))*‖z‖ := by
      simp only [m]; ring
    rw [ex]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith [abs_add_le (b/s*z.re) (t*z.im)]
  · have r₁ : |z.1| ≤ ‖z‖ := norm_fst_le z
    have r₂ : |z.2| ≤ ‖z‖ := norm_snd_le z
    have n := norm_nonneg z
    have k₁ : |(N z).re| ≤ 1/sl*‖z‖ := by
      rw [Nre,abs_mul,abs_of_pos (by positivity : 0 < 1/s)]
      exact mul_le_mul (one_div_le_one_div_of_le sl0 sls) r₁ (abs_nonneg _) (by positivity)
    have ba : |b/a| ≤ L/l := by
      rw [abs_div,abs_of_pos a0]
      exact div_le_div₀ hL.le hb hl h₁
    have k₂ : |z.2-b/a*z.1| ≤ (1+L/l)*‖z‖ := by
      have := abs_sub z.2 (b/a*z.1)
      have k : |b/a*z.1| ≤ L/l*‖z‖ := by rw [abs_mul]; exact mul_le_mul ba r₁ (abs_nonneg _) (by positivity)
      linarith
    have k₃ : |(N z).im| ≤ 1/Real.sqrt (l/L)*((1+L/l)*‖z‖) := by
      rw [Nim,abs_mul,abs_of_pos (by positivity : 0 < 1/t)]
      exact mul_le_mul (one_div_le_one_div_of_le hd t₁) k₂ (abs_nonneg _) (by positivity)
    have p₁ : 0 ≤ (Real.sqrt L+L/sl+Real.sqrt (L+L^2/l))*‖z‖ := by positivity
    have ex : m*‖z‖ = ‖z‖+(Real.sqrt L+L/sl+Real.sqrt (L+L^2/l))*‖z‖+(1/sl*‖z‖+1/Real.sqrt (l/L)*((1+L/l)*‖z‖)) := by
      simp only [m]; ring
    rw [ex]
    linarith [Complex.norm_le_abs_re_add_abs_im (N z)]
  · have v₁ : T 1 = s • ((1:ℝ),(0:ℝ))+(b/s) • ((0:ℝ),(1:ℝ)) := by rw [Tz]; ext <;> simp
    have v₂ : T Complex.I = t • ((0:ℝ),(1:ℝ)) := by rw [Tz]; ext <;> simp
    rw [v₁,v₂]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,← hB,form]
    have x₁ : b/s*(b/s) = b^2/a := by rw [← ss]; field_simp
    have x₂ : s*(b/s) = b := by field_simp
    linear_combination B (1,0) (1,0)*ss+(2*B (1,0) (0,1))*x₂+B (0,1) (0,1)*x₁+B (0,1) (0,1)*tt+B (0,1) (0,1)*ee

/-- **Third differences and constant coefficients.** -/
theorem frozen_difference {l L : ℝ} (hl : 0 < l) (hL : 0 < L) : ∃ C : ℝ, 1 ≤ C ∧ ∀ q, elliptic l L q → ∀ (v : Plane → ℝ) (x : Plane) (r A G : ℝ),
    0 < r → ContDiffOn ℝ 2 v (ball x r) → (∀ y ∈ ball x r, |v y| ≤ A) → (∀ y ∈ ball x r, |form q (D2 v y)| ≤ G) →
    ∀ a b h : Plane, C*‖a‖ ≤ r → C*‖b‖ ≤ r → C*‖h‖ ≤ r →
      |secondDiff v a b (x+h)-secondDiff v a b x| ≤ C*(A*(‖a‖*‖b‖*‖h‖)/r^3+r^2*G) := by
  obtain ⟨m,m1,key⟩ := normal_form hl hL
  obtain ⟨C₀,hC₀,main⟩ := third_difference_bound
  have m0 : 0 < m := by linarith
  refine ⟨(10*m^2)+C₀*(10*m^2)^3+C₀,?_,fun q hq v x r A G hr cv hA hG a b h ha hb hh => ?_⟩
  · have : 0 ≤ C₀*(10*m^2)^3+C₀ := by positivity
    nlinarith
  obtain ⟨T,N,TN,bT,bN,tr⟩ := key q hq
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA x (mem_ball_self hr))
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG x (mem_ball_self hr))
  -- the function in complex coordinates
  let U : ℂ →L[ℝ] Plane := (r/m) • T
  let u : ℂ → ℝ := fun z => v (x+U z)
  have mem {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : x+U z ∈ ball x r := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    change ‖(r/m) • T z‖ < r
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc r/m*‖T z‖ ≤ r/m*(m*‖z‖) := by gcongr; exact bT z
      _ = r*‖z‖ := by field_simp
      _ < r*1 := by gcongr
      _ = r := mul_one r
  have at' {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ 2 v (x+U z) := cv.contDiffAt (isOpen_ball.mem_nhds (mem hz))
  have cu : ContDiffOn ℝ 2 u (ball (0:ℂ) 1) := fun z hz =>
    ((at' hz).comp z (contDiffAt_const.add U.contDiff.contDiffAt)).contDiffWithinAt
  have lap {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : Δ u z = (r/m)^2*form q (D2 v (x+U z)) := by
    have sy : D2 v (x+U z) (1,0) (0,1) = D2 v (x+U z) (0,1) (1,0) :=
      ((at' hz).isSymmSndFDerivAt (by simp)).eq _ _
    rw [laplacian_eq_fderiv_two,fderiv_two_affine x U (at' hz),fderiv_two_affine x U (at' hz),← tr _ sy]
    simp only [U,smul_apply,map_smul,smul_eq_mul]
    ring
  obtain ⟨w,cw,hw⟩ := scaled_global cu (x := 0) (R := 1/10) (by norm_num) (by norm_num)
  have mem' {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 4) : (0:ℂ)+(1/10:ℝ) • y ∈ ball (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hy
    rw [zero_add,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith
  have val {y : ℂ} (hy : y ∈ closedBall (0:ℂ) 4) : w y = v (x+U ((1/10:ℝ) • y)) := by
    rw [(hw y hy).1]; simp only [u,zero_add]
  have rm : (r/m)^2 ≤ r^2 := by
    have : r/m ≤ r := div_le_self hr.le m1
    gcongr
  have b₁ : ∀ y ∈ closedBall (0:ℂ) 4, |w y| ≤ A := fun y hy => by
    rw [(hw y hy).1]; exact hA _ (mem (mem' hy))
  have b₂ : ∀ y ∈ closedBall (0:ℂ) 4, |Δ w y| ≤ r^2*G := fun y hy => by
    rw [(hw y hy).2.2.2,lap (mem' hy),abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/10)^2),abs_of_nonneg (sq_nonneg (r/m))]
    have := hG _ (mem (mem' hy))
    calc (1/10:ℝ)^2*((r/m)^2*|form q (D2 v (x+U (0+(1/10:ℝ) • y)))|) ≤ 1*(r^2*G) := by
          gcongr
          norm_num
      _ = _ := one_mul _
  let k (a : Plane) : ℂ := (10*m/r) • N a
  have Uk (a : Plane) : U ((1/10:ℝ) • k a) = a := by
    simp only [U,k,smul_apply,map_smul,TN,smul_smul]
    rw [show 1/10*(10*m/r)*(r/m) = 1 by field_simp,one_smul]
  have nk (a : Plane) : ‖k a‖ ≤ 10*m^2*‖a‖/r := by
    simp only [k]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc 10*m/r*‖N a‖ ≤ 10*m/r*(m*‖a‖) := by gcongr; exact bN a
      _ = _ := by ring
  have small {a : Plane} (ha : (10*m^2+C₀*(10*m^2)^3+C₀)*‖a‖ ≤ r) : ‖k a‖ ≤ 1 := by
    refine (nk a).trans ((div_le_one hr).mpr ?_)
    have : 0 ≤ (C₀*(10*m^2)^3+C₀)*‖a‖ := by positivity
    linarith
  have e := main w cw A (r^2*G) b₁ b₂ (k a) (k b) (k h) (small ha) (small hb) (small hh)
  have sa := small ha
  have sb := small hb
  have sh := small hh
  have n₁ := norm_add_le (k h) (k a)
  have n₂ := norm_add_le (k h+k a) (k b)
  have n₃ := norm_add_le (k h) (k b)
  have n₄ := norm_add_le (k a) (k b)
  have cb {y : ℂ} (hy : ‖y‖ ≤ 4) : y ∈ closedBall (0:ℂ) 4 := mem_closedBall_zero_iff.mpr hy
  have E₁ : secondDiff w (k a) (k b) (k h) = secondDiff v a b (x+h) := by
    unfold secondDiff
    rw [val (cb (by linarith)),val (cb (by linarith)),val (cb (by linarith)),val (cb (by linarith))]
    simp only [smul_add,map_add,Uk,add_assoc]
  have E₂ : secondDiff w (k a) (k b) 0 = secondDiff v a b x := by
    unfold secondDiff
    rw [zero_add,zero_add,val (cb (by linarith)),val (cb (by linarith)),val (cb (by linarith)),val (cb (by simp))]
    simp only [smul_add,map_add,Uk,add_assoc,smul_zero,map_zero,add_zero]
  rw [E₁,E₂] at e
  refine e.trans ?_
  have q₁ : A*‖k a‖*‖k b‖*‖k h‖ ≤ (10*m^2)^3*(A*(‖a‖*‖b‖*‖h‖)/r^3) := by
    calc A*‖k a‖*‖k b‖*‖k h‖ ≤ A*(10*m^2*‖a‖/r)*(10*m^2*‖b‖/r)*(10*m^2*‖h‖/r) := by
          gcongr <;> exact nk _
      _ = _ := by ring
  have q₂ : 0 ≤ A*(‖a‖*‖b‖*‖h‖)/r^3 := by positivity
  have q₃ : 0 ≤ r^2*G := by positivity
  have q₄ : 0 ≤ C₀*(10*m^2)^3 := by positivity
  calc C₀*(A*‖k a‖*‖k b‖*‖k h‖+r^2*G) ≤ C₀*((10*m^2)^3*(A*(‖a‖*‖b‖*‖h‖)/r^3)+r^2*G) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg q₄ q₃,mul_nonneg hC₀.le q₂,mul_nonneg (by positivity : 0 ≤ 10*m^2) q₂,mul_nonneg (by positivity : 0 ≤ 10*m^2) q₃]

end SteklovLean.Realization.Assembly
