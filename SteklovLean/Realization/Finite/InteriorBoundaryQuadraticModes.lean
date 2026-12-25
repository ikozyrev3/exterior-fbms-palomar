module

public import SteklovLean.Realization.Finite.BoundaryPoleCubicRobinAllAngles
public import SteklovLean.Realization.Finite.BridgeRegularTaylor
public import SteklovLean.Realization.Finite.InteriorBoundaryRobin
public import SteklovLean.Realization.Finite.NativeLogCentreJet

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A twice differentiable scalar function whose second derivative is
bounded on an interval has a quadratic first-order remainder there. -/
theorem scalar_taylor_bound_of_second_deriv {f : ℝ → ℝ} {a b B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (hbound : ∀ x ∈ Icc a b, |deriv (deriv f) x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |f t-f a-deriv f a*(t-a)| ≤ B*(t-a)^2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl,ht.1.trans ht.2⟩
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hlip (x : ℝ) (hx : x ∈ Icc a b) : |deriv f x-deriv f a| ≤ B*(x-a) := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (s := Icc a b)
      (fun z _ => (hd.differentiable (by simp)) z)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hbound z hz)
      (convex_Icc _ _) ha hx
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] using hh
  let g : ℝ → ℝ := fun x => f x-f a-deriv f a*(x-a)
  have hg (x : ℝ) : HasDerivAt g (deriv f x-deriv f a) x := by
    have h := (((hf.differentiable (by simp)) x).hasDerivAt.sub_const (f a)).sub
      (((hasDerivAt_id x).sub_const a).const_mul (deriv f a))
    have he : ((fun z : ℝ => f z-f a) - (fun z : ℝ => deriv f a*(z-a))) = g := by
      funext z
      rfl
    simp only [id_eq] at h
    rw [he] at h
    simpa using h
  have hder (x : ℝ) (hx : x ∈ Icc a t) : ‖deriv g x‖ ≤ B*(t-a) := by
    rw [(hg x).deriv,Real.norm_eq_abs]
    have hx' : x ∈ Icc a b := ⟨hx.1,hx.2.trans ht.2⟩
    exact (hlip x hx').trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hB)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := g) (s := Icc a t) (fun x _ => (hg x).differentiableAt)
    hder (convex_Icc _ _) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa [g,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1),pow_two,mul_assoc] using h

/-- Each actual higher left-branch Green mode has a quadratic radial
remainder at the boundary, retaining its exact Robin coefficient and its
exponential decay in the distance to the source. -/
theorem interiorBoundaryLeftMode_radial_quadratic {c s b t : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hs : Real.artanh c < s)
    (hb : b < s) (ht : t ∈ Icc (Real.artanh c) b) {n : ℕ} (hn : 2 ≤ n) :
    |robinGreenLeftBranch c n s t-robinGreenLeftBranch c n s (Real.artanh c)-
      c*robinGreenLeftBranch c n s (Real.artanh c)*(t-Real.artanh c)| ≤
      ((n:ℝ)^2+2)*(40*Real.exp (-(n:ℝ)*(s-b)))*(t-Real.artanh c)^2 := by
  let B : ℝ := 40*Real.exp (-(n:ℝ)*(s-b))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hval (x : ℝ) (hx : x ∈ Icc (Real.artanh c) b) :
      |robinGreenLeftBranch c n s x| ≤ B := by
    have h := (robinGreenLeftBranch_value_deriv_decay hc hc1 hn hx.1 (hx.2.trans hb.le)).1
    apply h.trans
    dsimp [B]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hn0 : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg hn0 (show 0 ≤ b-x by linarith [hx.2])]
  have hsecond (x : ℝ) (hx : x ∈ Icc (Real.artanh c) b) :
      |deriv (deriv (robinGreenLeftBranch c n s)) x| ≤ ((n:ℝ)^2+2)*B :=
    fourierJacobi_second_deriv_bound (n:ℝ) (robinGreenLeftBranch_equation c n s x) (hval x hx)
  have hrem := scalar_taylor_bound_of_second_deriv (robinGreenLeftBranch_contDiff c n s)
    (show 0 ≤ ((n:ℝ)^2+2)*B by positivity) hsecond ht
  have hRobin := robinGreenLeftBranch_robin hc hc1 n hs
  dsimp only [radialRobin] at hRobin
  have he : deriv (robinGreenLeftBranch c n s) (Real.artanh c) =
      c*robinGreenLeftBranch c n s (Real.artanh c) := by linarith
  simpa only [he,B] using hrem

/-- Frequency-uniform quadratic Taylor estimate for a cosine mode. -/
theorem cosine_mode_first_taylor_quadratic (n φ ψ : ℝ) :
    |Real.cos (n*φ)-Real.cos (n*ψ)+(n*(φ-ψ))*Real.sin (n*ψ)| ≤ n^2*(φ-ψ)^2 := by
  have h := cosine_first_taylor_saturated (n*ψ) (n*(φ-ψ))
  have he : n*ψ+n*(φ-ψ) = n*φ := by ring
  rw [he] at h
  have hm : |n*(φ-ψ)| * min |n*(φ-ψ)| 2 ≤ |n*(φ-ψ)|^2 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left |n*(φ-ψ)| (2:ℝ)) (abs_nonneg (n*(φ-ψ)))
    nlinarith
  have hsq : |n*(φ-ψ)|^2 = n^2*(φ-ψ)^2 := by rw [sq_abs]; ring
  exact h.trans (by rw [← hsq]; exact hm)

/-- Joint radial/angular Taylor bound for each genuine higher Green mode
below an interior source. The majorant decays exponentially in frequency. -/
theorem interiorBoundaryLeftMode_joint_quadratic {c s b t φ ψ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hs : Real.artanh c < s)
    (hb : b < s) (ht : t ∈ Icc (Real.artanh c) b) {n : ℕ} (hn : 2 ≤ n) :
    |robinGreenLeftBranch c n s t*Real.cos ((n:ℝ)*φ) -
      robinGreenLeftBranch c n s (Real.artanh c)*Real.cos ((n:ℝ)*ψ) -
      c*robinGreenLeftBranch c n s (Real.artanh c)*Real.cos ((n:ℝ)*ψ)*(t-Real.artanh c) +
      (n:ℝ)*robinGreenLeftBranch c n s (Real.artanh c)*Real.sin ((n:ℝ)*ψ)*(φ-ψ)| ≤
      4*(40*Real.exp (-(n:ℝ)*(s-b)))*((n:ℝ)^2+2)*
        ((t-Real.artanh c)^2+(φ-ψ)^2) := by
  let N : ℝ := n
  let B : ℝ := 40*Real.exp (-N*(s-b))
  let d : ℝ := t-Real.artanh c
  let e : ℝ := φ-ψ
  let F : ℝ → ℝ := robinGreenLeftBranch c n s
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ d := sub_nonneg.mpr ht.1
  have hc0 : 0 ≤ c := hc.le
  have hcabs : |c| ≤ 1 := by rw [abs_of_pos hc]; linarith
  have hval : |F (Real.artanh c)| ≤ B := by
    have h := (robinGreenLeftBranch_value_deriv_decay hc hc1 hn le_rfl hs.le).1
    dsimp [F,B,N]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hn0 : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg hn0 (show 0 ≤ b-Real.artanh c by linarith [ht.1,ht.2])]
  have hr := interiorBoundaryLeftMode_radial_quadratic hc hc1 hs hb ht hn
  change |F t-F (Real.artanh c)-c*F (Real.artanh c)*d| ≤ (N^2+2)*B*d^2 at hr
  have hcos := Real.abs_cos_sub_cos_le (N*φ) (N*ψ)
  have hangle : |Real.cos (N*φ)-Real.cos (N*ψ)| ≤ N*|e| := by
    have he : N*φ-N*ψ = N*e := by dsimp [e]; ring
    rw [he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ N)] at hcos
    exact hcos
  have hTaylor := cosine_mode_first_taylor_quadratic N φ ψ
  change |Real.cos (N*φ)-Real.cos (N*ψ)+N*e*Real.sin (N*ψ)| ≤ N^2*e^2 at hTaylor
  let R := F t-F (Real.artanh c)-c*F (Real.artanh c)*d
  let T := Real.cos (N*φ)-Real.cos (N*ψ)+N*e*Real.sin (N*ψ)
  have hcosone : |Real.cos (N*φ)| ≤ 1 := Real.abs_cos_le_one _
  have hR : |R*Real.cos (N*φ)| ≤ (N^2+2)*B*d^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hcosone).trans hr
  have hT : |F (Real.artanh c)*T| ≤ B*N^2*e^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hval hTaylor (abs_nonneg _) hB
    nlinarith
  have hcross : |c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ))| ≤ B*d*N*|e| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hd]
    have hcf : |c| *|F (Real.artanh c)| ≤ B := by
      exact (mul_le_of_le_one_left (abs_nonneg _) hcabs).trans hval
    have hm1 := mul_le_mul_of_nonneg_right hcf hd
    have hm2 := mul_le_mul hm1 hangle (abs_nonneg _) (by positivity : 0 ≤ B*d)
    nlinarith
  have heq : F t*Real.cos (N*φ)-F (Real.artanh c)*Real.cos (N*ψ)-
      c*F (Real.artanh c)*Real.cos (N*ψ)*d+N*F (Real.artanh c)*Real.sin (N*ψ)*e =
      R*Real.cos (N*φ) + c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ)) +
      F (Real.artanh c)*T := by dsimp [R,T]; ring
  change |F t*Real.cos (N*φ)-F (Real.artanh c)*Real.cos (N*ψ)-
      c*F (Real.artanh c)*Real.cos (N*ψ)*d+N*F (Real.artanh c)*Real.sin (N*ψ)*e| ≤
    4*B*(N^2+2)*(d^2+e^2)
  rw [heq]
  have htri : |R*Real.cos (N*φ)+c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ))+F (Real.artanh c)*T| ≤
      |R*Real.cos (N*φ)| + |c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ))| + |F (Real.artanh c)*T| := by
    have ha := abs_add_le (R*Real.cos (N*φ)+c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ))) (F (Real.artanh c)*T)
    have hb := abs_add_le (R*Real.cos (N*φ)) (c*F (Real.artanh c)*d*(Real.cos (N*φ)-Real.cos (N*ψ)))
    linarith
  have hmix : d*N*|e| ≤ (N^2+2)*(d^2+e^2) := by
    nlinarith [sq_nonneg (N*d-|e|),sq_abs e]
  have hb' := mul_le_mul_of_nonneg_left hmix hB
  have h1 : 0 ≤ B*(N^2+2)*d^2 := by positivity
  have h2 : 0 ≤ B*(N^2+2)*e^2 := by positivity
  have h3 : B*N^2*e^2 ≤ B*(N^2+2)*e^2 := by nlinarith [mul_nonneg hB (sq_nonneg e)]
  nlinarith

/-- The complete higher-mode contribution of an interior source has a
quadratic expansion at the boundary, with its exact radial Robin jet and
an absolutely convergent tangential jet. -/
theorem interiorBoundaryHigherSeries_joint_quadratic {s b : ℝ} (hb : b < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → Real.artanh c < s →
      ∀ t φ ψ : ℝ, t ∈ Icc (Real.artanh c) b →
      |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*
          Real.sin (((k+2:ℕ):ℝ)*ψ))*(φ-ψ)| ≤
      C*((t-Real.artanh c)^2+(φ-ψ)^2) := by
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
  refine ⟨(∑' k, u k)+1,by have hh : 0 ≤ ∑' k, u k := tsum_nonneg hu0; positivity,?_⟩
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
        (∑' k, g k)*(φ-ψ)| ≤ ((∑' k, u k)+1)*q
  change |interiorBoundaryHigherSeries c s φ t-interiorBoundaryHigherSeries c s ψ (Real.artanh c)-
        c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*(t-Real.artanh c) +
        (∑' k, g k)*(φ-ψ)| ≤ (∑' k, u k)*q at hsum
  nlinarith

/-- Smooth comparison field: the complete first Green mode plus the exact
boundary first jet of all higher modes. -/
def interiorBoundarySmoothModel (c s ψ : ℝ) (w : ℝ × ℝ) : ℝ :=
  2*robinGreenLeftBranch c 1 s (Real.artanh c+w.1)*Real.cos (ψ+w.2) +
    interiorBoundaryHigherSeries c s ψ (Real.artanh c) +
    c*interiorBoundaryHigherSeries c s ψ (Real.artanh c)*w.1 -
    (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) s (Real.artanh c)*
      Real.sin (((k+2:ℕ):ℝ)*ψ))*w.2

/-- The comparison model is globally smooth in native displacement. -/
theorem interiorBoundarySmoothModel_contDiff (c s ψ : ℝ) :
    ContDiff ℝ ∞ (interiorBoundarySmoothModel c s ψ) := by
  have hF : ContDiff ℝ ∞ (fun w : ℝ × ℝ => robinGreenLeftBranch c 1 s (Real.artanh c+w.1)) :=
    (robinGreenLeftBranch_contDiff c 1 s).comp (contDiff_const.add contDiff_fst)
  unfold interiorBoundarySmoothModel
  exact ((((contDiff_const.mul hF).mul (by fun_prop)).add contDiff_const).add (by fun_prop)).sub (by fun_prop)

/-- The actual interior pole agrees with the smooth comparison model up to
quadratic order on the closed native half-disk below the pole. -/
theorem interiorPolePullback_boundary_smooth_model_quadratic {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w : ℝ × ℝ, 0 ≤ w.1 → ‖w‖ < ε →
      |interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2) -
        interiorBoundarySmoothModel c p.1.1 ψ w| ≤ C*‖w‖^2 := by
  let b := (Real.artanh c+(p.1.1:ℝ))/2
  have hab : Real.artanh c < b := by dsimp [b]; linarith [p.2]
  have hbs : b < (p.1.1:ℝ) := by dsimp [b]; linarith [p.2]
  obtain ⟨C,hC,higher⟩ := interiorBoundaryHigherSeries_joint_quadratic hbs
  refine ⟨b-Real.artanh c,2*C,by linarith,by positivity,?_⟩
  intro w hw hsmall
  have hw1 : w.1 ≤ ‖w‖ := by
    have h := norm_fst_le w
    rw [Real.norm_eq_abs,abs_of_nonneg hw] at h
    exact h
  have hw2 : |w.2| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le w
  have hT : Real.artanh c+w.1 ∈ Icc (Real.artanh c) b := ⟨by linarith,by linarith⟩
  have hR : Real.artanh c+w.1 < (p.1.1:ℝ) := lt_of_le_of_lt hT.2 hbs
  have hh := higher c hc hc1 p.2 (Real.artanh c+w.1) (ψ+w.2) ψ hT
  simp only [add_sub_cancel_left] at hh
  rw [interiorCylinderPolePullback_below_series hc hc1 p hT.1 hR (ψ+w.2)]
  have he : 2*robinGreenLeftBranch c 1 p.1.1 (Real.artanh c+w.1)*Real.cos (ψ+w.2)+
      interiorBoundaryHigherSeries c p.1.1 (ψ+w.2) (Real.artanh c+w.1)-
      interiorBoundarySmoothModel c p.1.1 ψ w =
      interiorBoundaryHigherSeries c p.1.1 (ψ+w.2) (Real.artanh c+w.1)-
      interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c)-
      c*interiorBoundaryHigherSeries c p.1.1 ψ (Real.artanh c)*w.1+
      (∑' k : ℕ, 2*((k+2:ℕ):ℝ)*robinGreenLeftBranch c (k+2) p.1.1 (Real.artanh c)*
        Real.sin (((k+2:ℕ):ℝ)*ψ))*w.2 := by dsimp [interiorBoundarySmoothModel]; ring
  rw [he]
  have hs1 : w.1^2 ≤ ‖w‖^2 := (sq_le_sq₀ hw (norm_nonneg _)).2 hw1
  have hs2 : w.2^2 ≤ ‖w‖^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg w.2) (norm_nonneg w)).2 hw2
  have hs : w.1^2+w.2^2 ≤ 2*‖w‖^2 := by linarith
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hC.le])

/-- Every original interior pole has a joint quadratic Taylor expansion at
any boundary angle, with the derivative of the explicit smooth model. -/
theorem interiorPolePullback_boundary_first_order_quadratic {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    let F : ℝ × ℝ → ℝ := fun w =>
      interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2)
    let M := interiorBoundarySmoothModel c p.1.1 ψ
    (fun w => F w-F 0-fderiv ℝ M 0 w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
      (fun w => ‖w‖^2) := by
  dsimp only
  let F : ℝ × ℝ → ℝ := fun w => interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2)
  let M := interiorBoundarySmoothModel c p.1.1 ψ
  obtain ⟨ε,C,hε,hC,hbound⟩ := interiorPolePullback_boundary_smooth_model_quadratic hc hc1 p ψ
  have hzero : F 0 = M 0 := by
    have hb := hbound (0,0) (by norm_num) (by simpa using hε)
    have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    rw [hp] at hb
    have hh : F 0-M 0 = 0 := by simpa [F,M] using hb
    exact sub_eq_zero.mp hh
  have hFM : (fun w => F w-M w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
    apply IsBigO.of_bound C
    filter_upwards [(show ∀ᶠ w in 𝓝 (0:ℝ × ℝ), w ∈ Metric.ball (0:ℝ × ℝ) ε from Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hwside
    have hw' : ‖w‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using hw
    have hb := hbound w hwside hw'
    simpa [F,M,Real.norm_eq_abs] using hb
  have hM : (fun w => M w-M 0-fderiv ℝ M 0 w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
    simpa only [sub_zero] using (BridgeScale.chart_quadratic_taylor
      ((interiorBoundarySmoothModel_contDiff c p.1.1 ψ).of_le (by simp)).contDiffAt).mono
        (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds)
  have hadd := hFM.add hM
  apply hadd.congr'
  · filter_upwards [] with w
    dsimp [F,M] at hzero ⊢
    rw [hzero]
    ring
  · filter_upwards [] with w
    simp

/-- The linear map in the interior-pole quadratic expansion is its actual
one-sided Fréchet derivative at the boundary. -/
theorem interiorPolePullback_boundary_hasFDerivWithinAt {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    HasFDerivWithinAt (fun w : ℝ × ℝ =>
      interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2))
      (fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0)
      {w : ℝ × ℝ | 0 ≤ w.1} 0 := by
  let W : ℝ × ℝ → ℝ := fun w => ‖w‖^2
  have hw0 : W 0 = 0 := by simp [W]
  have hb : ∀ᶠ w : ℝ × ℝ in 𝓝 0, |W w| ≤ (1:ℝ)*(1+|Real.log ‖w-0‖|)*‖w-0‖^2 := by
    filter_upwards [] with w
    have h : 0 ≤ |Real.log ‖w‖| * ‖w‖^2 := by positivity
    simp only [W,abs_of_nonneg (sq_nonneg ‖w‖),sub_zero,one_mul]
    nlinarith
  have hd := hasFDerivAt_zero_of_quadratic_log_bound (show (0:ℝ) ≤ 1 by norm_num) hw0 hb
  have hl : W =o[𝓝 (0:ℝ × ℝ)] (fun w => w) := by
    simpa only [hw0,sub_zero,zero_apply] using hd.isLittleO
  have hlog := hl.mono (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds)
  have ht := (interiorPolePullback_boundary_first_order_quadratic hc hc1 p ψ).trans_isLittleO hlog
  have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
  rw [hp] at ht
  exact hasFDerivWithinAt_iff_isLittleO.mpr (by simpa only [sub_zero] using ht)

/-- The native normal derivative of an interior pole at the boundary is its
actual Robin value. -/
theorem interiorBoundarySmoothModel_normal_robin {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0 (1,0) =
      c*interiorCylinderPolePullback c p (Real.artanh c) ψ := by
  let F : ℝ × ℝ → ℝ := fun w => interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2)
  let L := fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0
  have hF := interiorPolePullback_boundary_hasFDerivWithinAt hc hc1 p ψ
  change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} 0 at hF
  have hline : HasDerivWithinAt (fun t : ℝ => ((t,0):ℝ × ℝ)) (1,0) (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((t,0):ℝ × ℝ)) (Ici 0) {w : ℝ × ℝ | 0 ≤ w.1} := by
    intro t ht
    exact ht
  have hF' : HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} ((fun t : ℝ => ((t,0):ℝ × ℝ)) 0) := by
    have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} (0,0)
    rw [hp]
    exact hF
  have hcurve := hF'.comp_hasDerivWithinAt (f := fun t : ℝ => ((t,0):ℝ × ℝ)) 0 hline hm
  have hR := interiorCylinderPolePullback_hasDerivWithinAt_robin hc hc1 p ψ
  have hshift : HasDerivWithinAt (fun t : ℝ => Real.artanh c+t) 1 (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add (Real.artanh c)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => Real.artanh c+t) (Ici 0) (Ici (Real.artanh c)) := by
    intro t ht
    change 0 ≤ t at ht
    change Real.artanh c ≤ Real.artanh c+t
    linarith
  have hR' : HasDerivWithinAt (fun t => interiorCylinderPolePullback c p t ψ)
      (c*interiorCylinderPolePullback c p (Real.artanh c) ψ) (Ici (Real.artanh c))
      ((fun t : ℝ => Real.artanh c+t) 0) := by simpa using hR
  have hcurveR := hR'.comp 0 hshift hmaps
  have h1 := hcurve.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))
  have h2 := hcurveR.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))
  dsimp [F,L,Function.comp_def] at h1 h2
  simp only [add_zero,mul_one] at h1 h2
  exact h1.symm.trans h2

/-- The tangential component of the model is the actual derivative of the
interior pole's boundary trace, with no far-strip assumption. -/
theorem interiorBoundarySmoothModel_tangential_eq_boundary_deriv {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0 (0,1) =
      deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ := by
  let F : ℝ × ℝ → ℝ := fun w => interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2)
  let L := fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0
  have hF := interiorPolePullback_boundary_hasFDerivWithinAt hc hc1 p ψ
  change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} 0 at hF
  have hline : HasDerivWithinAt (fun t : ℝ => ((0,t):ℝ × ℝ)) (0,1) Set.univ 0 :=
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((0,t):ℝ × ℝ)) Set.univ {w : ℝ × ℝ | 0 ≤ w.1} := by
    intro t ht
    norm_num
  have hF' : HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} ((fun t : ℝ => ((0,t):ℝ × ℝ)) 0) := by
    have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
    change HasFDerivWithinAt F L {w : ℝ × ℝ | 0 ≤ w.1} (0,0)
    rw [hp]
    exact hF
  have hcurve := (hF'.comp_hasDerivWithinAt (f := fun t : ℝ => ((0,t):ℝ × ℝ)) 0 hline hm).hasDerivAt (by simp)
  have hshift : HasDerivAt (fun y : ℝ => y-ψ) 1 ψ := by
    simpa using (hasDerivAt_id ψ).sub_const ψ
  have hcurve' : HasDerivAt (fun t : ℝ => F (0,t)) (L (0,1)) ((fun y : ℝ => y-ψ) ψ) := by
    simpa [Function.comp_def] using hcurve
  have ht := hcurve'.comp (h := fun y : ℝ => y-ψ) ψ hshift
  have ht' : HasDerivAt (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) (L (0,1)) ψ := by
    convert ht using 1 <;> simp [F,Function.comp_def]
  exact ht'.deriv.symm

/-- The complete interior pole has an explicit quadratic first-order
expansion at the boundary with its actual Robin and tangential coefficients. -/
theorem interiorPolePullback_boundary_explicit_quadratic {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c) (ψ : ℝ) :
    (fun w : ℝ × ℝ => interiorCylinderPolePullback c p (Real.artanh c+w.1) (ψ+w.2) -
      interiorCylinderPolePullback c p (Real.artanh c) ψ -
      c*interiorCylinderPolePullback c p (Real.artanh c) ψ*w.1 -
      deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
  have h := interiorPolePullback_boundary_first_order_quadratic hc hc1 p ψ
  let L := fderiv ℝ (interiorBoundarySmoothModel c p.1.1 ψ) 0
  have h1 : L (1,0) = c*interiorCylinderPolePullback c p (Real.artanh c) ψ :=
    interiorBoundarySmoothModel_normal_robin hc hc1 p ψ
  have h2 : L (0,1) = deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ :=
    interiorBoundarySmoothModel_tangential_eq_boundary_deriv hc hc1 p ψ
  have hL (w : ℝ × ℝ) : L w = (c*interiorCylinderPolePullback c p (Real.artanh c) ψ)*w.1 +
      deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ*w.2 := by
    have hw : w = w.1 • ((1,0):ℝ × ℝ)+w.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul,h1,h2]
    simp only [smul_eq_mul]
    ring
  apply h.congr_left
  intro w
  dsimp only
  rw [hL]
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero]
  ring

end SteklovLean.Realization.Finite


