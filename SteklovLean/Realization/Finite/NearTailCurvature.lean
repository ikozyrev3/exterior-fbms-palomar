module

public import SteklovLean.Realization.Finite.GraphCurvatureLinear

@[expose] public section

/-!
# Graphs close to the exact forced tails

On the inner matching annulus the forced bridge tail, the plateau graph and every radial interpolation
between them have the form `B ± (𝔥₀ + 𝔥₁ + β·x) + error`. This file bounds the curvature of all such graphs
at once: on the ring of radius `R`, with `λ = 1 + log (R/a)` and an error of scaled size `e`,
`R² H` is at most `C ((a R² + a²) λ² + e + δ)`, where `δ` bounds the middle graph.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- Transfer of a bound on the unit ring to the ring of radius `R`. -/
theorem ring_undilate (half : Bool) {α R K s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) {f g : ℂ → ℝ}
    (hg : MemScaledHolder (matchingRing half 1) 4 α 1 g)
    (hn : scaledHolderNorm (matchingRing half 1) 4 α 1 g ≤ K)
    (h : ∀ y ∈ matchingRing half 1, f (R • y) = s*g y) :
    MemScaledHolder (matchingRing half R) 4 α R f ∧
    scaledHolderNorm (matchingRing half R) 4 α R f ≤ K*s := by
  have hu := matching_unique half hR
  have hu1 := matching_unique half one_pos
  have he : EqOn (s • g) (fun x => f (R • x)) (matchingRing half 1) := fun y hy => (h y hy).symm
  have hd := memScaledHolder_dilation_iff _ hu f hR 4 α
  rw [matching_dilate half hR] at hd
  have m := hd.mp ((hg.const_smul hu1 s).congr he)
  refine ⟨m,?_⟩
  have heq := scaledHolderNorm_dilation _ hu f hR 4 α m
  rw [matching_dilate half hR] at heq
  have he' : scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => f (R • x)) =
      scaledHolderNorm (matchingRing half 1) 4 α 1 (s • g) := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr _ _ _ _ he]
  rw [← heq,he',scaledHolderNorm_smul _ hu1 hg s,Real.norm_eq_abs,abs_of_nonneg hs,mul_comm K]
  exact mul_le_mul_of_nonneg_left hn hs

/-- The scaled size of the exact tail `𝔥₀+𝔥₁` is `a (1 + log (R/a))`. -/
theorem tail_size (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a R : ℝ, 0 < a → 0 < R → R ≤ 1 → a/R ≤ 1/8 →
      let f := fun x : ℂ => a*Real.arcosh (‖x‖/a)+sphericalTail half a x
      MemScaledHolder (matchingRing half R) 4 α R f ∧
      scaledHolderNorm (matchingRing half R) 4 α R f ≤ C*(a*lg (a/R)) := by
  let P := ℝ × ℝ × ℝ × ℝ
  let K : Set P := Icc 0 (1/8) ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let F : P × ℂ → ℝ := fun z => z.1.2.1+z.1.2.2.1*catLog z.1.1 z.2+z.1.2.2.2*corr half z.2
  have sm (p : P) (hp : p ∈ K) (z : ℂ) (hz : z ∈ matchingRing half 1) :
      ContDiffAt ℝ 5 F (p,z) := by
    have c₁ : ContDiffAt ℝ 5 (fun z : P × ℂ => catLog z.1.1 z.2) (p,z) :=
      ContDiffAt.comp (g := fun w : ℝ × ℂ => catLog w.1 w.2)
        (f := fun z : P × ℂ => (z.1.1,z.2)) (p,z) (catLog_smooth hp.1 hz)
        (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    have c₂ : ContDiffAt ℝ 5 (fun z : P × ℂ => corr half z.2) (p,z) := by
      cases half
      · exact contDiffAt_const
      · exact ContDiffAt.comp (g := fun w : ℝ × ℂ => angular w.2)
          (f := fun z : P × ℂ => (z.1.1,z.2)) (p,z) (angular_smooth (q := p.1) hz)
          (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    have l₁ : ContDiff ℝ 5 fun z : P × ℂ => z.1.2.1 := contDiff_fst.snd.fst
    have l₂ : ContDiff ℝ 5 fun z : P × ℂ => z.1.2.2.1 := contDiff_fst.snd.snd.fst
    have l₃ : ContDiff ℝ 5 fun z : P × ℂ => z.1.2.2.2 := contDiff_fst.snd.snd.snd
    exact (l₁.contDiffAt.add (l₂.contDiffAt.mul c₁)).add (l₃.contDiffAt.mul c₂)
  have h : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun x => F (p,x)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => F (p,x)) ≤ C := by
    cases half
    · simpa [matchingRing] using ring_norm hK F ha ha1 (fun p hp x hx => sm p hp x
        (by simpa [matchingRing] using hx))
    · simpa [matchingRing] using half_ring_norm hK F ha ha1 (fun p hp x hx => sm p hp x
        (by simpa [matchingRing] using hx))
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC.le,?_⟩
  intro a R hp hR hR1 hq f
  have q0 : 0 < a/R := div_pos hp hR
  obtain ⟨l1,_⟩ := lg_bounds q0 hq
  have l0 : 0 < lg (a/R) := by linarith
  have unit (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ lg (a/R)) : x/lg (a/R) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one l0).mpr h₁⟩
  obtain ⟨m,n⟩ := h (a/R,(lg (a/R)-1)/lg (a/R),1/lg (a/R),R/lg (a/R))
    ⟨⟨q0.le,hq⟩,unit _ (by linarith) (by linarith),unit _ zero_le_one l1,
      unit _ hR.le (by linarith)⟩
  refine ring_undilate half hR (by positivity) m n fun y hy => ?_
  have hy0 := ring_ne hy
  have ar : Real.arcosh (‖R • y‖/a) = (lg (a/R)-1)+catLog (a/R) y := by
    rw [show lg (a/R)-1 = Real.log (a/R)⁻¹ by unfold lg; ring,
      ← arcosh_eq q0 (by linarith [(matching_norm hy).1])]
    congr 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]; field_simp
  have sp : sphericalTail half a (R • y) = a*R*corr half y := by
    cases half
    · simp [sphericalTail,corr]
    · simp only [sphericalTail,corr,ite_true,angular]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,Complex.real_smul,Complex.arg_real_mul _ hR]
      ring
  simp only [f,F,ar,sp]
  field_simp

/-- The exact tail of a bridge with the linear part of its force profile. -/
def forcedTail (half : Bool) (a b c sign : ℝ) (B : ℝ × ℝ → ℝ) (x : ℂ) : ℝ :=
  B (x.re,x.im)+sign*(a*Real.arcosh (‖x‖/a)+sphericalTail half a x+(b*x.re+c*x.im))

section Numbers
variable {a R l e δ K C₁ C₂ C₃ C₄ : ℝ}

theorem num_size {r t η : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hK : 0 ≤ K) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hη : η ≤ (C₁+2)*t) :
    K*r+C₂*t+C₁*t ≤ (K+C₂+C₁+(C₁+1)+1)*(r+t) ∧
    K*r+C₂*t+C₁*t+η ≤ (K+C₂+C₁+(C₁+1)+1)*(r+t) := by
  have := mul_nonneg hK ht
  have := mul_nonneg h₁ hr
  have := mul_nonneg h₂ hr
  have := mul_nonneg h₁ ht
  constructor <;> linarith

theorem num_eta {ε : ℝ} (ha : 0 < a) (a1 : a ≤ 1) (hR : 0 ≤ R) (h₁ : 0 ≤ C₁) (hl : 1 ≤ l) (hea : e ≤ a)
    (aR : a ≤ ε*R) (he : ε*(C₁+2) ≤ 1) :
    e+(C₁+1)*a^2 ≤ R ∧ e+(C₁+1)*a^2 ≤ (C₁+2)*(a*l) := by
  have s : a^2 ≤ a := by nlinarith
  have h : e+(C₁+1)*a^2 ≤ (C₁+2)*a := by
    linarith [mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ C₁+1)]
  constructor
  · have h₃ := mul_le_mul_of_nonneg_left aR (by linarith : 0 ≤ C₁+2)
    have h₄ := mul_le_mul_of_nonneg_right he hR
    linarith
  · exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ha.le hl) (by linarith))

theorem num_linear {β μ : ℝ} (ha : 0 < a) (hR : 0 < R) (hR1 : R ≤ 1) (hq : a/R ≤ 1) (hl : 1 ≤ l)
    (hβ : β ≤ a) (hμ : μ = (R+a/R*l)/4) :
    β*(R^2+R*μ^2) ≤ 2*((a*R^2+a^2)*l^2) := by
  have hl2 : 1 ≤ l^2 := one_le_pow₀ hl
  have h₁ : β*(R^2+R*μ^2) ≤ a*(R^2+R*μ^2) := mul_le_mul_of_nonneg_right hβ (by positivity)
  have h₂ : μ^2 ≤ R^2+(a/R*l)^2 := by
    rw [hμ]; nlinarith [sq_nonneg (R-a/R*l),sq_nonneg R,sq_nonneg (a/R*l)]
  have h₃ : a*(R*(a/R*l)^2) = a^2*l^2*(a/R) := by field_simp
  have h₄ : a^2*l^2*(a/R) ≤ a^2*l^2 := mul_le_of_le_one_right (by positivity) hq
  have h₅ : a*(R*R^2) ≤ a*R^2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg R) hR1) ha.le
  have h₆ : a*R^2*1 ≤ a*R^2*l^2 := mul_le_mul_of_nonneg_left hl2 (by positivity)
  have h₇ : a*(R*μ^2) ≤ a*(R*(R^2+(a/R*l)^2)) := by gcongr
  have h₈ : 0 ≤ a^2*l^2 := by positivity
  linarith

theorem num_total {T : ℝ} (hl : 1 ≤ l) (ha : 0 < a) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (h₁ : 0 ≤ C₁) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) (hT : T ≤ 2*((a*R^2+a^2)*l^2)) :
    C₁*((a*R^2+a^2)*l+δ)+C₃*(e+(C₁+1)*a^2)+C₄*T ≤
      (C₁+C₃*(C₁+2)+2*C₄)*((a*R^2+a^2)*l^2+e+δ) := by
  have hl2 : 1 ≤ l^2 := one_le_pow₀ hl
  have x₁ : (a*R^2+a^2)*l ≤ (a*R^2+a^2)*l^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have x₂ : a^2 ≤ (a*R^2+a^2)*l^2 := by
    have : a^2*1 ≤ a^2*l^2 := mul_le_mul_of_nonneg_left hl2 (sq_nonneg a)
    have : 0 ≤ a*R^2*l^2 := by positivity
    linarith
  have hX : 0 ≤ (a*R^2+a^2)*l^2 := by positivity
  generalize (a*R^2+a^2)*l^2 = X at *
  have y₁ := mul_le_mul_of_nonneg_left x₁ h₁
  have y₂ : C₃*(e+(C₁+1)*a^2) ≤ C₃*((C₁+2)*(X+e)) := by
    refine mul_le_mul_of_nonneg_left ?_ h₃
    linarith [mul_le_mul_of_nonneg_left x₂ (by linarith : 0 ≤ C₁+1),mul_nonneg h₁ he]
  have y₃ := mul_le_mul_of_nonneg_left hT h₄
  have y₄ : 0 ≤ C₃*(C₁+2)*δ := by positivity
  have y₅ : 0 ≤ C₁*e := by positivity
  have y₆ : 0 ≤ C₄*(e+δ) := by positivity
  linarith
end Numbers

theorem RingBound.weaken {half : Bool} {α R A A' : ℝ} (hR : 0 < R) (hA : A ≤ A') {g : ℂ → ℝ}
    (H : RingBound half α R A g) : RingBound half α R A' g := fun x hx =>
  ⟨(H x hx).1.trans hA,fun y hy => ((H x hx).2 y hy).trans
    (mul_le_mul_of_nonneg_right hA (by positivity))⟩

theorem RingBound.nonneg {half : Bool} {α R A : ℝ} (hR : 0 < R) {g : ℂ → ℝ}
    (H : RingBound half α R A g) : 0 ≤ A := by
  have hx : ((2*R : ℝ) : ℂ) ∈ ringP half R := by
    have n : ‖((2*R : ℝ) : ℂ)‖ = 2*R := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine ⟨by rw [n]; linarith,by rw [n]; linarith,fun _ => ?_⟩
    rw [Complex.ofReal_re]; positivity
  exact (abs_nonneg _).trans (H _ hx).1

/-- **Graphs near the exact forced tail.** Every smooth graph at scaled distance `e ≤ a` from
`B ± (𝔥₀+𝔥₁+β·x)`, with `|β| ≤ U a`, satisfies
`‖R² H‖_{0,α;R} ≤ C ((a R²+a²)(1+log (R/a))² + e + δ)`, where `δ` bounds `R² H` of the middle graph. -/
theorem near_tail_curvature {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ a ρ sign b c : ℝ, 0 < a → |sign| = 1 →
      a/ε ≤ ρ → ρ ≤ ε → |b|+|c| ≤ U*a →
      ∀ B : ℝ × ℝ → ℝ, B 0 = 0 → ContDiffOn ℝ ∞ B (Metric.ball 0 (16*ρ)) →
      (∀ R, 0 < R → R ≤ ρ → MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B ∧
        scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2) →
      ∀ (R e δ : ℝ) (F : ℂ → ℝ), a/ε ≤ R → R ≤ ρ → 0 ≤ e → e ≤ a →
        ContDiffOn ℝ ∞ F (ringP half R) →
        MemScaledHolder (matchingRing half R) 4 α R
          (fun x => F x-forcedTail half a b c sign B x) →
        scaledHolderNorm (matchingRing half R) 4 α R
          (fun x => F x-forcedTail half a b c sign B x) ≤ e →
        RingBound half α R δ (fun x => R^2*graphCurv half (pull B) x) →
        RingBound half α R (C*((a*R^2+a^2)*(1+Real.log (R/a))^2+e+δ))
          (fun x => R^2*graphCurv half F x) := by
  obtain ⟨ε₀,C₁,hε₀,hC₁,tail⟩ := tail_curvature (α := α) hM (le_refl (1:ℝ)) half ha ha1
  obtain ⟨K₀,middle⟩ := middle_ring half ha ha1 hM
  obtain ⟨C₂,hC₂,size⟩ := tail_size half ha ha1
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  let S := K+C₂+C₁+(C₁+1)+1
  have hS : 1 ≤ S := by unfold S; linarith
  obtain ⟨r₁,C₃,hr₁,hC₃,stab⟩ := curvature_stability half ha ha1 (M := 4*S) (by linarith)
  obtain ⟨r₂,C₄,hr₂,hC₄,lin⟩ := curvature_linear half ha ha1 (4*S)
  let ε := min (1/(8*U)) (min ε₀ (min (1/8) (min r₁ (min r₂ (1/(C₁+2))))))
  have U0 : 0 < U := by linarith
  have hε : 0 < ε := by unfold ε; positivity
  have e₀ : ε*(8*U) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have et : ε ≤ min ε₀ (min (1/8) (min r₁ (min r₂ (1/(C₁+2))))) := min_le_right _ _
  have e₁ : ε ≤ ε₀ := et.trans (min_le_left _ _)
  have e₂ : ε ≤ 1/8 := et.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e' : ε ≤ min r₁ (min r₂ (1/(C₁+2))) := et.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e₃ : ε ≤ r₁ := e'.trans (min_le_left _ _)
  have e₄ : ε ≤ r₂ := e'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₅ : ε*(C₁+2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (e'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε,C₁+C₃*(C₁+2)+2*(C₄*U),hε,by positivity,?_⟩
  intro a ρ sign b c hp hsg haρ hρε hbc B hB0 hBs hB R e δ F haR hRρ he hea sF mF nF hδ
  have hR : 0 < R := (div_pos hp hε).trans_le haR
  have aR : a ≤ ε*R := by have := (div_le_iff₀ hε).mp haR; linarith
  have R8 : R ≤ 1/8 := hRρ.trans (hρε.trans e₂)
  have mono (t : ℝ) (h : a/ε ≤ t) : a/ε₀ ≤ t := (div_le_div_of_nonneg_left hp.le hε e₁).trans h
  have hq : a/R ≤ 1/8 := (div_le_iff₀ hR).mpr
    (aR.trans (mul_le_mul_of_nonneg_right e₂ hR.le))
  have q0 : 0 < a/R := div_pos hp hR
  obtain ⟨l1,l2⟩ := lg_bounds q0 hq
  have el : lg (a/R) = 1+Real.log (R/a) := by unfold lg; rw [inv_div]
  let l := lg (a/R)
  change 1 ≤ l at l1
  change a/R*l ≤ 2 at l2
  obtain ⟨f,w,_,hf,tl⟩ := tail a 0 ρ sign hp hsg (mono ρ haρ) (hρε.trans e₁) (by simp) B hB0 hBs hB
  obtain ⟨⟨mw,nw⟩,sf,cf⟩ := tl R (mono R haR) hRρ
  have cf := cf δ hδ
  have hu := matching_unique half hR
  -- the scaled size of the unforced tail
  obtain ⟨mb,nb⟩ := middle R B hR hB0 (hB R hR hRρ).1 (hB R hR hRρ).2
  obtain ⟨mB,nB⟩ := ring_undilate half (f := pull B) hR (sq_nonneg R) mb
    (nb.trans (le_max_left K₀ 0)) fun y _ => by field_simp
  obtain ⟨mT,nT⟩ := size a R hp hR (by linarith) hq
  obtain ⟨m₁,n₁⟩ := signed_add hu mB mT hsg
  have a1 : a ≤ 1 := aR.trans (mul_le_one₀ (by linarith) hR.le (by linarith))
  have a2 : a^2 ≤ a*l := by rw [sq]; exact mul_le_mul_of_nonneg_left (a1.trans l1) hp.le
  have hal : 0 < a*l := by positivity
  have ef : f = fun x => (pull B x+sign*(a*Real.arcosh (‖x‖/a)+sphericalTail half a x))+w x :=
    funext hf
  have mf : MemScaledHolder (matchingRing half R) 4 α R f := by rw [ef]; exact m₁.add mw hu
  have nf : scaledHolderNorm (matchingRing half R) 4 α R f ≤ K*R^2+C₂*(a*l)+C₁*(a*l) := by
    rw [ef]
    refine (add_estimate hu m₁ mw).trans (add_le_add (n₁.trans (add_le_add nB nT)) ?_)
    exact nw.trans (mul_le_mul_of_nonneg_left a2 hC₁)
  -- the remaining height
  let h := fun x => F x-forcedTail half a b c sign B x+(-1)*w x
  obtain ⟨mh,nh'⟩ := signed_add hu mF mw (show |(-1:ℝ)| = 1 by simp)
  let η := e+(C₁+1)*a^2
  have hη : 0 < η := by unfold η; positivity
  have nh : scaledHolderNorm (matchingRing half R) 4 α R h ≤ η := by
    refine (nh'.trans (add_le_add nF nw)).trans ?_
    unfold η; linarith [sq_nonneg a]
  obtain ⟨ηR,ηl⟩ := num_eta hp a1 hR.le hC₁ l1 hea aR e₅
  obtain ⟨S₁,S₂⟩ := num_size (sq_nonneg R) hal.le hK hC₁ hC₂ ηl
  let lf := fun x : ℂ => sign*b*x.re+sign*c*x.im
  have slin : ContDiff ℝ ∞ lf :=
    (contDiff_const.mul Complex.reCLM.contDiff).add (contDiff_const.mul Complex.imCLM.contDiff)
  have eF (x : ℂ) : f x+h x = F x-lf x := by
    simp only [h,forcedTail,hf,lf]; ring
  have sfh : ContDiffOn ℝ ∞ (fun x => f x+h x) (ringP half R) := by
    simp only [eF]; exact sF.sub slin.contDiffOn
  have sh : ContDiffOn ℝ ∞ h (ringP half R) := by
    have : h = fun x => (f x+h x)-f x := by ext x; ring
    rw [this]; exact sfh.sub sf
  -- slope parameter
  let μ := (R+a/R*l)/4
  have hμ : 0 < μ := by unfold μ; positivity
  have μ1 : μ ≤ 1 := by unfold μ; linarith
  have μR : 4*S*(μ*R) = S*(R^2+a*l) := by unfold μ; field_simp
  have ql : U*a ≤ a/R*l/4 := by
    have h₁ : U*a*8 ≤ a/R := by
      rw [le_div_iff₀ hR]
      have : R*(8*U) ≤ 1 := (mul_le_mul_of_nonneg_right (hRρ.trans hρε) (by positivity)).trans e₀
      calc U*a*8*R = a*(R*(8*U)) := by ring
        _ ≤ a := mul_le_of_le_one_right hp.le this
    have h₂ : a/R ≤ a/R*l := le_mul_of_one_le_right q0.le l1
    have : 0 ≤ U*a := by positivity
    linarith
  have nf' : scaledHolderNorm (matchingRing half R) 4 α R f ≤ 4*S*(μ*R) := by
    rw [μR]
    exact nf.trans S₁
  have cfh := stab R η f h hR (hRρ.trans (hρε.trans e₃)) hη ηR sf sh mf
    (nf'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hR.le μ1) (by linarith))) mh nh
  have nfh : scaledHolderNorm (matchingRing half R) 4 α R (fun x => f x+h x) ≤ 4*S*(μ*R) := by
    refine (add_estimate hu mf mh).trans ((add_le_add nf nh).trans ?_)
    rw [μR]
    exact S₂
  have sb (x : ℝ) : |sign*x| = |x| := by rw [abs_mul,hsg,one_mul]
  have cl := lin R μ (sign*b) (sign*c) (fun x => f x+h x) hR (hRρ.trans (hρε.trans e₄)) hμ μ1
    (by rw [sb,sb]; unfold μ; linarith) sfh (mf.add mh hu) nfh
  rw [sb,sb] at cl
  have eF' : (fun y : ℂ => f y+h y+(sign*b*y.re+sign*c*y.im)) = F := by
    ext y
    rw [eF]; simp only [lf]; ring
  rw [eF'] at cl
  have tot := ringBound_of_stability (ringBound_of_stability cf cfh) cl
  refine tot.weaken hR ?_
  rw [← el]
  refine le_trans (add_le_add_right ?_ _) (num_total (C₄ := C₄*U) l1 hp he (hδ.nonneg hR) hC₁ hC₃
    (by positivity) (num_linear hp hR (by linarith) (by linarith) l1 (le_refl a) rfl))
  rw [mul_assoc C₄]
  refine mul_le_mul_of_nonneg_left ?_ hC₄
  rw [← mul_assoc U]
  exact mul_le_mul_of_nonneg_right hbc (by positivity)

end SteklovLean.Realization.Finite.BridgeTail
