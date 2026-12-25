module

public import SteklovLean.Realization.Finite.RingBlend
public import SteklovLean.Realization.Finite.RingJet

@[expose] public section

/-!
# The inner matching annulus

The forced bridge tail `B ± (𝔥₀+𝔥₁+β·x) + E` and the plateau graph `B ± v`, where `v` has the
logarithmic expansion of the half gap, are both close to the exact tail. Their radial interpolations
therefore have normalized curvature of the size stated in the proof of the initial error.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- A radial interpolation between two functions of scaled size `e` has scaled size `C e`. -/
theorem blend_size (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R e : ℝ) (f g : ℂ → ℝ), 0 < R →
      MemScaledHolder (matchingRing half R) 4 α R f → scaledHolderNorm (matchingRing half R) 4 α R f ≤ e →
      MemScaledHolder (matchingRing half R) 4 α R g → scaledHolderNorm (matchingRing half R) 4 α R g ≤ e →
      MemScaledHolder (matchingRing half R) 4 α R (physicalPregluingBlend (p*R) (q*R) f g) ∧
      scaledHolderNorm (matchingRing half R) 4 α R (physicalPregluingBlend (p*R) (q*R) f g) ≤ C*e := by
  obtain ⟨W,hW,w⟩ := weight_ring half 4 ha ha1 p q
  let P := (chartProductConstant 4 : ℝ)*4^(4+1)*4^(4+1)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨1+P*W*2,by have : 0 ≤ P*W*2 := by positivity
                     linarith,?_⟩
  intro R e f g hR mf nf mg ng
  have hu := matching_unique half hR
  obtain ⟨mw,nw⟩ := w R hR
  obtain ⟨md,nd⟩ := signed_add hu mf mg (show |(-1:ℝ)| = 1 by simp)
  obtain ⟨mp,np⟩ := ring_mul half hR 4 mw md
  have eq : physicalPregluingBlend (p*R) (q*R) f g =
      fun x => g x+physicalPregluingWeight (p*R) (q*R) x*(f x+(-1)*g x) := by
    ext x; simp only [physicalPregluingBlend]; ring
  rw [eq]
  refine ⟨mg.add mp hu,(add_estimate hu mg mp).trans ?_⟩
  have h₀ := scaledHolderNorm_nonneg (matchingRing half R) 4 α R (fun x => f x+(-1)*g x)
  have nd' := nd.trans (add_le_add nf ng)
  have : scaledHolderNorm (matchingRing half R) 4 α R
      (fun x => physicalPregluingWeight (p*R) (q*R) x*(f x+(-1)*g x)) ≤ P*W*(e+e) := by
    refine np.trans ?_
    change P*_*_ ≤ _
    gcongr
  linarith

/-- **The inner matching annulus.** Let `|β| ≤ U a`, let the bridge tail be `B ± (𝔥₀+𝔥₁+β·x) + E` and the plateau
graph `B ± v` with `v = a log (2r/a) + 𝔥₁ + β·x + Q`, where `E` and `Q` have scaled size at most `e` on
the ring of radius `R`. Then the tail, the plateau graph and their radial interpolation satisfy
`‖R² H‖_{0,α;R} ≤ C ((a R²+a²)(1+log (R/a))² + e + a³/R² + δ)`. -/
theorem inner_annulus {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool) (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ a ρ sign b c : ℝ, 0 < a → |sign| = 1 →
      a/ε ≤ ρ → ρ ≤ ε → |b|+|c| ≤ U*a →
      ∀ B : ℝ × ℝ → ℝ, B 0 = 0 → ContDiffOn ℝ ∞ B (Metric.ball 0 (16*ρ)) →
      (∀ R, 0 < R → R ≤ ρ → MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B ∧
        scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2) →
      ∀ (R e δ : ℝ) (E v : ℂ → ℝ), a/ε ≤ R → R ≤ ρ → 0 ≤ e → e+a^3/R^2 ≤ ε*a →
        ContDiffOn ℝ ∞ (fun x => forcedTail half a b c sign B x+E x) (ringP half R) →
        ContDiffOn ℝ ∞ v (ringP half R) →
        MemScaledHolder (matchingRing half R) 4 α R E →
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ e →
        MemScaledHolder (matchingRing half R) 4 α R (fun x => v x-(articleCatenoidLogTail a ‖x‖+
          sphericalTail half a x+(b*x.re+c*x.im))) →
        scaledHolderNorm (matchingRing half R) 4 α R (fun x => v x-(articleCatenoidLogTail a ‖x‖+
          sphericalTail half a x+(b*x.re+c*x.im))) ≤ e →
        RingBound half α R δ (fun x => R^2*graphCurv half (pull B) x) →
        let F := fun x => forcedTail half a b c sign B x+E x
        let G := fun x : ℂ => pull B x+sign*v x
        let S := C*((a*R^2+a^2)*(1+Real.log (R/a))^2+e+a^3/R^2+δ)
        RingBound half α R S (fun x => R^2*graphCurv half F x) ∧
        RingBound half α R S (fun x => R^2*graphCurv half G x) ∧
        RingBound half α R S
          (fun x => R^2*graphCurv half (physicalPregluingBlend (p*R) (q*R) F G) x) ∧
        ringJet half R (physicalPregluingBlend (p*R) (q*R) F G) := by
  obtain ⟨ε₃,hε₃,slope⟩ := tail_jet hM hU half ha ha1
  obtain ⟨ε₀,C₀,hε₀,hC₀,near⟩ := near_tail_curvature hM hU half ha ha1
  obtain ⟨L,hL,logt⟩ := log_tail_bound ha ha1 half
  obtain ⟨P,hP,bs⟩ := blend_size half ha ha1 p q
  let D := P*(1+L)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hP (by linarith)
  let ε := min (min ε₀ ε₃) (min (1/2) D⁻¹)
  have hε : 0 < ε := by unfold ε; positivity
  have e₁ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have e₄ : ε ≤ ε₃ := (min_le_left _ _).trans (min_le_right _ _)
  have e₂ : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have e₃ : D*ε ≤ 1 := by
    have : ε ≤ D⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    calc D*ε ≤ D*D⁻¹ := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  refine ⟨ε,C₀*D,hε,by positivity,?_⟩
  intro a ρ sign b c hp hsg haρ hρε hbc B hB0 hBs hB R e δ E v haR hRρ he small sF sv mE nE mQ nQ hδ
    F G S
  have hR : 0 < R := (div_pos hp hε).trans_le haR
  have mono (t : ℝ) (h : a/ε ≤ t) : a/ε₀ ≤ t := (div_le_div_of_nonneg_left hp.le hε e₁).trans h
  have hu := matching_unique half hR
  let s := e+a^3/R^2
  have hs : 0 ≤ s := by positivity
  have hq : a/R ≤ 1/2 := by
    rw [div_le_iff₀ hR]
    have := (div_le_iff₀ hε).mp haR
    nlinarith
  obtain ⟨ml,nl⟩ := logt a R hp hR hq
  have mv := mQ.add ml hu
  have nv := add_estimate hu mQ ml
  let T := forcedTail half a b c sign B
  have Dsa : D*s ≤ a := by
    calc D*s ≤ D*(ε*a) := mul_le_mul_of_nonneg_left small (by linarith)
      _ = D*ε*a := by ring
      _ ≤ a := mul_le_of_le_one_left hp.le e₃
  have base {X : ℂ → ℝ} (sX : ContDiffOn ℝ ∞ X (ringP half R))
      (mX : MemScaledHolder (matchingRing half R) 4 α R (fun x => X x-T x))
      (nX : scaledHolderNorm (matchingRing half R) 4 α R (fun x => X x-T x) ≤ D*s) :
      RingBound half α R S (fun x => R^2*graphCurv half X x) := by
    refine (near a ρ sign b c hp hsg (mono ρ haρ) (hρε.trans e₁) hbc B hB0 hBs hB R (D*s) δ X
      (mono R haR) hRρ (by positivity) Dsa sX mX nX hδ).weaken hR ?_
    · have hd := hδ.nonneg hR
      have hX : 0 ≤ (a*R^2+a^2)*(1+Real.log (R/a))^2 := by positivity
      change _ ≤ C₀*D*(_+e+a^3/R^2+δ)
      rw [mul_assoc C₀ D]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      have := mul_le_mul_of_nonneg_right hD (add_nonneg hX hd)
      change _+D*(e+a^3/R^2)+δ ≤ _
      linarith
  have eF : (fun x => F x-T x) = E := by ext x; simp [F,T]
  have eG : (fun x => G x-T x) = fun x => sign*((v x-(articleCatenoidLogTail a ‖x‖+
      sphericalTail half a x+(b*x.re+c*x.im)))+
      (articleCatenoidLogTail a ‖x‖-articleCatenoidTail a ‖x‖)) := by
    ext x; simp only [G,T,forcedTail,pull,articleCatenoidTail]; ring
  have mG : MemScaledHolder (matchingRing half R) 4 α R (fun x => G x-T x) := by
    rw [eG]; exact mv.const_smul hu sign
  have nG : scaledHolderNorm (matchingRing half R) 4 α R (fun x => G x-T x) ≤ (1+L)*s := by
    rw [eG]
    refine (scaledHolderNorm_smul _ hu mv sign).le.trans ?_
    rw [Real.norm_eq_abs,hsg,one_mul]
    refine nv.trans ((add_le_add nQ nl).trans ?_)
    have : 0 ≤ L*e := by positivity
    have : 0 ≤ a^3/R^2 := by positivity
    rw [mul_div_assoc]
    change _ ≤ (1+L)*(e+a^3/R^2)
    linarith
  have nF : scaledHolderNorm (matchingRing half R) 4 α R (fun x => F x-T x) ≤ (1+L)*s := by
    rw [eF]
    have : 0 ≤ L*s := by positivity
    have : 0 ≤ a^3/R^2 := by positivity
    change _ ≤ (1+L)*(e+a^3/R^2)
    linarith
  have mF : MemScaledHolder (matchingRing half R) 4 α R (fun x => F x-T x) := by rw [eF]; exact mE
  have up : (1+L)*s ≤ D*s := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hP
  have spull : ContDiffOn ℝ ∞ (pull B) (ringP half R) := by
    have : ContDiff ℝ ∞ fun z : ℂ => (z.re,z.im) :=
      Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    refine hBs.comp this.contDiffOn fun x hx => ?_
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have := hx.2.1
    exact max_lt ((Complex.abs_re_le_norm x).trans_lt (by linarith))
      ((Complex.abs_im_le_norm x).trans_lt (by linarith))
  have sG : ContDiffOn ℝ ∞ G (ringP half R) := spull.add (contDiffOn_const.mul sv)
  refine ⟨base sF mF (nF.trans up),base sG mG (nG.trans up),?_⟩
  obtain ⟨m,n⟩ := bs R ((1+L)*s) _ _ hR mF nF mG nG
  have eB : (fun x => physicalPregluingBlend (p*R) (q*R) F G x-T x) =
      physicalPregluingBlend (p*R) (q*R) (fun x => F x-T x) (fun x => G x-T x) := by
    ext x; simp only [physicalPregluingBlend]; ring
  rw [← eB] at m n
  have n' := n.trans (show P*((1+L)*s) ≤ D*s from le_of_eq (by simp only [D]; ring))
  have sb := physicalPregluingBlend_smooth (p*R) (q*R) sF sG
  obtain ⟨mB,nB⟩ := hB R hR hRρ
  exact ⟨base sb m n',slope a R sign b c (D*s) hp hsg ((div_le_div_of_nonneg_left hp.le hε e₄).trans haR)
    ((hRρ.trans hρε).trans e₄) hbc B hB0 mB nB _ Dsa sb m n'⟩

end SteklovLean.Realization.Finite.BridgeTail
