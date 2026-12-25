module

public import SteklovLean.Realization.Analytic.FilledFullGreenKernel

@[expose] public section

/-! Separate the explicit logarithmic diagonal singularity of the full filled
Green kernel from its remaining modes. The remainder descends from real angle
lifts to the quotient circle, where it is jointly continuous. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck

def filledGreenLogRegularPart (c d a t s θ : ℝ) : ℝ :=
  filledZeroGreen c d a t s+
    2*filledFirstGreen c a t s*Real.cos θ+
    2*filledGreenAngularRemainder c d a t s (θ : AddCircle (2*Real.pi))+
    Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖+
    (Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ

theorem filledComplexExp_pair_add_int_period {x θ : ℝ} (n : ℤ) :
    Complex.exp (⟨x, θ+n*(2*Real.pi)⟩ : ℂ) =
      Complex.exp (⟨x,θ⟩ : ℂ) := by
  have harg : (⟨x, θ+n*(2*Real.pi)⟩ : ℂ) =
      (⟨x,θ⟩ : ℂ)+Complex.ofReal (n*(2*Real.pi))*Complex.I := by
    apply Complex.ext <;> simp
  rw [harg, Complex.exp_add]
  have hperiodic : Complex.exp (Complex.ofReal (n*(2*Real.pi))*Complex.I)=1 := by
    have h := Complex.exp_mul_I_periodic.int_mul n (0:ℝ)
    simpa using h
  rw [hperiodic, mul_one]

theorem filledGreenLogRegularPart_add_int_period
    (c d a t s θ : ℝ) (n : ℤ) :
    filledGreenLogRegularPart c d a t s (θ+n*(2*Real.pi)) =
      filledGreenLogRegularPart c d a t s θ := by
  unfold filledGreenLogRegularPart
  have hcircle : ((θ+n*(2*Real.pi) : ℝ) : AddCircle (2*Real.pi)) =
      (θ : AddCircle (2*Real.pi)) := by simp
  rw [hcircle, Real.cos_add_int_mul_two_pi,
    filledComplexExp_pair_add_int_period]

theorem filledGreenLogRegularPart_periodic (c d a t s : ℝ) :
    Function.Periodic (fun θ : ℝ => filledGreenLogRegularPart c d a t s θ)
      (2*Real.pi) := by
  intro θ
  simpa using filledGreenLogRegularPart_add_int_period c d a t s θ (1:ℤ)

noncomputable def filledGreenLogRegularPartOnCircle (c d a t s : ℝ) :
    AddCircle (2*Real.pi) → ℝ :=
  (filledGreenLogRegularPart_periodic c d a t s).lift

@[simp] theorem filledGreenLogRegularPartOnCircle_coe
    (c d a t s θ : ℝ) :
    filledGreenLogRegularPartOnCircle c d a t s (θ : AddCircle (2*Real.pi)) =
      filledGreenLogRegularPart c d a t s θ :=
  Function.Periodic.lift_coe (filledGreenLogRegularPart_periodic c d a t s) θ

def filledGreenLogSingularReal (t s θ : ℝ) : ℝ :=
  Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖

theorem filledGreenLogSingularReal_add_int_period (t s θ : ℝ) (n : ℤ) :
    filledGreenLogSingularReal t s (θ+n*(2*Real.pi)) =
      filledGreenLogSingularReal t s θ := by
  unfold filledGreenLogSingularReal
  rw [filledComplexExp_pair_add_int_period]

theorem filledGreenLogSingularReal_periodic (t s : ℝ) :
    Function.Periodic (fun θ : ℝ => filledGreenLogSingularReal t s θ)
      (2*Real.pi) := by
  intro θ
  simpa using filledGreenLogSingularReal_add_int_period t s θ (1:ℤ)

noncomputable def filledGreenLogSingularOnCircle (t s : ℝ) :
    AddCircle (2*Real.pi) → ℝ :=
  (filledGreenLogSingularReal_periodic t s).lift

@[simp] theorem filledGreenLogSingularOnCircle_coe (t s θ : ℝ) :
    filledGreenLogSingularOnCircle t s (θ : AddCircle (2*Real.pi)) =
      filledGreenLogSingularReal t s θ :=
  Function.Periodic.lift_coe (filledGreenLogSingularReal_periodic t s) θ

theorem filledFullGreenKernel_log_singular_decomposition {c d a t s θ : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) (ht : a≤t) (hs : a≤s)
    (hts : t≠s) :
    filledFullGreenKernel c d a t s (θ : AddCircle (2*Real.pi)) 0 =
      (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
        filledGreenLogRegularPart c d a t s θ)/(2*Real.pi) := by
  have hhigh := hasSum_filledHigherGreen_log_decomposition hc hc1 hd ht hs hts θ
  have hsum :
      (∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
        circleCosine (2*Real.pi) (n+2) ((θ : AddCircle (2*Real.pi))-0)) =
      filledGreenAngularRemainder c d a t s (θ : AddCircle (2*Real.pi))+
        (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
          Real.log ‖1-Complex.exp (⟨-(t+s-2*a),θ⟩ : ℂ)‖+
          (Real.exp (-|t-s|)+Real.exp (-(t+s-2*a)))*Real.cos θ)/2 := by
    calc
      _ = ∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t s*
          Real.cos (((n+2 : ℕ) : ℝ)*θ) := by
            apply tsum_congr
            intro n
            rw [sub_zero]
            have hcos := circleCosine_nat_real (n+2) θ
            simp only [Nat.cast_add, Nat.cast_ofNat] at hcos ⊢
            rw [hcos]
      _ = _ := hhigh.tsum_eq
  unfold filledFullGreenKernel
  rw [show circleCosine (2*Real.pi) 1 ((θ : AddCircle (2*Real.pi))-0)=Real.cos θ by
      rw [sub_zero]
      have hcos := circleCosine_nat_real (1:ℕ) θ
      simpa only [Nat.cast_one, one_mul] using hcos, hsum]
  unfold filledGreenLogRegularPart
  ring

theorem continuous_filledGreenLogRegularPart {c d a : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) :
    Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      filledGreenLogRegularPart c d a p.1.1 p.1.2 p.2) := by
  let toClosed (p : (Set.Ici a×Set.Ioi a)×ℝ) : (Set.Ici a×Set.Ici a)×AddCircle (2*Real.pi) :=
    ((⟨(p.1.1 : ℝ), p.1.1.property⟩,
      ⟨(p.1.2 : ℝ), by change a≤(p.1.2:ℝ); exact le_of_lt p.1.2.property⟩),
      (p.2 : AddCircle (2*Real.pi)))
  have hmap : Continuous toClosed := by fun_prop
  have hrem := (continuous_filledGreenAngularRemainder_joint hc hc1 hd).comp hmap
  have hargEq (p : (Set.Ici a×Set.Ioi a)×ℝ) :
      (⟨-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a),p.2⟩ : ℂ) =
        Complex.ofReal (-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a))+Complex.ofReal p.2*Complex.I := by
    apply Complex.ext <;> simp
  have hnormAux : Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      ‖(1:ℂ)-Complex.exp
        (Complex.ofReal (-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a))+Complex.ofReal p.2*Complex.I)‖) := by
    fun_prop
  have hnorm : Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      ‖(1:ℂ)-Complex.exp (⟨-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a),p.2⟩ : ℂ)‖) := by
    convert hnormAux using 1
    funext p
    rw [hargEq]
  have hpositive (p : (Set.Ici a×Set.Ioi a)×ℝ) :
      0 < ‖(1:ℂ)-Complex.exp (⟨-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a),p.2⟩ : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have htime : 0 < (p.1.1:ℝ)+(p.1.2:ℝ)-2*a := by
      have h1 : a≤(p.1.1:ℝ) := p.1.1.property
      have h2 : a<(p.1.2:ℝ) := p.1.2.property
      linarith
    have hnormEq := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp he)
    have hexp : Real.exp (-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    rw [norm_one, Complex.norm_exp] at hnormEq
    exact (ne_of_lt hexp) hnormEq.symm
  have hlog : Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      Real.log ‖(1:ℂ)-Complex.exp (⟨-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a),p.2⟩ : ℂ)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ContinuousAt.comp (f := fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      ‖(1:ℂ)-Complex.exp (⟨-((p.1.1:ℝ)+(p.1.2:ℝ)-2*a),p.2⟩ : ℂ)‖)
      (g := Real.log) (x := p) (Real.continuousAt_log (ne_of_gt (hpositive p)))
      (Continuous.continuousAt hnorm (x := p))
  have hzero : Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      filledZeroGreen c d a p.1.1 p.1.2) := by
    have hz : Continuous zeroField := continuous_filledZeroField
    have hr : Continuous (filledRadialField c d a) := continuous_filledRadialField c d a
    unfold filledZeroGreen
    fun_prop
  have hfirst : Continuous (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      filledFirstGreen c a p.1.1 p.1.2) := by
    have hRobin : Continuous (filledFirstRobin c a) := continuous_filledFirstRobin c a
    have hfield : Continuous firstField :=
      continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_firstField t).continuousAt)
    unfold filledFirstGreen
    fun_prop
  unfold filledGreenLogRegularPart
  fun_prop

theorem continuous_filledGreenLogRegularPartOnCircle_joint {c d a : ℝ}
    (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2) :
    Continuous (fun p : (Set.Ici a×Set.Ioi a)×AddCircle (2*Real.pi) =>
      filledGreenLogRegularPartOnCircle c d a p.1.1 p.1.2 p.2) := by
  let q : ((Set.Ici a×Set.Ioi a)×ℝ) →
      ((Set.Ici a×Set.Ioi a)×AddCircle (2*Real.pi)) :=
    fun p => (p.1,(p.2 : AddCircle (2*Real.pi)))
  let f : ((Set.Ici a×Set.Ioi a)×AddCircle (2*Real.pi)) → ℝ :=
    fun p => filledGreenLogRegularPartOnCircle c d a p.1.1 p.1.2 p.2
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk :
        IsOpenQuotientMap (QuotientAddGroup.mk : ℝ → AddCircle (2*Real.pi)))).isQuotientMap
  have hcomp : f ∘ q = (fun p : (Set.Ici a×Set.Ioi a)×ℝ =>
      filledGreenLogRegularPart c d a p.1.1 p.1.2 p.2) := by
    funext p
    simp [f, q, filledGreenLogRegularPartOnCircle_coe]
  change Continuous f
  rw [hq.continuous_iff, hcomp]
  exact continuous_filledGreenLogRegularPart hc hc1 hd

theorem exists_filledFullGreenKernel_log_singular_decomposition
    {c d a t s : ℝ} (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2)
    (ht : a≤t) (hs : a≤s) (hts : t≠s) (ψ : AddCircle (2*Real.pi)) :
    ∃ θ : ℝ, (θ : AddCircle (2*Real.pi))=ψ ∧
      filledFullGreenKernel c d a t s ψ 0 =
        (Real.log ‖1-Complex.exp (⟨-|t-s|,θ⟩ : ℂ)‖+
          filledGreenLogRegularPart c d a t s θ)/(2*Real.pi) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  exact ⟨θ, rfl, filledFullGreenKernel_log_singular_decomposition hc hc1 hd ht hs hts⟩

theorem exists_filledFullGreenKernel_pair_log_singular_decomposition
    {c d a t s : ℝ} (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2)
    (ht : a≤t) (hs : a≤s) (hts : t≠s)
    (θ φ : AddCircle (2*Real.pi)) :
    ∃ ψ : ℝ, (ψ : AddCircle (2*Real.pi))=θ-φ ∧
      filledFullGreenKernel c d a t s θ φ =
        (Real.log ‖1-Complex.exp (⟨-|t-s|,ψ⟩ : ℂ)‖+
          filledGreenLogRegularPart c d a t s ψ)/(2*Real.pi) := by
  obtain ⟨ψ, hψ, hdecomp⟩ :=
    exists_filledFullGreenKernel_log_singular_decomposition hc hc1 hd ht hs hts (θ-φ)
  refine ⟨ψ, hψ, ?_⟩
  have hkernel : filledFullGreenKernel c d a t s θ φ=
      filledFullGreenKernel c d a t s (θ-φ) 0 := by
    unfold filledFullGreenKernel
    simp only [sub_zero]
  rw [hkernel]
  exact hdecomp

theorem filledFullGreenKernel_log_singular_decomposition_circle
    {c d a t s : ℝ} (hc : 1/2≤c) (hc1 : c≤1) (hd : d≤1/2)
    (ht : a≤t) (hs : a≤s) (hts : t≠s)
    (θ φ : AddCircle (2*Real.pi)) :
    filledFullGreenKernel c d a t s θ φ =
      (filledGreenLogSingularOnCircle t s (θ-φ)+
        filledGreenLogRegularPartOnCircle c d a t s (θ-φ))/(2*Real.pi) := by
  obtain ⟨ψ,hψ,hdecomp⟩ :=
    exists_filledFullGreenKernel_pair_log_singular_decomposition hc hc1 hd ht hs hts θ φ
  rw [← hψ, filledGreenLogSingularOnCircle_coe,
    filledGreenLogRegularPartOnCircle_coe]
  exact hdecomp

end Steklov.Realization.Analytic
