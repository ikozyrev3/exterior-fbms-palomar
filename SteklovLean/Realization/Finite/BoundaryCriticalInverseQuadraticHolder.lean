module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseHolder
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost
public import SteklovLean.Realization.Finite.TaylorHessianNorm

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- The genuine critical-branch physical inverse, after its actual affine
first jet is subtracted, has a quadratic scaled Hölder norm on a common
physical ball. Both radius and constant are uniform in the branch parameter
and all boundary angles, for every fixed finite order. -/
theorem criticalBranch_physical_inverse_centered_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      W 0 = 0 ∧ fderiv ℝ W 0 = c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (centeredAffineRemainder W) ∧
        scaledHolderNorm (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (centeredAffineRemainder W) ≤ C*ρ^2 := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hW⟩ := criticalBranch_physical_inverse_uniform_quadratic (k+4)
  let δ := min δ₀ 1
  let A := ((k:ℝ)+2+(2:ℝ)^(1-α))*B
  let C := 27*A
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hzero := hW d hd hdhalf φ (0:ℝ × ℝ) (Metric.mem_closedBall_self hδ₀.le)
  have hW0 : W 0 = 0 := by
    apply norm_eq_zero.mp
    have hh : ‖W 0‖ ≤ 4*‖(0:ℝ × ℝ)‖ := hzero.2.2.2.2.1
    simpa using hh
  let Q := fun x : ℝ × ℝ => c • W x-x
  have hQ0 : Q 0 = 0 := by simp [Q,hW0]
  have hQsmall : ∀ x ∈ Metric.ball (0:ℝ × ℝ) δ₀, ‖Q x‖ ≤ B*‖x‖^2 := by
    intro x hx
    exact (hW d hd hdhalf φ x (Metric.ball_subset_closedBall hx)).2.2.2.2.2.1
  have hQlittle : (fun x => Q x-Q 0-(0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x-0)) =o[𝓝 0]
      (fun x : ℝ × ℝ => x-0) := by
    rw [Asymptotics.isLittleO_iff]
    intro η hη
    filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (lt_min hδ₀ (div_pos hη (by positivity : 0 < B+1)))] with x hx
    have hxnorm : ‖x‖ < min δ₀ (η/(B+1)) := by simpa [Metric.mem_ball,dist_zero_right] using hx
    have hb := hQsmall x (by simpa [Metric.mem_ball,dist_zero_right] using hxnorm.trans_le (min_le_left _ _))
    have hxbound : ‖x‖ < η/(B+1) := hxnorm.trans_le (min_le_right _ _)
    have hm : B*‖x‖ ≤ η := by
      have hh := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hxbound
      nlinarith [norm_nonneg x]
    simp only [hQ0,sub_zero,zero_apply]
    exact hb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (norm_nonneg x)])
  have hQder : HasFDerivAt Q (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 :=
    hasFDerivAt_iff_isLittleO.mpr hQlittle
  have hWd : DifferentiableAt ℝ W 0 := hzero.2.1.differentiableAt (by norm_num)
  have hcalc : HasFDerivAt Q (c • fderiv ℝ W 0-ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    exact (hWd.hasFDerivAt.const_smul c).sub (hasFDerivAt_id 0)
  have hlin : c • fderiv ℝ W 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    sub_eq_zero.mp (hcalc.unique hQder)
  have hWder : fderiv ℝ W 0 = c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hh := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => c⁻¹ • f) hlin
    simpa [smul_smul,hc.ne'] using hh
  refine ⟨hW0,hWder,?_,?_⟩
  · intro x hx
    have hh := hW d hd hdhalf φ x ((Metric.closedBall_subset_closedBall hδ₀') hx)
    exact ⟨hh.1,hh.2.2.1,hh.2.2.2.2.1⟩
  intro ρ hρ hρδ
  let T := Metric.ball (0:ℝ × ℝ) ρ
  have hsub : T ⊆ Metric.closedBall (0:ℝ × ℝ) δ₀ := by
    exact (Metric.ball_subset_closedBall : T ⊆ Metric.closedBall 0 ρ).trans
      (Metric.closedBall_subset_closedBall (hρδ.le.trans hδ₀'))
  have h0 : (0:ℝ × ℝ) ∈ T := Metric.mem_ball_self hρ
  have hdiam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*ρ := by
    intro x hx y hy
    have hh := dist_triangle x (0:ℝ × ℝ) y
    rw [dist_comm (0:ℝ × ℝ) y] at hh
    change dist x 0 < ρ at hx
    change dist y 0 < ρ at hy
    linarith
  have hr1 : ρ ≤ 1 := (hρδ.trans_le hδ1).le
  have hp (x : ℝ × ℝ) (hx : x ∈ T) : ContDiffAt ℝ (k+4) W x ∧
      ∀ j ≤ k+4, ‖iteratedFDeriv ℝ j W x‖ ≤ B := by
    have hh := hW d hd hdhalf φ x (hsub hx)
    exact ⟨hh.2.1,hh.2.2.2.2.2.2⟩
  have hhess (x : ℝ × ℝ) (hx : x ∈ T) :
      ContDiffAt ℝ ((k+1)+1) (fderiv ℝ (fderiv ℝ W)) x := by
    have h1 : ContDiffAt ℝ (k+3) (fderiv ℝ W) x :=
      (hp x hx).1.fderiv_right (by exact_mod_cast (show k+3+1 ≤ k+4 by omega))
    exact h1.fderiv_right (by exact_mod_cast (show (k+1)+1+1 ≤ k+3 by omega))
  have hjets : ∀ j ≤ (k+1)+1, ∀ x ∈ T,
      ρ^j*‖iteratedFDerivWithin ℝ j (fderiv ℝ (fderiv ℝ W)) T x‖ ≤ B := by
    intro j hj x hx
    rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx,
      norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    have hj' : j+1+1 ≤ k+4 := by omega
    have hjet := (hp x hx).2 (j+1+1) hj'
    have hpow : ρ^j ≤ 1 := pow_le_one₀ hρ.le hr1
    exact (mul_le_mul hpow hjet (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hhu : ContDiffOn ℝ ((k+1)+1) (fderiv ℝ (fderiv ℝ W)) T :=
    fun x hx => (hhess x hx).contDiffWithinAt
  have hholder := scaled_holder_from_jets_uniform (k := k+1)
    (convex_ball (0:ℝ × ℝ) ρ) Metric.isOpen_ball hα hα1 hρ hB.le hdiam hhu hjets
  have hhN : scaledHolderNorm T (k+1) α ρ (fderiv ℝ (fderiv ℝ W)) ≤ A := by
    convert hholder.2 using 1
    dsimp [A]
    push_cast
    ring
  have hdiff : DifferentiableOn ℝ W T := fun x hx =>
    ((hp x hx).1.differentiableAt (by norm_num)).differentiableWithinAt
  have hdiff' : DifferentiableOn ℝ (fderiv ℝ W) T := by
    intro x hx
    exact (((hp x hx).1.fderiv_right (m := 1) (by exact_mod_cast (show 2 ≤ k+4 by omega))).differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨hm,hn⟩ := centeredAffineRemainder_scaled_bound Metric.isOpen_ball
    (convex_ball _ _) h0 hα hα1 hρ hA.le hdiam W hdiff hdiff' hholder.1 hhN
  refine ⟨hm.of_order_le (by omega : k ≤ k+3) (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn (by positivity : 0 < 2*ρ) hdiam,?_⟩
  have hlo := hm.norm_lower_order_le_three (by omega : k < k+3)
    (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn hdiam
  exact hlo.trans (by dsimp [C]; nlinarith [hn])

/-- The literal normalized inverse-chart error `c W(x)-x` has the same
uniform quadratic scaled Hölder bound on the entire physical ball. -/
theorem criticalBranch_physical_inverse_deviation_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (fun x => c • W x-x) ∧
        scaledHolderNorm (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (fun x => c • W x-x) ≤ C*ρ^2 := by
  obtain ⟨r,δ,C,hr,hδ,hC,hbound⟩ := criticalBranch_physical_inverse_centered_scaled_holder k hα hα1
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hh := hbound d hd hdhalf φ
  change W 0 = 0 ∧ fderiv ℝ W 0 = c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
    (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧
      (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ ‖W x‖ ≤ 4*‖x‖) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      MemScaledHolder (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (centeredAffineRemainder W) ∧
      scaledHolderNorm (Metric.ball (0:ℝ × ℝ) ρ) k α ρ (centeredAffineRemainder W) ≤ C*ρ^2 at hh
  have he : c • centeredAffineRemainder W = (fun x => c • W x-x) := by
    funext x
    simp [centeredAffineRemainder,hh.1,hh.2.1,smul_sub,smul_smul,hc.ne']
  refine ⟨hh.2.2.1,?_⟩
  intro ρ hρ hρδ
  obtain ⟨hm,hn⟩ := hh.2.2.2 ρ hρ hρδ
  have hm' := hm.const_smul Metric.isOpen_ball.uniqueDiffOn c
  rw [he] at hm'
  refine ⟨hm',?_⟩
  rw [← he,scaledHolderNorm_smul _ Metric.isOpen_ball.uniqueDiffOn hm,
    Real.norm_eq_abs,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hn hc.le).trans
    (mul_le_of_le_one_left (by positivity : 0 ≤ C*ρ^2) hc1.le)

/-- Both actual scalar coordinate errors of the normalized inverse enjoy
the same quadratic scaled Hölder bound, with common branch constants. -/
theorem criticalBranch_physical_inverse_coordinateErrors_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        let T := Metric.ball (0:ℝ × ℝ) ρ
        let A := fun x : ℝ × ℝ => c*(W x).1-x.1
        let B := fun x : ℝ × ℝ => c*(W x).2-x.2
        MemScaledHolder T k α ρ A ∧ scaledHolderNorm T k α ρ A ≤ C*ρ^2 ∧
        MemScaledHolder T k α ρ B ∧ scaledHolderNorm T k α ρ B ≤ C*ρ^2 := by
  obtain ⟨r,δ,C,hr,hδ,hC,hbound⟩ := criticalBranch_physical_inverse_deviation_scaled_holder k hα hα1
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  refine ⟨(hbound d hd hdhalf φ).1,?_⟩
  intro ρ hρ hρδ
  let T := Metric.ball (0:ℝ × ℝ) ρ
  let Q := fun x : ℝ × ℝ => c • W x-x
  have hh := (hbound d hd hdhalf φ).2 ρ hρ hρδ
  change MemScaledHolder T k α ρ Q ∧ scaledHolderNorm T k α ρ Q ≤ C*ρ^2 at hh
  have hfst := memScaledHolder_linear_post Metric.isOpen_ball.uniqueDiffOn (ContinuousLinearMap.fst ℝ ℝ ℝ) hh.1
  have hsnd := memScaledHolder_linear_post Metric.isOpen_ball.uniqueDiffOn (ContinuousLinearMap.snd ℝ ℝ ℝ) hh.1
  have hfstN := scaledHolderNorm_linear_post_le Metric.isOpen_ball.uniqueDiffOn (ContinuousLinearMap.fst ℝ ℝ ℝ) hh.1
  have hsndN := scaledHolderNorm_linear_post_le Metric.isOpen_ball.uniqueDiffOn (ContinuousLinearMap.snd ℝ ℝ ℝ) hh.1
  have hn1 : scaledHolderNorm T k α ρ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Q) ≤ C*ρ^2 :=
    (hfstN.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg (ContinuousLinearMap.norm_fst_le ..))).trans hh.2
  have hn2 : scaledHolderNorm T k α ρ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Q) ≤ C*ρ^2 :=
    (hsndN.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg (ContinuousLinearMap.norm_snd_le ..))).trans hh.2
  change MemScaledHolder T k α ρ (fun x => c*(W x).1-x.1) ∧
    scaledHolderNorm T k α ρ (fun x => c*(W x).1-x.1) ≤ C*ρ^2 ∧
    MemScaledHolder T k α ρ (fun x => c*(W x).2-x.2) ∧
    scaledHolderNorm T k α ρ (fun x => c*(W x).2-x.2) ≤ C*ρ^2
  simpa [Q,Function.comp_def] using (show
    MemScaledHolder T k α ρ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Q) ∧
      scaledHolderNorm T k α ρ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Q) ≤ C*ρ^2 ∧
      MemScaledHolder T k α ρ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Q) ∧
      scaledHolderNorm T k α ρ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Q) ≤ C*ρ^2 from
    ⟨hfst,hn1,hsnd,hn2⟩)


end SteklovLean.Realization.Finite
