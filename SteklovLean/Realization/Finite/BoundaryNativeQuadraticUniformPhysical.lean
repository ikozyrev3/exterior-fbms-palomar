module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- A native quadratic-logarithmic germ has uniform physical weighted jets
on the open half-disk, simultaneously over the entire critical branch and
all marked angles. The radius and constant depend on the germ and order,
not on the branch parameter or angle. -/
theorem nativeQuadraticFamily_criticalBranch_physical_uniform_jets
    (U : ℝ → Real.Angle → ℝ × ℝ → ℝ)
    (hF : ∀ n : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
        ContDiffAt ℝ n (U d φ) q ∧ ∀ j ≤ n,
          ‖q‖^j*‖iteratedFDeriv ℝ j (U d φ) q‖ ≤ A*‖q‖^2*(1+|Real.log ‖q‖|)) (n : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let F := U d φ
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 r) (c⁻¹ • x)
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
        H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ ContDiffAt ℝ n W x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧
        (0 < x.1 → ContDiffAt ℝ n (F ∘ W) x ∧ ∀ j ≤ n,
          ‖x‖^j*‖iteratedFDeriv ℝ j (F ∘ W) x‖ ≤ C*‖x‖^2*(1+|Real.log ‖x‖|)) := by
  obtain ⟨A,hA,hjets⟩ := hF n
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hjets
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hW⟩ := criticalBranch_physical_inverse_uniform_quadratic n
  let δ := min δ₀ (min (ε/8) (min (1/8) (1/(2*(B+1)))))
  let D := max B 1
  let C := (n.factorial:ℝ)*A*D^n*(2:ℝ)^n*16*(1+|Real.log 2|)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : 1 ≤ D := le_max_right _ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let F := U d φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let E := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+E w) (Metric.ball 0 r) (c⁻¹ • x)
  intro x hx
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hw := hW d hd hdhalf φ x (Metric.closedBall_subset_closedBall hδ₀' hx)
  change H (W x) = x ∧ ContDiffAt ℝ n W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ B*‖x‖^2 ∧
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j W x‖ ≤ B at hw
  refine ⟨hw.1,hw.2.2.2.2.1,hw.2.1,hw.2.2.1,?_⟩
  intro hxside
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro he; have hh := congrArg Prod.fst he; simp at hh; linarith)
  have hqpos : 0 < (W x).1 := hw.2.2.2.1.mpr hxside
  have hq : 0 < ‖W x‖ := norm_pos_iff.mpr (by
    intro he; have hh := congrArg Prod.fst he; simp at hh; linarith)
  have hqsmall : ‖W x‖ < ε := by
    have hδε : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hw.2.2.2.2.1]
  have hq1 : ‖W x‖ ≤ 1 := by
    have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [hw.2.2.2.2.1]
  have hx1 : ‖x‖ ≤ 1 := by
    have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc1 : c ≤ 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2.le
  have hsmall : B*‖x‖ ≤ 1/2 := by
    have hδB : δ ≤ 1/(2*(B+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := mul_le_mul_of_nonneg_left (hxnorm.trans hδB) hB.le
    have haux : B/(2*(B+1)) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(B+1))).2
      linarith
    have he : B*(1/(2*(B+1))) = B/(2*(B+1)) := by ring
    rw [he] at hh
    exact hh.trans haux
  have htri : ‖x‖ ≤ ‖c • W x‖ + ‖c • W x-x‖ := by
    have hh := norm_sub_le (c • W x) (c • W x-x)
    simpa using hh
  have hcNorm : ‖c • W x‖ ≤ ‖W x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < c)]
    nlinarith [norm_nonneg (W x)]
  have hxlower : ‖x‖ ≤ 2*‖W x‖ := by
    have hh : B*‖x‖^2 ≤ (1/2:ℝ)*‖x‖ := by nlinarith
    linarith [hw.2.2.2.2.2.1]
  have hp := hεsub (show W x ∈ Metric.ball 0 ε from by simpa [Metric.mem_ball,dist_zero_right] using hqsmall) hqpos d hd hdhalf φ
  refine ⟨hp.1.comp x hw.2.1,?_⟩
  intro j hj
  let M := A*‖W x‖^2*(1+|Real.log ‖W x‖|)/‖W x‖^j
  have hg (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i F (W x)‖ ≤ M := by
    have hpow : ‖W x‖^j ≤ ‖W x‖^i := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
      rw [hk,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1)
    apply (le_div_iff₀ (pow_pos hq j)).mpr
    calc
      _ ≤ ‖W x‖^i*‖iteratedFDeriv ℝ i F (W x)‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := hp.2 i (hi.trans hj)
  have hmap (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i W x‖ ≤ D^i :=
    (hw.2.2.2.2.2.2 i (hij.trans hj)).trans ((le_max_left B 1).trans (le_self_pow₀ hD (by omega)))
  have hh := norm_iteratedFDeriv_comp_finite_germs j (hw.2.1.of_le (by exact_mod_cast hj))
    (hp.1.of_le (by exact_mod_cast hj)) M D hg hmap
  have hfact : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have hdpow : D^j ≤ D^n := pow_le_pow_right₀ hD hj
  have haux : (j.factorial:ℝ)*D^j ≤ (n.factorial:ℝ)*D^n :=
    mul_le_mul hfact hdpow (by positivity) (by positivity)
  have hjet : ‖W x‖^j*‖iteratedFDeriv ℝ j (F ∘ W) x‖ ≤
      ((n.factorial:ℝ)*D^n)*(A*‖W x‖^2*(1+|Real.log ‖W x‖|)) := by
    calc
      _ ≤ ‖W x‖^j*((j.factorial:ℝ)*M*D^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hq.le _)
      _ = ((j.factorial:ℝ)*D^j)*(A*‖W x‖^2*(1+|Real.log ‖W x‖|)) := by dsimp [M]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right haux (by positivity)
  have hlogx : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hxpos.le hx1
  have hlogq : Real.log ‖W x‖ ≤ 0 := Real.log_nonpos hq.le hq1
  have hratio : ‖x‖/2 ≤ ‖W x‖ := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < ‖x‖/2) hratio
  rw [Real.log_div hxpos.ne' (by norm_num : (2:ℝ) ≠ 0)] at hlog
  have hlogbound : 1+|Real.log ‖W x‖| ≤ (1+|Real.log 2|)*(1+|Real.log ‖x‖|) := by
    rw [abs_of_nonpos hlogx,abs_of_nonpos hlogq]
    nlinarith [le_abs_self (Real.log 2),mul_nonneg (abs_nonneg (Real.log 2)) (neg_nonneg.mpr hlogx)]
  have hq2 : ‖W x‖^2 ≤ 16*‖x‖^2 := by nlinarith [hw.2.2.2.2.1, sq_nonneg (4*‖x‖-‖W x‖)]
  have hpow : ‖x‖^j ≤ (2:ℝ)^n*‖W x‖^j := by
    calc
      _ ≤ (2*‖W x‖)^j := pow_le_pow_left₀ hxpos.le hxlower _
      _ = (2:ℝ)^j*‖W x‖^j := mul_pow _ _ _
      _ ≤ (2:ℝ)^n*‖W x‖^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (pow_nonneg hq.le _)
  have hprod : ‖W x‖^2*(1+|Real.log ‖W x‖|) ≤
      (16*‖x‖^2)*((1+|Real.log 2|)*(1+|Real.log ‖x‖|)) :=
    mul_le_mul hq2 hlogbound (by positivity) (by positivity)
  calc
    _ ≤ ((2:ℝ)^n*‖W x‖^j)*‖iteratedFDeriv ℝ j (F ∘ W) x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (2:ℝ)^n*(((n.factorial:ℝ)*D^n)*(A*‖W x‖^2*(1+|Real.log ‖W x‖|))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hjet (by positivity)
    _ ≤ (2:ℝ)^n*(((n.factorial:ℝ)*D^n)*(A*((16*‖x‖^2)*((1+|Real.log 2|)*(1+|Real.log ‖x‖|))))) := by
      have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hA.le)
        (show 0 ≤ (n.factorial:ℝ)*D^n by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using ht) (by positivity)
    _ = C*‖x‖^2*(1+|Real.log ‖x‖|) := by dsimp [C]; ring


end SteklovLean.Realization.Finite
