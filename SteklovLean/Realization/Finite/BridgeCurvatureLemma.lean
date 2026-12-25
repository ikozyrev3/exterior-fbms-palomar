module

public import SteklovLean.Realization.Finite.BridgeMiddleJet
public import SteklovLean.Realization.Finite.BridgeTailCurvature

@[expose] public section

/-!
# Curvature of the bridges

The three items of the bridge curvature lemma in one statement, for every middle graph with the
properties listed in the article before the definition of the bridge.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale BridgeCurvature
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The properties of the middle graph `B_e` in the article: it is smooth with bounded `C^{6,α}`
jets on a fixed ball, `B(0)=0`, `DB(0)=0`, its Hessian at the centre is diagonal and defines `𝔨`
and `𝔱`, and its mean curvature defect is at most `η`, at the centre and in the scaled `C^{0,α}`
norms. In the article `η` is `O⋆(τ²)`. -/
structure MiddleGraph (half : Bool) (α K r₀ k t η : ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ B (ball 0 r₀)
  mem : MemScaledHolder (ball 0 r₀) 6 α 1 B
  norm : scaledHolderNorm (ball 0 r₀) 6 α 1 B ≤ K
  value : B 0 = 0
  slope : fderiv ℝ B 0 = 0
  hessian : fderiv ℝ (fderiv ℝ B) 0 = middleHessian k t
  center : |graphCurv half (pull B) 0| ≤ η
  defect : ∀ R, 0 < R → 16*R ≤ r₀ →
    RingBound half α R (η*R^2) (fun x => R^2*graphCurv half (pull B) x)

namespace MiddleGraph
variable {half : Bool} {α K r₀ k t η : ℝ} {B : ℝ × ℝ → ℝ}

theorem jets (h : MiddleGraph half α K r₀ k t η B) {j : ℕ} (hj : j ≤ 6) {x : ℝ × ℝ}
    (hx : x ∈ ball 0 r₀) : ‖iteratedFDeriv ℝ j B x‖ ≤ K := by
  have t := ENNReal.toReal_mono h.mem.2.2.2.2.ne
    (weighted_jet_sup_le_eScaledHolderNorm (ball 0 r₀) 6 j α 1 B hj)
  have s := h.mem.jet_sup_lt_top hj
  have i := ENNReal.toReal_mono s.ne (ofReal_norm_le_eSupNormOn _
    (iteratedFDerivWithin ℝ j B (ball 0 r₀)) x hx)
  rw [ENNReal.toReal_ofReal (norm_nonneg _),
    iteratedFDerivWithin_of_isOpen j isOpen_ball hx] at i
  rw [one_pow,ENNReal.ofReal_one,one_mul] at t
  exact i.trans (t.trans h.norm)

theorem coeff (h : MiddleGraph half α K r₀ k t η B) (hr : 0 < r₀) : |k| ≤ K ∧ |t| ≤ 2*K := by
  have hn : ‖middleHessian k t‖ ≤ K := by
    have := h.jets (j := 2) (by norm_num) (mem_ball_self hr)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,h.hessian] at this
  have a₁ := (middleHessian k t).le_opNorm₂ (1,0) (1,0)
  have a₂ := (middleHessian k t).le_opNorm₂ (0,1) (0,1)
  have e₁ : middleHessian k t (1,0) (1,0) = k+t/2 := by simp [middleHessian]
  have e₂ : middleHessian k t (0,1) (0,1) = -k+t/2 := by simp [middleHessian]
  rw [e₁] at a₁
  rw [e₂] at a₂
  simp only [Prod.norm_def,norm_one,norm_zero,Real.norm_eq_abs] at a₁ a₂
  norm_num at a₁ a₂
  have b₁ := abs_le.mp (a₁.trans hn)
  have b₂ := abs_le.mp (a₂.trans hn)
  constructor <;> rw [abs_le] <;> constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2]


theorem middleJet (h : MiddleGraph half α K r₀ k t η B) (hr : 0 < r₀) {K' : ℝ} (hK : K ≤ K') :
    MiddleJet B r₀ K' k t where
  radius := hr
  smooth := h.smooth
  bound _ _ hj _ hw := (h.jets (by omega) hw).trans hK
  value := h.value
  slope := h.slope
  hessian := h.hessian

/-- The scaled norm on the ball of radius `R` is quadratically small. -/
theorem ball_norm (h : MiddleGraph half α K r₀ k t η B) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hr : R ≤ r₀) : MemScaledHolder (ball 0 R) 6 α R B ∧
      scaledHolderNorm (ball 0 R) 6 α R B ≤ 8*K*R^2 := by
  have sub : ball (0:ℝ × ℝ) R ⊆ ball 0 r₀ := ball_subset_ball hr
  have m := h.mem.restrict_open isOpen_ball isOpen_ball sub
  have K0 : 0 ≤ K := (norm_nonneg _).trans (h.jets (j := 0) (by norm_num) (sub (mem_ball_self hR)))
  have total : eScaledHolderNorm (ball 0 R) 6 α 1 B ≤ ENNReal.ofReal K :=
    (eScaledHolderNorm_restrict_le isOpen_ball isOpen_ball sub 6 α 1 B).trans
      ((ENNReal.le_ofReal_iff_toReal_le h.mem.2.2.2.2.ne K0).mpr h.norm)
  have d₂ (x) (hx : x ∈ ball (0:ℝ × ℝ) R) : ‖fderiv ℝ (fderiv ℝ B) x‖ ≤ K := by
    have := h.jets (j := 2) (by norm_num) (sub hx)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at this
  have smoothAt (x) (hx : x ∈ ball (0:ℝ × ℝ) R) :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds (sub hx))
  have d₁ (x) (hx : x ∈ ball (0:ℝ × ℝ) R) : ‖fderiv ℝ B x‖ ≤ K*R := by
    have := (convex_ball (0:ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (((smoothAt x hx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)))
      d₂ (mem_ball_self hR) hx
    rw [h.slope,sub_zero,sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hx).le) K0)
  have d₀ (x) (hx : x ∈ ball (0:ℝ × ℝ) R) : ‖B x‖ ≤ K*R^2 := by
    have := (convex_ball (0:ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (smoothAt x hx).differentiableAt (by simp)) d₁ (mem_ball_self hR) hx
    rw [h.value,sub_zero,sub_zero] at this
    refine this.trans ((mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hx).le)
      (by positivity)).trans (le_of_eq (by ring)))
  let S := ball (0:ℝ × ℝ) R
  have sup (j : ℕ) (hj : j ≤ 6) : ENNReal.ofReal (R^j)*
      eSupNormOn S (iteratedFDerivWithin ℝ j B S) ≤ ENNReal.ofReal (K*R^2) := by
    have low (c : ℝ) (hc : R^j*c ≤ K*R^2) (hb : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j B S x‖ ≤ c) :
        ENNReal.ofReal (R^j)*eSupNormOn S (iteratedFDerivWithin ℝ j B S) ≤
          ENNReal.ofReal (K*R^2) := by
      refine (mul_le_mul_right (iSup_le fun x : S => ENNReal.ofReal_le_ofReal (hb x.1 x.2)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hc
    have ev (x) (hx : x ∈ S) : iteratedFDerivWithin ℝ j B S x = iteratedFDeriv ℝ j B x :=
      iteratedFDerivWithin_of_isOpen j isOpen_ball hx
    rcases j with _|_|j
    · refine low (K*R^2) (by simp) fun x hx => ?_
      rw [ev x hx,norm_iteratedFDeriv_zero]; exact d₀ x hx
    · refine low (K*R) (by ring_nf; rfl) fun x hx => ?_
      rw [ev x hx,norm_iteratedFDeriv_one]; exact d₁ x hx
    · refine low K ?_ fun x hx => by rw [ev x hx]; exact h.jets hj (sub hx)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.le hR1 (by omega)) K0
  have hol : ENNReal.ofReal (R^(((6:ℕ):ℝ)+α))*
      eHolderSeminormOn S α (iteratedFDerivWithin ℝ 6 B S) ≤ ENNReal.ofReal (K*R^2) := by
    have e : eHolderSeminormOn S α (iteratedFDerivWithin ℝ 6 B S) ≤ ENNReal.ofReal K := by
      refine le_trans ?_ total
      unfold eScaledHolderNorm
      rw [Real.one_rpow,ENNReal.ofReal_one,one_mul]
      exact le_add_self
    refine (mul_le_mul_right e _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),mul_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ K0)
    rw [← Real.rpow_natCast R 2]
    exact Real.rpow_le_rpow_of_exponent_ge hR hR1 (by push_cast; linarith [h.mem.1])
  refine ⟨m.change_radius hR,?_⟩
  have all : eScaledHolderNorm S 6 α R B ≤ ENNReal.ofReal (8*K*R^2) := by
    unfold eScaledHolderNorm
    refine (add_le_add (Finset.sum_le_sum fun j hj => sup j (by
      have := Finset.mem_range.mp hj; omega)) hol).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,show 8*K*R^2 = 7*(K*R^2)+K*R^2 by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 7) (by norm_num)]
    refine le_of_eq ?_
    congr 2
    norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) all

end MiddleGraph


/-- The centre of the bridge: the marked point `e₁` of the sphere at a half centre. -/
def bridgeCentre (half : Bool) : ExteriorAmbient := if half then sphereChartXAxis else 0


end SteklovLean.Realization.Finite.BridgeTail
