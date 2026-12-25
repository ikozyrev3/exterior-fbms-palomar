module

public import SteklovLean.Realization.Finite.WallSource

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError

@[expose] public section

/-!
# The graph of a Jacobi field on a small patch

For a Jacobi field `u` with scaled `C^{2,α}` norm at most `M` on a patch of size `r` of the critical catenoidal
annulus of any parameter `c ≥ 1/2`, the auxiliary graph of `a u` is an immersed sheet with normalized
curvature at most `C a² M³`. This is the common local estimate for the outer sheets of the doublings,
with and without full poles; the constants do not depend on `c`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- On `T` the auxiliary graph of `f` is immersed, compatible with the reference normal, comparable to the
plane scaled by `l` with the constant `K`, and `Ω (l r)² H` has scaled norm at most `B` on patches of
size `r` in the parameters. -/
def sheetEstimate (α c r l K B : ℝ) (f : Plane → ℝ) (T : Set Plane) : Prop :=
  (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (f x) q ↔
      auxSheet c f x = q) ∧ ContDiffAt ℝ 2 (auxSheet c f) x ∧
    0 < detJet (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1) ∧
    0 < inner ℝ (oriented (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1))
      (referenceNormal c f x.1 x.2)) ∧
  (∀ x ∈ T, ∀ y ∈ T, l/K*dist x y ≤ ‖auxSheet c f x-auxSheet c f y‖ ∧
    ‖auxSheet c f x-auxSheet c f y‖ ≤ K*l*dist x y) ∧
  (∀ x ∈ T, |auxSource c f x.1 x.2 (l*r)| ≤ B) ∧
  ∀ x ∈ T, ∀ y ∈ T, |auxSource c f x.1 x.2 (l*r)-auxSource c f y.1 y.2 (l*r)| ≤ B*(dist x y/r)^α

theorem jacobi_smul {u : Plane → ℝ} {x : Plane} (k P : ℝ)
    (h : deriv (deriv (fun t => u (t,x.2))) x.1+deriv (deriv (fun y => u (x.1,y))) x.2+2*u x*k = 0) :
    deriv (deriv (fun t => (P • u) (t,x.2))) x.1+deriv (deriv (fun y => (P • u) (x.1,y))) x.2+
      2*(P • u) x*k = 0 := by
  have e (f : ℝ → ℝ) : deriv (deriv fun y => P*f y) = fun y => P*deriv (deriv f) y := by
    have : deriv (fun y => P*f y) = fun y => P*deriv f y := funext fun y => deriv_const_mul_field P
    rw [this]
    exact funext fun y => deriv_const_mul_field P
  have h₁ : deriv (deriv (fun t => (P • u) (t,x.2))) x.1 = P*deriv (deriv (fun t => u (t,x.2))) x.1 :=
    congrFun (e fun t => u (t,x.2)) x.1
  have h₂ : deriv (deriv (fun y => (P • u) (x.1,y))) x.2 = P*deriv (deriv (fun y => u (x.1,y))) x.2 :=
    congrFun (e fun y => u (x.1,y)) x.2
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul]
  linear_combination P*h

theorem JacobiAt.smul {c : ℝ} {u : Plane → ℝ} {x : Plane} (h : JacobiAt c u x) (P : ℝ) :
    JacobiAt c (P • u) x :=
  ⟨h.1.const_smul P,h.2.1,h.2.2.1,jacobi_smul _ P h.2.2.2⟩

/-- **The compact part.** Patches where `|Y| ≤ 4`. -/
theorem compact_field_source {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ρ ε C : ℝ, 0 < ρ ∧ 0 < ε ∧ 0 < C ∧ ∀ {S T : Set Plane} {c r a M P : ℝ} {u : Plane → ℝ},
      1/2 ≤ c → c < 1 → 1/4 ≤ neckScale c → IsOpen S → Convex ℝ S → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ρ) → 0 < r → r ≤ 1/2 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, JacobiAt c u x ∧ Real.artanh c ≤ x.1) → 1 ≤ M → 1 ≤ P → |a| ≤ P*r^2 → |a| *M ≤ ε*r →
      sheetEstimate α c r 1 32 (C*P*a^2*M^3) (a • u) T := by
  obtain ⟨ρ₁,ε₁,C₁,hρ₁,hε₁,hC₁,point⟩ := scaled_aux_point ha ha1
  obtain ⟨ρ₂,ε₂,C₂,hρ₂,hε₂,hC₂,hold⟩ := scaled_aux_holder ha ha1
  obtain ⟨ρ₃,ε₃,hρ₃,hε₃,chord⟩ := aux_chord ha ha1
  refine ⟨min (min ρ₁ ρ₂) ρ₃/2,min (min 1 ε₃) (min ε₁ ε₂),C₁+C₂+1,by positivity,by positivity,by positivity,?_⟩
  intro S T c r a M P u hc hc1 hn ho hv hT hd hdρ hr hr2 hu hnu jac hM hP ha2 hsm
  have c0 : 0 < c := by linarith
  have hr1 : r ≤ 1 := by linarith
  have p0 : 0 < P := by linarith
  have m0 : 0 < min (min ρ₁ ρ₂) ρ₃ := by positivity
  have e0 : 0 < min (min 1 ε₃) (min ε₁ ε₂) := by positivity
  have r₁ : min (min ρ₁ ρ₂) ρ₃/2 < ρ₁ := by linarith [(min_le_left (min ρ₁ ρ₂) ρ₃).trans (min_le_left _ _)]
  have r₂ : min (min ρ₁ ρ₂) ρ₃/2 < ρ₂ := by linarith [(min_le_left (min ρ₁ ρ₂) ρ₃).trans (min_le_right _ _)]
  have r₃ : min (min ρ₁ ρ₂) ρ₃/2 < ρ₃ := by linarith [min_le_right (min ρ₁ ρ₂) ρ₃]
  have cl (x : Plane) (hx : x ∈ closure S) (y : Plane) (hy : y ∈ S) :
      dist y x ≤ min (min ρ₁ ρ₂) ρ₃/2 :=
    closure_minimal (fun z hz => hdρ y hy z hz)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const) hx
  have q₁ : |a| *M ≤ r := hsm.trans (mul_le_of_le_one_left hr.le ((min_le_left _ _).trans (min_le_left _ _)))
  have q₃ : |a| *M ≤ ε₃*r := hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) hr.le)
  have q₂ : |a| *M < min ε₁ ε₂ := by
    have h₁ := mul_le_mul_of_nonneg_left hr2 e0.le
    have h₂ := min_le_right (min 1 ε₃) (min ε₁ ε₂)
    linarith
  obtain ⟨q₄,q₅⟩ := lt_min_iff.mp q₂
  -- absorb the loss `P` into the field
  have ef : a • u = (a/P) • (P • u) := by rw [smul_smul,div_mul_cancel₀ _ p0.ne']
  have hu' : MemScaledHolder S 2 α r (P • u) := hu.const_smul ho.uniqueDiffOn P
  have hn' : scaledHolderNorm S 2 α r (P • u) ≤ P*M := by
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs,abs_of_pos p0]
    exact mul_le_mul_of_nonneg_left hnu p0.le
  have hM' : 1 ≤ P*M := one_le_mul_of_one_le_of_one_le hP hM
  have ab : |a/P| = |a|/P := by rw [abs_div,abs_of_pos p0]
  have aP : |a/P| *(P*M) = |a| *M := by rw [ab]; field_simp
  have ha2' : |a/P| ≤ r^2 := by rw [ab,div_le_iff₀ p0]; linarith
  have jac' (x : Plane) (hx : x ∈ T) : JacobiAt c (P • u) x ∧ Real.artanh c ≤ x.1 :=
    ⟨JacobiAt.smul (jac x hx).1 P,(jac x hx).2⟩
  have val : (a/P)^2*(P*M)^3 = P*a^2*M^3 := by field_simp
  have pt (x : Plane) (hx : x ∈ T) := point (a := a/P) hc hc1 (jac x hx).2 ho hv
    (fun y hy => (cl x (hT hx) y hy).trans_lt r₁) (hT hx) hd hr hr1 (hr2.trans (jac x hx).1.2.1)
    hu' hn' (jac' x hx).1 hM' ha2' (by rwa [aP]) (by rwa [aP])
  rw [← ef] at pt
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₁,hx₁⟩
  · exact ⟨by simp,by simp,by simp,by simp⟩
  have semi := hold (S := S) (T := T) (c := c) (t := x₁.1) (θ := x₁.2) (a := a/P) c0 hc1 (jac x₁ hx₁).2
    (jac x₁ hx₁).1.2.2.1 ho hv (fun y hy => (cl x₁ (hT hx₁) y hy).trans_lt r₂) hT hd hr hr1 hu' hn'
    jac' hM' ha2' (by rwa [aP]) (by rwa [aP])
  rw [← ef] at semi
  let D := (C₁+C₂+1)*P*a^2*M^3
  have b0 : 0 ≤ P*a^2*M^3 := by positivity
  have D0 : 0 ≤ D := by simp only [D]; positivity
  have b₁ : C₁*(a/P)^2*(P*M)^3 ≤ D := by
    rw [mul_assoc,val]
    have := mul_nonneg (by linarith : 0 ≤ C₂+1) b0
    simp only [D]; linarith
  have b₂ : C₂*(a/P)^2*(P*M)^3 ≤ D := by
    rw [mul_assoc,val]
    have := mul_nonneg (by linarith : 0 ≤ C₁+1) b0
    simp only [D]; linarith
  have hf : MemScaledHolder S 2 α r (a • u) := hu.const_smul ho.uniqueDiffOn a
  have hnf : scaledHolderNorm S 2 α r (a • u) ≤ |a| *M := by
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hnu (abs_nonneg _)
  unfold sheetEstimate
  rw [one_mul]
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_,fun x hx => (pt x hx).2.2.2.2.trans b₁,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,_⟩ := pt x hx
    exact ⟨h₁,h₂,h₃,h₄⟩
  · have h := chord (t := x₁.1) (θ := x₁.2) c0 hc1 hn (jac x₁ hx₁).2 (jac x₁ hx₁).1.2.2.1 ho hv
      (fun y hy => (cl x₁ (hT hx₁) y hy).trans_lt r₃) hd hr hr1 hf hnf q₃
      x (hT hx) y (hT hy) (jac x hx).2 (jac y hy).2 (jac x hx).1.2.2.1 (jac y hy).1.2.2.1
      ((jac x hx).1.1.const_smul a) ((jac y hy).1.1.const_smul a)
    exact ⟨by linarith [h.1],h.2.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)⟩
  · intro x hx y hy
    by_cases h : x = y
    · subst h; rw [sub_self,abs_zero]; positivity
    have pr : 0 < r^α := Real.rpow_pos_of_pos hr α
    have he := (mul_le_mul_of_nonneg_left (ofReal_holderQuotient_le T α
      (fun x => auxSource c (a • u) x.1 x.2 r) x y hx hy)
      (show 0 ≤ ENNReal.ofReal (r^α) from zero_le)).trans (semi.trans (ENNReal.ofReal_le_ofReal b₂))
    rw [← ENNReal.ofReal_mul pr.le,ENNReal.ofReal_le_ofReal_iff D0,Real.norm_eq_abs,
      ← mul_div_assoc] at he
    have := (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) α)).mp he
    rw [Real.div_rpow dist_nonneg hr.le,← mul_div_assoc,le_div_iff₀ pr]
    linarith

end SteklovLean.Realization.Finite.StackOuter
