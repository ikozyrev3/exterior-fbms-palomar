module

public import SteklovLean.Realization.Finite.ScaledHolderCompactPatch
public import SteklovLean.Realization.Finite.VariableTimeFactorNorm

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Metric
open scoped ContDiff
namespace SteklovLean.Realization.Finite
variable {Q F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The integral coefficient for the actual flow is smooth on a smaller
product neighborhood. The time margin allows rescaling by nearby s. -/
theorem quadraticTimeCoefficient_product_smooth
    {V : Set Q} (hV : IsOpen V) {η : ℝ} (hη : 0 < η)
    {f : Q × ℝ → F} (hf : ContDiffOn ℝ ∞ f (V ×ˢ ball 0 η)) :
    ContDiffOn ℝ ∞ (quadraticTimeCoefficient f) (V ×ˢ ball 0 (η/2)) := by
  apply quadraticTimeCoefficient_smooth (hV.prod isOpen_ball) (hV.prod isOpen_ball)
    (isOpen_Ioo : IsOpen (Ioo (-2:ℝ) 2)) (by intro s hs; constructor <;> linarith [hs.1,hs.2])
    (f := f) (W := V ×ˢ ball 0 η) (D := V ×ˢ ball 0 (η/2)) ?_ hf
  intro p hp s hs
  refine ⟨hp.1,?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_mul]
  have hs' : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1],hs.2⟩
  have hp' : |p.2| < η/2 := by simpa only [mem_ball,Real.dist_eq,sub_zero] using hp.2
  calc
    |s| * |p.2| ≤ |s| * (η/2) := mul_le_mul_of_nonneg_left hp'.le (abs_nonneg _)
    _ < η := by nlinarith [mul_lt_mul_of_pos_right hs' (half_pos hη)]

/-- On a compactly contained convex phase patch the actual coefficient has
a fixed finite scaled norm, uniformly for every smaller physical radius. -/
theorem quadraticTimeCoefficient_product_patch
    {V A : Set Q} (hV : IsOpen V) (hA : IsOpen A) (hc : Convex ℝ A)
    (hcomp : IsCompact (closure A)) (hAV : closure A ⊆ V)
    {η : ℝ} (hη : 0 < η) {f : Q × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ ball 0 η)) (k : ℕ) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ScaledHolder.MemScaledHolder (A ×ˢ ball 0 (η/4)) k a r (quadraticTimeCoefficient f) ∧
      ScaledHolder.scaledHolderNorm (A ×ˢ ball 0 (η/4)) k a r (quadraticTimeCoefficient f) ≤ H := by
  have hsub : closure (A ×ˢ ball (0:ℝ) (η/4)) ⊆ V ×ˢ ball 0 (η/2) := by
    rw [closure_prod_eq, closure_ball _ (by positivity : η/4 ≠ 0)]
    intro p hp
    exact ⟨hAV hp.1,(closedBall_subset_ball (by linarith : η/4 < η/2)) hp.2⟩
  have hcp : IsCompact (closure (A ×ˢ ball (0:ℝ) (η/4))) := by
    rw [closure_prod_eq, closure_ball _ (by positivity : η/4 ≠ 0)]
    exact hcomp.prod (isCompact_closedBall _ _)
  have hm := ScaledHolder.memScaledHolder_smooth_compact_patch
    (hA.prod isOpen_ball) (hc.prod (convex_ball _ _)) hcp hsub
    (hV.prod isOpen_ball) (quadraticTimeCoefficient_product_smooth hV hη hf) k ha ha1
  let D := A ×ˢ ball (0 : ℝ) (η/4)
  refine ⟨ScaledHolder.scaledHolderNorm D k a 1 (quadraticTimeCoefficient f),
    ScaledHolder.scaledHolderNorm_nonneg D _ _ _ _,?_⟩
  intro r hr hr1
  exact ⟨ScaledHolder.memScaledHolder_scale_le_one hm hr hr1,
    ScaledHolder.scaledHolderNorm_scale_le_one hm hr hr1⟩

/-- A compact phase patch supplies the quadratic coefficient bound in
the variable-time estimate, uniformly as the physical radius shrinks. -/
theorem flow_variableTime_scaled_quadratic
    {V A : Set Q} (hV : IsOpen V) (hA : IsOpen A) (hc : Convex ℝ A)
    (hcomp : IsCompact (closure A)) (hAV : closure A ⊆ V)
    {η : ℝ} (hη : 0 < η) {f : Q × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ ball 0 η))
    (k : ℕ) {a M : ℝ} (ha : 0 < a) (ha1 : a < 1) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {S : Set X} {r ε : ℝ} (p : X → Q × ℝ) (u : X → ℝ),
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
      ScaledHolder.MemScaledHolder S (k+1) a r p →
      ScaledHolder.scaledHolderNorm S (k+1) a r p ≤ M →
      MapsTo p S (A ×ˢ ball 0 (η/4)) → (∀ x ∈ S, (p x).2 = u x) →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => f ((p x).1,u x) - f ((p x).1,0) -
          (fderiv ℝ f ((p x).1,0)) (0,u x)) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => f ((p x).1,u x) - f ((p x).1,0) -
          (fderiv ℝ f ((p x).1,0)) (0,u x)) ≤ C*ε^2 := by
  obtain ⟨H,hH,hbound⟩ := quadraticTimeCoefficient_product_patch hV hA hc hcomp hAV hη
    hf (k+1) ha ha1
  obtain ⟨C,hC,hest⟩ := variableTime_scaled_quadratic (Q := Q) (F := F) k a M H ha ha1 hM hH
  refine ⟨C,hC,?_⟩
  intro X _ _ S r ε p u hs hso hr hr1 hp hpN hpD hpU hu huN hd
  apply hest (D := A ×ˢ ball (0:ℝ) (η/4)) (W := V ×ˢ ball 0 η)
    (V := Ioo (-2:ℝ) 2) f p u hs hso (hV.prod isOpen_ball)
    (hA.prod isOpen_ball) isOpen_Ioo
  · intro s hs'
    constructor <;> linarith [hs'.1,hs'.2]
  · intro z hz s hs'
    refine ⟨hAV (subset_closure hz.1),?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_mul]
    have hs'' : |s| < 2 := abs_lt.mpr ⟨by linarith [hs'.1],hs'.2⟩
    have hz' : |z.2| < η/4 := by simpa only [mem_ball,Real.dist_eq,sub_zero] using hz.2
    calc
      _ ≤ |s| * (η/4) := mul_le_mul_of_nonneg_left hz'.le (abs_nonneg _)
      _ < η := by nlinarith [mul_lt_mul_of_pos_right hs'' (by positivity : 0 < η/4)]
  · exact hf
  · exact (hbound 1 (by norm_num) le_rfl).1
  · exact (hbound 1 (by norm_num) le_rfl).2
  · exact hp
  · exact hpN
  · exact hpD
  · exact hpU
  · exact hu
  · exact huN
  · exact hd

/-- Every point of the open phase domain has a genuine compactly
contained convex patch on which the flow estimate is uniform. -/
theorem flow_variableTime_scaled_local
    {V : Set Q} (hV : IsOpen V) {η : ℝ} (hη : 0 < η)
    {f : Q × ℝ → F} (hf : ContDiffOn ℝ ∞ f (V ×ˢ ball 0 η))
    (q : Q) (hq : q ∈ V) (k : ℕ) {a M : ℝ} (ha : 0 < a) (ha1 : a < 1) (hM : 0 ≤ M) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ closure (ball q R) ⊆ V ∧
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {S : Set X} {r ε : ℝ} (p : X → Q × ℝ) (u : X → ℝ),
        Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
        ScaledHolder.MemScaledHolder S (k+1) a r p →
        ScaledHolder.scaledHolderNorm S (k+1) a r p ≤ M →
        MapsTo p S (ball q R ×ˢ ball 0 (η/4)) → (∀ x ∈ S, (p x).2 = u x) →
        ScaledHolder.MemScaledHolder S (k+1) a r u →
        ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
        (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
        ScaledHolder.MemScaledHolder S (k+1) a r
          (fun x => f ((p x).1,u x) - f ((p x).1,0) -
            (fderiv ℝ f ((p x).1,0)) (0,u x)) ∧
        ScaledHolder.scaledHolderNorm S (k+1) a r
          (fun x => f ((p x).1,u x) - f ((p x).1,0) -
            (fderiv ℝ f ((p x).1,0)) (0,u x)) ≤ C*ε^2 := by
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hq)
  obtain ⟨R,hR,hRd⟩ := exists_between hd
  let A := ball q R
  have hcl : closure A ⊆ V := by
    rw [show closure A = closedBall q R from closure_ball q hR.ne']
    exact (closedBall_subset_ball hRd).trans hdV
  have hcp : IsCompact (closure A) := by
    rw [show closure A = closedBall q R from closure_ball q hR.ne']
    exact isCompact_closedBall _ _
  obtain ⟨C,hC,hest⟩ := flow_variableTime_scaled_quadratic hV isOpen_ball
    (convex_ball q R) hcp hcl hη hf k ha ha1 hM
  exact ⟨R,C,hR,hC,hcl,fun p u => hest p u⟩

end SteklovLean.Realization.Finite


