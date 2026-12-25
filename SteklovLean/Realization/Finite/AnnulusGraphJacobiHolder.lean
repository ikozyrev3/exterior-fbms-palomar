module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.AnnulusGraphJacobiJet
public import SteklovLean.Realization.Finite.AnnulusGraphSheetHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1200000

def JacobiAt (c : ℝ) (u : Plane → ℝ) (x : Plane) : Prop :=
  ContDiffAt ℝ 2 u x ∧ 1/2 ≤ annulusRadius c x.1 ∧ ‖annulusPosition c x.1 x.2‖ ≤ 4 ∧
  deriv (deriv (fun t => u (t,x.2))) x.1 + deriv (deriv (fun y => u (x.1,y))) x.2 +
    2*u x*(Real.cosh x.1)⁻¹ ^ 2 = 0

theorem base_regular {c : ℝ} {x : Plane} (hc : 0 < c) (hc1 : c < 1)
    (hl : 1/2 ≤ annulusRadius c x.1) :
    regularJet (baseJet c x) ∧ 1/32 ≤ detJet (baseJet c x) := by
  have h := graph_trace_eq (a := 0) (f := fun _ _ => 0) hc hc1
    (hasDerivAt_const x.1 (0:ℝ)) (hasDerivAt_const x.2 (0:ℝ)) (by norm_num) 1
  simp only [zero_mul,normal_zero hc hc1] at h
  rw [show graph c (fun _ _ => 0) = annulusPosition c by funext t θ; simp [graph]] at h
  exact ⟨h.1,le_trans (show 1/32 ≤ annulusRadius c x.1 ^ 4 / 2 by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 4]) h.2.1⟩

theorem phase_jet_data {α B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {S T : Set Plane} {t θ : ℝ} {u : Plane → ℝ} {M : ℝ}
      (Q : Plane → E × E), IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ M →
      (∀ x ∈ T, ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 Q x ∧ ‖(Q x).2‖ = 1) →
      MemScaledHolder (Metric.ball (t,θ) 1) 2 α 1 Q →
      scaledHolderNorm (Metric.ball (t,θ) 1) 2 α 1 Q ≤ B →
      let X := fun x : Plane => jet (Q x).2 (fun y => (Q y).1) x.1 x.2 1
      let V := fun x : Plane => jet 0 (fun y => u y • (Q y).2) x.1 x.2 1
      (∀ x ∈ T, ‖X x‖ ≤ K ∧ ‖V x‖ ≤ K*M ∧ |u x| ≤ M) ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (X x) (X y) ≤ K*dist x y^α ∧
        dist (V x) (V y) ≤ K*M*dist x y^α := by
  let C := (productConstant 2 : ℝ)*B
  let K := 1+2*B+2*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  intro S T t θ u M Q ho hv hs ht hu hn hg h hh
  have hM := ENNReal.toReal_nonneg.trans hn
  have h₀ := memScaledHolder_subset ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hs h
  have h₀' := (scaledHolderNorm_subset_le ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hs h).trans hh
  have component (L : E × E →L[ℝ] E) (hl : ‖L‖ ≤ 1) :
      MemScaledHolder S 2 α 1 (L ∘ Q) ∧ scaledHolderNorm S 2 α 1 (L ∘ Q) ≤ B :=
    ⟨memScaledHolder_linear_post ho.uniqueDiffOn L h₀,
      (scaledHolderNorm_linear_post_le ho.uniqueDiffOn L h₀).trans
        ((mul_le_of_le_one_left ENNReal.toReal_nonneg hl).trans h₀')⟩
  obtain ⟨hp',hp''⟩ := component _ (ContinuousLinearMap.norm_fst_le ..)
  obtain ⟨hv',hv''⟩ := component _ (ContinuousLinearMap.norm_snd_le ..)
  let v := fun x : Plane => (Q x).2
  let g := fun x => u x • v x
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist x y ≤ 2*1 := by
    linarith [Metric.mem_ball.mp (hs hx),Metric.mem_ball.mp (hs hy),dist_triangle_right x y (t,θ)]
  have hm : MemScaledHolder S 2 α 1 g := hu.smul hv ho.uniqueDiffOn (by norm_num) hd hv'
  have hm' : scaledHolderNorm S 2 α 1 g ≤ C*M := by
    apply (scaledHolderNorm_bilinear_le hv ho.uniqueDiffOn 2 (ContinuousLinearMap.lsmul ℝ ℝ)
      hu hv' hd).trans
    unfold C
    rw [mul_right_comm _ B M]
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity)
      ContinuousLinearMap.opNorm_lsmul_le) hn ENNReal.toReal_nonneg (by positivity))
      hv'' ENNReal.toReal_nonneg (by positivity)
  have hq (x) (hx : x ∈ T) := (hg x hx).2.1
  have hgg (x) (hx : x ∈ T) : ContDiffAt ℝ 2 g x := (hg x hx).1.smul (hq x hx).snd
  have bound {f : Plane → E} {D : ℝ} (hf : MemScaledHolder S 2 α 1 f)
      (hb : scaledHolderNorm S 2 α 1 f ≤ D) (x) (hx : x ∈ T) (hf' : ContDiffAt ℝ 2 f x) :
      ‖jet 0 f x.1 x.2 1‖ ≤ D := by
    have hj (j : ℕ) (hj : j ≤ 2) := (closed_jet_bound ho hf hj (ht hx) hf').trans hb
    simpa using jet_bound hf' one_pos (M := D) (by simpa using hj 1 (by decide)) (hj 2 le_rfl)
  intro X V
  constructor
  · intro x hx
    have hb := bound hp' hp'' x hx (hq x hx).fst
    have hvb := bound hm hm' x hx (hgg x hx)
    have hh := (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (ht hx) (hg x hx).1).trans hn
    refine ⟨?_,hvb.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) hM),
      by simpa [norm_iteratedFDeriv_zero] using hh⟩
    have hvn : ‖(Q x).2‖ = 1 := (hg x hx).2.2
    rw [Prod.norm_def,max_le_iff] at hb ⊢
    exact ⟨hvn.le.trans hK,hb.2.trans (by unfold K; linarith)⟩
  intro x hx y hy
  have h₁ := closed_jet_pair ho hv hd hp' hp'' (ht hx) (ht hy) (hq x hx).fst (hq y hy).fst
  have h₂ := closed_jet_pair ho hv hd hm hm' (ht hx) (ht hy) (hgg x hx) (hgg y hy)
  have h₃ := phase_value_pair ho hv hd hv' hv'' (ht hx) (ht hy)
    (hq x hx).snd.continuousAt (hq y hy).snd.continuousAt
  simp only [Real.one_rpow,one_mul] at h₁ h₂
  rw [dist_eq_norm,dist_eq_norm (V x)]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*B ≤ K by unfold K; linarith)
      (by positivity : 0 ≤ dist x y ^ α))
    rw [Prod.norm_def,max_le_iff] at h₁ ⊢
    exact ⟨h₃,h₁.2⟩
  · rw [← mul_assoc 2 C M] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) hM) (by positivity))

theorem unit_data {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {S T : Set Plane} {c t θ M : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ M →
      (∀ x ∈ T, JacobiAt c u x) →
      (∀ x ∈ T, ‖baseJet c x‖ ≤ K ∧ ‖variationJet u x‖ ≤ K*M ∧ |u x| ≤ M) ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (baseJet c x) (baseJet c y) ≤ K*dist x y^α ∧
        dist (variationJet u x) (variationJet u y) ≤ K*M*dist x y^α := by
  obtain ⟨B,_,hB,_,_,hphase⟩ := phase_control 2 ha ha1
  obtain ⟨K,hK,h⟩ := phase_jet_data (α := α) hB
  refine ⟨K,hK,?_⟩
  intro S T c t θ M u hc hc1 hp ho hv hs ht hu hn hg
  obtain ⟨hm,hm',_⟩ := hphase c t θ hc hc1 hp
  refine h (normalPhase c) ho hv hs ht hu hn ?_ hm hm'
  intro x hx
  refine ⟨(hg x hx).1,(global_phase_smooth c x).of_le (by simp),?_⟩
  have he := annulusNormal_unit x.1 x.2
  rw [real_inner_self_eq_norm_sq] at he
  change ‖annulusNormal x.1 x.2‖ = 1
  nlinarith [norm_nonneg (annulusNormal x.1 x.2)]

def euclideanTrace (c : ℝ) (f : Plane → ℝ) (x : Plane) :=
  jetTrace (jet (referenceNormal c f x.1 x.2) (sheet c f) x.1 x.2 1)


open ForceBallField RegularField


end SteklovLean.Realization.Finite.AnnulusGraph


