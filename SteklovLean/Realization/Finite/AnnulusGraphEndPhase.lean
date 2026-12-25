module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.AnnulusGraphPhase
public import SteklovLean.Realization.Finite.AnnulusGraphTraceTransfer

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
open Metric ScaledHolder
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Data" => Fin 7 → ℝ
set_option maxHeartbeats 1200000

def endPhase (c t : ℝ) (x : Plane) : E × E :=
  ((annulusRadius c t)⁻¹ • (normalPhase c x).1,(normalPhase c x).2)

def endCentre (c t θ : ℝ) : Data :=
  ![1,annulusHeight c t / annulusRadius c t,neckScale c / annulusRadius c t,
    Real.cos θ,Real.sin θ,Real.tanh t,(Real.cosh t)⁻¹]

theorem local_end_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (x : Plane) :
    localPhase (endCentre c t θ,x) = endPhase c t ((t,θ)+x) := by
  unfold endPhase
  rw [← localPhase_eq]
  have h := (annulusRadius_pos hc hc1 t).ne'
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [localPhase,ratio,centre,endCentre] <;> field_simp
  · rfl

theorem endCentre_mem {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : Real.artanh c ≤ t) (hl : 1/2 ≤ annulusRadius c t)
    {x : Plane} (hx : ‖x‖ ≤ 1) : (endCentre c t θ,x) ∈ phaseSet := by
  have hn := neckScale_pos hc hc1
  have hp := annulusRadius_pos hc hc1 t
  have h1 : neckScale c ≤ annulusRadius c t :=
    le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  have h2 : |neckScale c / annulusRadius c t| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hp,one_mul]
    exact h1
  have hh : |annulusHeight c t / annulusRadius c t| ≤ 4 := by
    have ht0 := Real.artanh_nonneg hc.le
    have h3 : t - Real.artanh c ≤ 2*Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t,Real.exp_pos (-t)]
    have h4 : Real.sqrt (1-c^2) ≤ 1 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by nlinarith⟩
    have h5 : 0 ≤ annulusHeight c t :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn.le (sub_nonneg.mpr ht))
    rw [abs_of_nonneg (div_nonneg h5 hp.le),div_le_iff₀ hp,annulusHeight]
    unfold annulusRadius at *
    linarith [mul_le_mul_of_nonneg_left h3 hn.le]
  have hi : |(Real.cosh t)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  refine ⟨⟨?_,(Real.abs_tanh_lt_one t).le⟩,by simpa [mem_closedBall] using hx⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  simp only [abs_div,abs_inv] at hh h2 hi
  intro i
  fin_cases i <;> simp [endCentre] <;>
    linarith [Real.abs_cos_le_one θ,Real.abs_sin_le_one θ,Real.abs_tanh_lt_one t]

theorem end_phase_jets (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c t θ : ℝ, 0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      ∀ x : Plane, ‖x‖ ≤ 1 →
      ContDiffAt ℝ ∞ (endPhase c t) ((t,θ)+x) ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (endPhase c t) ((t,θ)+x)‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := BoundaryCollar.compact_bounds phaseSet_compact
    (f := localPhase) (fun _ hz => localPhase_smooth hz.1.2) n
  refine ⟨B,hB,?_⟩
  intro c t θ hc hc1 ht hl x hx
  let L := ContinuousLinearMap.inr ℝ Data (ℝ × ℝ)
  let p := (endCentre c t θ,(0 : Plane))
  have he (y : Plane) : p + L y = (endCentre c t θ,y) := by ext <;> simp [p,L]
  have hm := endCentre_mem (θ := θ) hc hc1 ht hl hx
  have hf : ContDiffAt ℝ ∞ localPhase (p + L x) := by
    rw [he]
    exact localPhase_smooth hm.1.2
  have hg : ContDiffAt ℝ ∞ (fun z => localPhase (p+z)) (L x) :=
    hf.comp _ (f := fun z => p+z) (by fun_prop)
  have eq : (fun y => localPhase (p + L y)) = fun y => endPhase c t ((t,θ)+y) := by
    funext y
    rw [he,local_end_eq hc hc1]
  constructor
  · have hh := hg.comp x (f := L) L.contDiff.contDiffAt
    change ContDiffAt ℝ ∞ (fun y => localPhase (p+L y)) x at hh
    rw [eq] at hh
    have hs : ContDiffAt ℝ ∞ (fun y => endPhase c t ((t,θ)+y)) (-(t,θ)+((t,θ)+x)) := by
      rw [neg_add_cancel_left]; exact hh
    simpa only [Function.comp_def,add_neg_cancel_left] using hs.comp ((t,θ)+x)
      (f := fun y => -(t,θ)+y) (by fun_prop)
  intro j hj
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L j x hg
  rw [eq,iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,he] at hh
  exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans
    (h _ hm j hj))

theorem end_phase_control (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ c t θ : ℝ, 0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      let T := ball (t,θ) 1
      MemScaledHolder T k a 1 (endPhase c t) ∧
      scaledHolderNorm T k a 1 (endPhase c t) ≤ B := by
  obtain ⟨M,hM,h⟩ := end_phase_jets (k+1)
  have mp : 0 < M := by linarith
  refine ⟨((k:ℝ)+1+(2:ℝ)^(1-a))*M,by positivity,?_⟩
  intro c t θ hc hc1 ht hl T
  have hj (x : Plane) (hx : x ∈ T) :
      ContDiffAt ℝ ∞ (endPhase c t) x ∧
      ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j (endPhase c t) x‖ ≤ M := by
    have hh := h c t θ hc hc1 ht hl (x-(t,θ)) (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le)
    rwa [add_sub_cancel] at hh
  have hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*(1:ℝ) := by
    intro x hx y hy
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y (t,θ)]
  have hs : ContDiffOn ℝ (k+1) (endPhase c t) T :=
    fun x hx => ((hj x hx).1.of_le (by simp)).contDiffWithinAt
  obtain ⟨hm,hb⟩ := scaled_holder_from_jets_uniform (convex_ball _ _) isOpen_ball ha ha1
    one_pos mp.le hd hs (by
      intro j hle x hx
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,one_pow,one_mul]
      exact (hj x hx).2 _ hle)
  exact ⟨hm,hb⟩

theorem end_radius_compare {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : |s-t| ≤ 1) :
    annulusRadius c s ≤ Real.exp 1 * annulusRadius c t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have he := Real.exp_le_exp.mpr (show s ≤ 1+t by linarith)
  have he' := Real.exp_le_exp.mpr (show -s ≤ 1+ -t by linarith)
  rw [Real.exp_add] at he he'
  unfold annulusRadius
  rw [mul_left_comm (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (neckScale_pos hc hc1).le
  rw [Real.cosh_eq,Real.cosh_eq]
  linarith

def rescaleJet (s : ℝ) (z : SurfaceJet) : SurfaceJet := (z.1,s • z.2)

theorem rescale_projected (s : ℝ) (z : SurfaceJet) :
    projected (rescaleJet s z) = s^4 • projected z := by
  simp only [projected,detJet,rescaleJet,Prod.smul_fst,Prod.smul_snd,
    real_inner_smul_left,real_inner_smul_right]
  module

theorem rescale_trace {s : ℝ} (hs : 0 < s) (z : SurfaceJet) :
    jetTrace (rescaleJet s z) = s⁻¹ * jetTrace z := by
  have hn : oriented (rescaleJet s z) = oriented z := by
    rw [oriented,rescale_projected,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s^4),
      smul_smul,mul_inv,mul_right_comm,inv_mul_cancel₀ (by positivity : s^4 ≠ 0),one_mul]
    rfl
  unfold jetTrace
  rw [hn]
  simp only [traceForm,rescaleJet,Prod.smul_fst,Prod.smul_snd,
    real_inner_smul_left,real_inner_smul_right]
  generalize inner ℝ z.2.1 z.2.1 = A
  generalize inner ℝ z.2.2.1 z.2.2.1 = B
  generalize inner ℝ z.2.1 z.2.2.1 = C
  rw [show s*(s*A)*(s*(s*B))-(s*(s*C))^2 = s^4*(A*B-C^2) by ring]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem rescale_jet {X : Plane → E} {x : Plane} (hx : ContDiffAt ℝ 2 X x)
    (n : E) (s : ℝ) :
    jet n (s • X) x.1 x.2 1 = rescaleJet s (jet n X x.1 x.2 1) := by
  have he : fderiv ℝ (s • X) =ᶠ[𝓝 x] s • fderiv ℝ X := by
    filter_upwards [hx.eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by simp)) s
  rw [jet_eq (X := s • X) (hx.const_smul s),jet_eq hx,he.fderiv_eq,he.eq_of_nhds,
    fderiv_const_smul (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  simp [linearJet,rescaleJet]

end SteklovLean.Realization.Finite.AnnulusGraph


