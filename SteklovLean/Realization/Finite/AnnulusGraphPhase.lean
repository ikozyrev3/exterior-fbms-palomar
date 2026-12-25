module

public import SteklovLean.Realization.Finite.AnnulusGraphExp
public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics
public import SteklovLean.Realization.Finite.ScaledHolderFromJets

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

def centre (c t θ : ℝ) : Data :=
  ![annulusRadius c t,annulusHeight c t,neckScale c,Real.cos θ,Real.sin θ,
    Real.tanh t,(Real.cosh t)⁻¹]

def ratio (z : Data × Plane) := Real.cosh z.2.1 + z.1 5 * Real.sinh z.2.1

def localPhase (z : Data × Plane) : E × E :=
  let C := z.1 3 * Real.cos z.2.2 - z.1 4 * Real.sin z.2.2
  let S := z.1 4 * Real.cos z.2.2 + z.1 3 * Real.sin z.2.2
  let L := z.1 0 * ratio z
  let H := z.1 1 + z.1 2 * z.2.1
  let R := -(z.1 6 / ratio z)
  let W := (z.1 5 * Real.cosh z.2.1 + Real.sinh z.2.1) / ratio z
  (WithLp.toLp 2 ![L*C,L*S,H],WithLp.toLp 2 ![R*C,R*S,W])

theorem ratio_pos {z : Data × Plane} (h : |z.1 5| ≤ 1) : 0 < ratio z := by
  have hs : |Real.sinh z.2.1| < Real.cosh z.2.1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq z.2.1,sq_abs (Real.sinh z.2.1),Real.cosh_pos z.2.1]
  have hm : |z.1 5 * Real.sinh z.2.1| ≤ |Real.sinh z.2.1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  unfold ratio
  linarith [(abs_le.mp hm).1]

set_option maxHeartbeats 1800000 in
theorem localPhase_smooth {z : Data × Plane} (h : |z.1 5| ≤ 1) :
    ContDiffAt ℝ ∞ localPhase z := by
  have hr : ContDiff ℝ ∞ ratio := by unfold ratio; fun_prop
  have hn := (ratio_pos h).ne'
  unfold localPhase
  apply ContDiffAt.prodMk
  all_goals
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop (disch := assumption)

theorem localPhase_eq (c t θ : ℝ) (x : Plane) :
    localPhase (centre c t θ,x) = normalPhase c ((t,θ)+x) := by
  have hr : ratio (centre c t θ,x) = Real.cosh (t+x.1) / Real.cosh t := by
    simp [ratio,centre,Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  have hc := (Real.cosh_pos t).ne'
  have hd := (Real.cosh_pos (t+x.1)).ne'
  simp only [localPhase,hr,normalPhase,annulusPosition,annulusCoordinates,annulusNormal,
    Prod.fst_add,Prod.snd_add,Real.cos_add,Real.sin_add]
  congr 1 <;> apply congrArg (WithLp.toLp 2) <;> funext i <;> fin_cases i <;>
    simp [centre,annulusRadius,annulusHeight,Real.tanh_eq_sinh_div_cosh,Real.sinh_add] <;>
    field_simp <;> first | exact Or.inl trivial | ring

def phaseSet : Set (Data × Plane) :=
  (closedBall 0 4 ∩ {v : Data | |v 5| ≤ 1}) ×ˢ closedBall 0 1

theorem phaseSet_compact : IsCompact phaseSet :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)).prod (isCompact_closedBall _ _)

theorem centre_mem {c t θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hp : ‖annulusPosition c t θ‖ ≤ 4) {x : Plane} (hx : ‖x‖ ≤ 1) :
    (centre c t θ,x) ∈ phaseSet := by
  have hR := annulusPosition_norm_sq c hc hc1 t θ
  have hs : ‖annulusPosition c t θ‖ ^ 2 ≤ 4^2 := pow_le_pow_left₀ (norm_nonneg _) hp _
  have hl : |annulusRadius c t| ≤ 4 := by
    nlinarith [sq_abs (annulusRadius c t),sq_nonneg (annulusHeight c t)]
  have hh : |annulusHeight c t| ≤ 4 := by
    nlinarith [sq_abs (annulusHeight c t),sq_nonneg (annulusRadius c t)]
  have hn : |neckScale c| ≤ 4 := by
    have h := (neckScale_pos hc hc1).le
    exact (abs_of_nonneg h).le.trans ((le_mul_of_one_le_right h (Real.one_le_cosh t)).trans
      (le_abs_self (annulusRadius c t) |>.trans hl))
  have hi : |(Real.cosh t)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  refine ⟨⟨?_,(Real.abs_tanh_lt_one t).le⟩,by simpa [mem_closedBall] using hx⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  rw [abs_inv] at hi
  intro i
  fin_cases i <;> simp [centre] <;>
    linarith [Real.abs_cos_le_one θ,Real.abs_sin_le_one θ,Real.abs_tanh_lt_one t]

theorem phase_jets (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ c t θ : ℝ, 0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      ∀ x : Plane, ‖x‖ ≤ 1 →
      ContDiffAt ℝ ∞ (normalPhase c) ((t,θ)+x) ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (normalPhase c) ((t,θ)+x)‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := BoundaryCollar.compact_bounds phaseSet_compact
    (f := localPhase) (fun _ hz => localPhase_smooth hz.1.2) n
  refine ⟨B,hB,?_⟩
  intro c t θ hc hc1 hp x hx
  let L := ContinuousLinearMap.inr ℝ Data (ℝ × ℝ)
  let p := (centre c t θ,(0 : Plane))
  have he (y : Plane) : p + L y = (centre c t θ,y) := by ext <;> simp [p,L]
  have hm := centre_mem hc hc1 hp hx
  have hf : ContDiffAt ℝ ∞ localPhase (p + L x) := by
    rw [he]
    exact localPhase_smooth hm.1.2
  have hg : ContDiffAt ℝ ∞ (fun z => localPhase (p+z)) (L x) :=
    hf.comp _ (f := fun z => p+z) (by fun_prop)
  have eq : (fun y => localPhase (p + L y)) = fun y => normalPhase c ((t,θ)+y) := by
    funext y
    rw [he,localPhase_eq]
  constructor
  · have hh := hg.comp x (f := L) L.contDiff.contDiffAt
    change ContDiffAt ℝ ∞ (fun y => localPhase (p+L y)) x at hh
    rw [eq] at hh
    have hs : ContDiffAt ℝ ∞ (fun y => normalPhase c ((t,θ)+y)) (-(t,θ)+((t,θ)+x)) := by
      rw [neg_add_cancel_left]; exact hh
    simpa only [Function.comp_def,add_neg_cancel_left] using hs.comp ((t,θ)+x)
      (f := fun y => -(t,θ)+y) (by fun_prop)
  intro j hj
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L j x hg
  rw [eq,iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,he] at hh
  exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans
    (h _ hm j hj))

theorem phase_control (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ B ρ : ℝ, 0 ≤ B ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ c t θ : ℝ, 0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      let T := ball (t,θ) 1
      MemScaledHolder T k a 1 (normalPhase c) ∧
      scaledHolderNorm T k a 1 (normalPhase c) ≤ B ∧
      MapsTo (normalPhase c) (ball (t,θ) ρ) (ball (normalPhase c (t,θ)) (1/8)) := by
  obtain ⟨M,hM,h⟩ := phase_jets (k+1)
  have mp : 0 < M := by linarith
  let ρ := 1/(8*M)
  have hr : ρ ≤ 1 := by unfold ρ; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨((k:ℝ)+1+(2:ℝ)^(1-a))*M,ρ,by positivity,by unfold ρ; positivity,hr,?_⟩
  intro c t θ hc hc1 hp T
  have hj (x : Plane) (hx : x ∈ T) :
      ContDiffAt ℝ ∞ (normalPhase c) x ∧
      ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j (normalPhase c) x‖ ≤ M := by
    have hh := h c t θ hc hc1 hp (x-(t,θ)) (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le)
    rwa [add_sub_cancel] at hh
  have hd : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*(1:ℝ) := by
    intro x hx y hy
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y (t,θ)]
  have hs : ContDiffOn ℝ (k+1) (normalPhase c) T :=
    fun x hx => ((hj x hx).1.of_le (by simp)).contDiffWithinAt
  obtain ⟨hm,hb⟩ := scaled_holder_from_jets_uniform (convex_ball _ _) isOpen_ball ha ha1
    one_pos mp.le hd hs (by
      intro j hle x hx
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,one_pow,one_mul]
      exact (hj x hx).2 _ hle)
  refine ⟨hm,hb,?_⟩
  intro x hx
  have hf : ∀ y ∈ T, ‖fderiv ℝ (normalPhase c) y‖ ≤ M := by
    intro y hy
    rw [← norm_iteratedFDeriv_one]
    exact (hj y hy).2 1 (by omega)
  have hh := (convex_ball (t,θ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hj y hy).1.differentiableAt (by simp)) hf (mem_ball_self one_pos)
    (ball_subset_ball hr hx)
  apply mem_ball.mpr
  rw [dist_eq_norm]
  apply hh.trans_lt
  rw [← dist_eq_norm]
  exact (mul_lt_mul_of_pos_left (mem_ball.mp hx) mp).trans_eq
    (by unfold ρ; field_simp)

theorem annulus_correction (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ ρ δ C : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ c t θ : ℝ, 0 < c → c < 1 → Real.artanh c ≤ t → ‖annulusPosition c t θ‖ ≤ 4 →
      ∀ {S : Set Plane} {r ε : ℝ} (u : Plane → ℝ),
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) ρ →
      0 < r → r ≤ 1 → ε < δ →
      MemScaledHolder S (k+1) a r u → scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ S, ∀ y, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2)
        (u x) y ↔ endpoint (normalPhase c x,u x) = y) ∧
      MemScaledHolder S (k+1) a r (correction (normalPhase c) u) ∧
      scaledHolderNorm S (k+1) a r (correction (normalPhase c) u) ≤ C*ε^2 := by
  obtain ⟨B,ρ,hB,hρ,hρ1,h⟩ := phase_control (k+1) ha ha1
  obtain ⟨δ,C,hδ,hC,hb⟩ := uniform_correction (P := ℝ × ℝ) k ha ha1 hB
  refine ⟨ρ,δ,C,hρ,hδ,hC,?_⟩
  intro c t θ hc hc1 ht hp S r ε u ho hv hs hr hr1 he hu hn hd
  obtain ⟨hm,hq,hmap⟩ := h c t θ hc hc1 hp
  have hN : ‖annulusNormal t θ‖ ≤ 1 := by
    have hh := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith
  exact hb (normalPhase c) u ho hv isOpen_ball (hs.trans (ball_subset_ball hρ1)) hr hr1 he hm hq
    ⟨normalPhase c (t,θ),annulusPosition_norm_ge_one_of_boundary hc hc1 ht,hp,hN,
      fun _ hx => hmap (hs hx)⟩ hu hn hd


