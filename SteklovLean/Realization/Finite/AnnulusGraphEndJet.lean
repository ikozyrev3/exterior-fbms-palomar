module

public import SteklovLean.Realization.Finite.AnnulusGraphEndPhase
public import SteklovLean.Realization.Finite.AnnulusGraphJacobiHolder
public import SteklovLean.Realization.Finite.AnnulusGraphStationary

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
open Metric ScaledHolder
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1200000

def endJet (c t : ℝ) (x : Plane) :=
  jet (annulusNormal x.1 x.2) (fun y => (endPhase c t y).1) x.1 x.2 1

theorem endJet_eq (c t : ℝ) (x : Plane) :
    endJet c t x = rescaleJet (annulusRadius c t)⁻¹ (baseJet c x) :=
  rescale_jet ((global_phase_smooth c x).fst.of_le (by simp)) _ _

theorem end_regular {c t : ℝ} {x : Plane} (hc : 0 < c) (hc1 : c < 1)
    (ht : |x.1-t| ≤ 1) :
    regularJet (endJet c t x) ∧ (Real.exp 1)⁻¹ ^ 4 / 2 ≤ detJet (endJet c t x) := by
  have h := graph_trace_eq (a := 0) (f := fun _ _ => 0) hc hc1
    (hasDerivAt_const x.1 (0:ℝ)) (hasDerivAt_const x.2 (0:ℝ)) (by norm_num) 1
  simp only [zero_mul,normal_zero hc hc1] at h
  rw [show graph c (fun _ _ => 0) = annulusPosition c by funext t θ; simp [graph]] at h
  have hreg : regularJet (baseJet c x) := h.1
  have hdet : annulusRadius c x.1 ^ 4 / 2 ≤ detJet (baseJet c x) := h.2.1
  rw [endJet_eq]
  constructor
  · simp only [regularJet,rescaleJet,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,
      hreg.1,hreg.2.1,hreg.2.2,mul_zero,and_self]
  · have he (s : ℝ) (z : SurfaceJet) : detJet (rescaleJet s z) = s^4 * detJet z := by
      simp only [detJet,rescaleJet,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
      ring
    rw [he]
    have hp := annulusRadius_pos hc hc1 t
    have hl : (Real.exp 1)⁻¹ ≤ (annulusRadius c t)⁻¹ * annulusRadius c x.1 := by
      rw [inv_mul_eq_div,le_div_iff₀ hp,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact end_radius_compare hc hc1 (by rwa [abs_sub_comm])
    apply le_trans _ (mul_le_mul_of_nonneg_left hdet (by positivity))
    rw [← mul_div_assoc,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) (by norm_num)

theorem end_trace (c t : ℝ) (u : Plane → ℝ) (x : Plane) (a : ℝ)
    (hc : 0 < c) (hc1 : c < 1) :
    jetTrace (endJet c t x + (a/annulusRadius c t) • variationJet u x) =
      annulusRadius c t * jetTrace (baseJet c x + a • variationJet u x) := by
  let s := (annulusRadius c t)⁻¹
  have he : endJet c t x + (a/annulusRadius c t) • variationJet u x =
      rescaleJet s (baseJet c x + a • variationJet u x) := by
    rw [endJet_eq]
    apply Prod.ext
    · simp [rescaleJet,variationJet,jet,surfaceJet]
    · simp only [rescaleJet,s,Prod.snd_add,Prod.smul_snd,smul_add,smul_smul,div_eq_inv_mul]
  rw [he,rescale_trace (inv_pos.mpr (annulusRadius_pos hc hc1 t)),inv_inv]

def EndJacobiAt (c t : ℝ) (u : Plane → ℝ) (x : Plane) : Prop :=
  ContDiffAt ℝ 2 u x ∧ 1/2 ≤ annulusRadius c x.1 ∧ |x.1-t| ≤ 1 ∧
  deriv (deriv (fun s => u (s,x.2))) x.1 + deriv (deriv (fun y => u (x.1,y))) x.2 +
    2*u x*(Real.cosh x.1)⁻¹ ^ 2 = 0

theorem stationary_end {c t : ℝ} {x : Plane} {u : Plane → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hg : EndJacobiAt c t u x) :
    jetTrace (endJet c t x) = 0 ∧
    HasDerivAt (fun a : ℝ => jetTrace (endJet c t x+a • variationJet u x)) 0 0 := by
  obtain ⟨h0,h⟩ := stationary_jet hc hc1 hg.2.1 hg.1 hg.2.2.2
  have hp := annulusRadius_pos hc hc1 t
  let L := annulusRadius c t
  have he : (fun a : ℝ => jetTrace (endJet c t x+a • variationJet u x)) =
      fun a => L * jetTrace (baseJet c x+(a*L) • variationJet u x) := by
    funext a
    simpa [L,hp.ne'] using end_trace c t u x (a*L) hc hc1
  have hh : HasDerivAt (fun a : ℝ => jetTrace (baseJet c x+a • variationJet u x)) 0 (0*L) := by
    rw [zero_mul]; exact h
  constructor
  · simpa [h0] using end_trace c t u x 0 hc hc1
  · rw [he]
    simpa [Function.comp_def] using (hh.comp 0 ((hasDerivAt_id' 0).mul_const L)).const_mul L

theorem end_unit_data {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {S T : Set Plane} {c t θ M : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) →
      (∀ x ∈ T, ‖endJet c t x‖ ≤ K ∧ ‖variationJet u x‖ ≤ K*M ∧ |u x| ≤ M) ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (endJet c t x) (endJet c t y) ≤ K*dist x y^α ∧
        dist (variationJet u x) (variationJet u y) ≤ K*M*dist x y^α := by
  obtain ⟨B,hB,hphase⟩ := end_phase_control 2 ha ha1
  obtain ⟨K,hK,h⟩ := phase_jet_data (α := α) hB
  refine ⟨K,hK,?_⟩
  intro S T c t θ M u hc hc1 ht hl ho hv hs hT hu hn hg
  obtain ⟨hm,hm'⟩ := hphase c t θ hc hc1 ht hl
  refine h (endPhase c t) ho hv hs hT hu hn ?_ hm hm'
  intro x hx
  have hq := (global_phase_smooth c x).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine ⟨(hg x hx).1,(hq.fst.const_smul _).prodMk hq.snd,?_⟩
  have he := annulusNormal_unit x.1 x.2
  rw [real_inner_self_eq_norm_sq] at he
  change ‖annulusNormal x.1 x.2‖ = 1
  nlinarith [norm_nonneg (annulusNormal x.1 x.2)]

theorem end_affine_trace {c t θ a : ℝ} {u : Plane → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hu : ContDiffAt ℝ 2 u (t,θ))
    (hs : |a*u (t,θ)*curvature c t| ≤ 1/2) :
    jetTrace (baseJet c (t,θ)+a • variationJet u (t,θ)) =
      euclideanTrace c (a • u) (t,θ) := by
  let f := a • u
  let n := referenceNormal c f t θ
  have hh := global_phase_smooth c (t,θ)
  have hd : ContDiffAt ℝ 2 (normalPhase c) (t,θ) := hh.of_le (by simp)
  have hf : ContDiffAt ℝ 2 f (t,θ) := hu.const_smul a
  have he : baseJet c (t,θ)+a • variationJet u (t,θ) =
      jet (annulusNormal t θ) (sheet c f) t θ 1 := by
    have h := affine_jet hd.fst (hu.smul hd.snd) (annulusNormal t θ) a
    have heq : sheet c f = (fun x => (normalPhase c x).1) +
        a • (fun x => u x • (normalPhase c x).2) := by
      funext x
      simp [sheet,graph,f,normalPhase,smul_smul]
    rw [heq]
    exact h.symm
  have hd' := hf.differentiableAt (by simp)
  have ht := (direction hd' ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
    rfl (by simp [Prod.norm_def])).1
  have ha := (direction hd' ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    rfl (by simp [Prod.norm_def])).1
  let w := f (t,θ)*curvature c t
  let l := annulusRadius c t ^ 2 * (1-w^2)
  have hw : |w| ≤ 1/2 := hs
  have hl : 0 < l := by
    have h1 : 0 < 1-w^2 := by nlinarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
    exact mul_pos (pow_pos (annulusRadius_pos hc hc1 _) _) h1
  let z := jet (annulusNormal t θ) (sheet c f) t θ 1
  have hz : projected z = l • areaNormal c t θ w
      (fderiv ℝ f (t,θ) (1,0)) (fderiv ℝ f (t,θ) (0,1)) :=
    projected_sheet (f := fun x y => f (x,y)) hc hc1 ht ha 1
  have hor : oriented z = n := by
    rw [oriented,hz,norm_smul,Real.norm_eq_abs,abs_of_pos hl,smul_smul,mul_inv,
      mul_right_comm,inv_mul_cancel₀ hl.ne',one_mul]
    rfl
  have hreg : regularJet (jet n (sheet c f) t θ 1) :=
    unit_normal (f := fun x y => f (x,y)) hc hc1 ht ha hw
  have hdet : 0 < detJet (jet n (sheet c f) t θ 1) :=
    lt_of_lt_of_le (by have := annulusRadius_pos hc hc1 t; positivity)
      (gram_lower (f := fun x y => f (x,y)) hc hc1 ht ha hw)
  rw [he]
  change jetTrace z = jetTrace (jet n (sheet c f) t θ 1)
  unfold jetTrace
  rw [hor,oriented_eq hreg hdet]
  rfl

theorem end_jacobi_holder {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) → 0 < M → |a/annulusRadius c t| *M ≤ ε →
      let F := fun x => annulusRadius c t * euclideanTrace c (a • u) x
      (∀ x ∈ T, |F x| ≤ C*(|a/annulusRadius c t| *M)^2) ∧
      ∀ x ∈ T, ∀ y ∈ T, |F x-F y| ≤ C*(|a/annulusRadius c t| *M)^2 * dist x y^α := by
  obtain ⟨K,hK,h⟩ := end_unit_data ha ha1
  obtain ⟨δ,L,hδ,hL,hh⟩ := stationary_trace_pair K (b := (Real.exp 1)⁻¹ ^ 4 / 2) (by positivity)
  have kp : 0 < K := by linarith
  refine ⟨min ((1/2)/Real.exp 1) (δ/K),K^2*L*(K+(1+δ)),by positivity,by positivity,?_⟩
  intro S T c t θ M a u hc hc1 ht0 hl0 ho hv hs ht hu hn hg hM hsmall' F
  obtain ⟨hz,hpair⟩ := h hc hc1 ht0 hl0 ho hv hs ht hu hn hg
  have hp := annulusRadius_pos hc hc1 t
  let d := a/annulusRadius c t
  let m := K*M
  have mp : 0 < m := by unfold m; positivity
  let z := fun x => (endJet c t x,m⁻¹ • variationJet u x)
  have ham : |d*m| ≤ δ := by
    rw [abs_mul,abs_of_pos mp,show |d| *m = |d| *M*K by unfold m; ring]
    exact (le_div_iff₀ kp).mp (le_trans hsmall' (min_le_right _ _))
  have he (x) : (d*m) • (z x).2 = d • variationJet u x := by
    simp only [z,smul_smul,mul_assoc,mul_inv_cancel₀ mp.ne',mul_one]
  have hmem (x) (hx : x ∈ T) :
      ‖(z x).1‖ ≤ K ∧ regularJet (z x).1 ∧ (Real.exp 1)⁻¹ ^ 4 / 2 ≤ detJet (z x).1 ∧
      ‖(z x).2‖ ≤ 1 ∧ jetTrace (z x).1 = 0 ∧
      HasDerivAt (fun s : ℝ => jetTrace ((z x).1+s • (d*m) • (z x).2)) 0 0 := by
    have hx' := hg x hx
    obtain ⟨hr,hd⟩ := end_regular (x := x) hc hc1 hx'.2.2.1
    obtain ⟨h0,hd'⟩ := stationary_end hc hc1 hx'
    refine ⟨(hz x hx).1,hr,hd,?_,h0,?_⟩
    · simp only [z,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos mp]
      exact (inv_mul_le_iff₀ mp).mpr (by rw [mul_one]; exact (hz x hx).2.1)
    · simp only [he,smul_smul]
      have hd0 : HasDerivAt (fun s : ℝ => jetTrace (endJet c t x+s • variationJet u x)) 0 (0*d) := by rw [zero_mul]; exact hd'
      simpa [Function.comp_def,z] using hd0.comp 0 ((hasDerivAt_id' 0).mul_const d)
  have hF (x) (hx : x ∈ T) : F x = jetTrace ((z x).1+(d*m) • (z x).2) := by
    rw [he]
    have hpx := annulusRadius_pos hc hc1 x.1
    have hratio := end_radius_compare (t := x.1) (s := t) hc hc1
      (by rw [abs_sub_comm]; exact (hg x hx).2.2.1)
    have hval : |a*u x*curvature c x.1| ≤ 1/2 := by
      have h1 := hsmall'.trans (min_le_left _ _)
      rw [abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_div_iff₀ hp (Real.exp_pos _)] at h1
      have h2 : |a| * M ≤ 1/2 * annulusRadius c x.1 := by
        apply le_of_mul_le_mul_right _ (Real.exp_pos 1)
        linarith
      have h3 : neckScale c ≤ annulusRadius c x.1 :=
        le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _)
      have hn := neckScale_pos hc hc1
      rw [abs_mul,abs_mul,curvature,abs_of_pos (by positivity : 0 < neckScale c / annulusRadius c x.1 ^ 2),
        ← mul_div_assoc,div_le_iff₀ (by positivity)]
      apply le_trans (mul_le_mul ((mul_le_mul_of_nonneg_left (hz x hx).2.2
        (abs_nonneg a)).trans h2) h3 hn.le (by positivity))
      exact le_of_eq (by ring)
    change F x = jetTrace (endJet c t x + (a/annulusRadius c t) • variationJet u x)
    rw [end_trace c t u x a hc hc1]
    exact congrArg (annulusRadius c t * ·)
      (end_affine_trace hc hc1 (hg x hx).1 hval).symm
  have heq : K^2*L*(K+(1+δ))*(|d| *M)^2 = (d*m)^2*L*(K+(1+δ)) := by
    rw [mul_pow |d|,sq_abs]; unfold m; ring
  unfold d at heq
  rw [heq]
  constructor
  · intro x hx
    rw [hF x hx]
    exact ((hh ham).1 _ (hmem x hx)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  intro x hx y hy
  rw [hF x hx,hF y hy,mul_assoc _ (K+(1+δ))]
  apply ((hh ham).2 _ (hmem x hx) _ (hmem y hy)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul K]
  refine add_le_add (hpair x hx y hy).1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [z,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos mp]
  apply (inv_mul_le_iff₀ mp).mpr
  simpa only [dist_eq_norm] using (hpair x hx y hy).2

end SteklovLean.Realization.Finite.AnnulusGraph


