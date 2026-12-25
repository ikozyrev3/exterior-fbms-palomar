module

public import SteklovLean.Realization.Finite.AnnulusGraphReference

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

theorem projected_sheet {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ) (r : ℝ) :
    let w := f t θ * curvature c t
    projected (surfaceJet (annulusNormal t θ) (graph c f) t θ r) =
      (annulusRadius c t ^ 2 * (1-w^2)) • areaNormal c t θ w p q := by
  obtain ⟨h₁,h₂,h₃⟩ := metric hc hc1 hp hq
  have hn : inner ℝ (annulusNormal t θ) (deriv (fun u => graph c f u θ) t) = p := by
    rw [(time hc hc1 hp).deriv,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      annulusNormal_inner_time hc hc1,annulusNormal_unit,mul_zero,mul_one,zero_add]
  have ha : inner ℝ (annulusNormal t θ) (deriv (graph c f t) θ) = q := by
    rw [(angle hc hc1 hq).deriv,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      annulusNormal_inner_angle hc hc1,annulusNormal_unit,mul_zero,mul_one,zero_add]
  simp only [projected,detJet,surfaceJet,hn,ha,h₁,h₂,h₃]
  rw [(time hc hc1 hp).deriv,(angle hc hc1 hq).deriv]
  unfold areaNormal
  module

theorem normal_from_jet {c t θ : ℝ} {f : Plane → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hl : 1/2 ≤ annulusRadius c t) (hf : ContDiffAt ℝ 2 f (t,θ))
    (hv : |f (t,θ)| ≤ 1/4) (r : ℝ) :
    let z := jet (annulusNormal t θ) (sheet c f) t θ r
    1/32 ≤ ‖projected z‖ ∧ oriented z = referenceNormal c f t θ := by
  intro z
  have hd := hf.differentiableAt (by simp)
  have ht := (direction hd ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
    rfl (by simp [Prod.norm_def])).1
  have ha := (direction hd ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    rfl (by simp [Prod.norm_def])).1
  let w := f (t,θ)*curvature c t
  let l := annulusRadius c t ^ 2 * (1-w^2)
  have hw : |w| ≤ 1/2 := by
    unfold w
    rw [abs_mul]
    exact (mul_le_mul hv (curvature_le_two hc hc1 hl) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hL : 3/16 ≤ l := by
    have hh := abs_le.mp hw
    exact (by norm_num : (3:ℝ)/16 ≤ 1/4*(3/4)).trans
      (mul_le_mul (by nlinarith) (by nlinarith [hh.1,hh.2]) (by norm_num) (sq_nonneg _))
  have hpos : 0 < l := by linarith
  let p := fderiv ℝ f (t,θ) (1,0)
  let q := fderiv ℝ f (t,θ) (0,1)
  have he : projected z = l • areaNormal c t θ w p q :=
    projected_sheet (f := fun x y => f (x,y)) hc hc1 ht ha r
  constructor
  · have hn : ‖annulusNormal t θ‖ = 1 := by
      have h := annulusNormal_unit t θ
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (annulusNormal t θ)]
    have hh := real_inner_le_norm (projected z) (annulusNormal t θ)
    rw [hn,mul_one,he,real_inner_smul_left,(projections hc hc1 t θ w p q).1] at hh
    rw [he]
    exact le_trans (show 1/32 ≤ l*l by nlinarith) hh
  · rw [oriented,he,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,smul_smul,mul_inv,
      mul_right_comm,inv_mul_cancel₀ hpos.ne',one_mul]
    rfl

theorem oriented_lipschitz (R : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : SurfaceJet, ‖x‖ ≤ R → ‖y‖ ≤ R →
      1/32 ≤ ‖projected x‖ → 1/32 ≤ ‖projected y‖ →
      ‖(oriented x,x.2) - (oriented y,y.2)‖ ≤ L * ‖x-y‖ := by
  let K := Metric.closedBall (0 : SurfaceJet) R ∩ {x | 1/32 ≤ ‖projected x‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const projected_smooth.continuous.norm)
  have hl : LocallyLipschitzOn K oriented := by
    intro x hx
    have hp : projected x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2)
    have hn : ContDiffAt ℝ 1 oriented x :=
      (((projected_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.norm ℝ hp).inv
        (norm_ne_zero_iff.mpr hp)).smul (projected_smooth.of_le (by simp)).contDiffAt
    obtain ⟨M,V,hV,hM⟩ := hn.exists_lipschitzOnWith
    exact ⟨M,V,mem_nhdsWithin_of_mem_nhds hV,hM⟩
  obtain ⟨M,hM⟩ := hl.exists_lipschitzOnWith_of_compact hk
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro x y hx hy hp hq
  have hh := hM.dist_le_mul x ⟨by simpa using hx,hp⟩ y ⟨by simpa using hy,hq⟩
  rw [dist_eq_norm,dist_eq_norm] at hh
  rw [Prod.norm_def,max_le_iff]
  refine ⟨hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),?_⟩
  exact (norm_snd_le (x-y)).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))

theorem reference_pair (R : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c r : ℝ} {f : Plane → ℝ}, 0 < c → c < 1 →
      let Z := fun x : Plane => jet (annulusNormal x.1 x.2) (sheet c f) x.1 x.2 r
      let J := fun x : Plane => jet (referenceNormal c f x.1 x.2) (sheet c f) x.1 x.2 r
      ∀ x y, 1/2 ≤ annulusRadius c x.1 → 1/2 ≤ annulusRadius c y.1 →
      ContDiffAt ℝ 2 f x → ContDiffAt ℝ 2 f y → |f x| ≤ 1/4 → |f y| ≤ 1/4 →
      ‖Z x‖ ≤ R → ‖Z y‖ ≤ R → ‖J x - J y‖ ≤ L * ‖Z x - Z y‖ := by
  obtain ⟨L,hL,h⟩ := oriented_lipschitz R
  refine ⟨L,hL,?_⟩
  intro c r f hc hc1 Z J x y hx hy hfx hfy hvx hvy hrx hry
  obtain ⟨hpx,hex⟩ := normal_from_jet hc hc1 hx hfx hvx r
  obtain ⟨hpy,hey⟩ := normal_from_jet hc hc1 hy hfy hvy r
  have hh := h (Z x) (Z y) hrx hry hpx hpy
  unfold Z at hh
  rw [hex,hey] at hh
  exact hh

theorem jet_radius_pair {X : Plane → E} (x y : Plane) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖jet 0 X x.1 x.2 r - jet 0 X y.1 y.2 r‖ ≤
    ‖jet 0 X x.1 x.2 1 - jet 0 X y.1 y.2 1‖ := by
  simp only [jet,surfaceJet,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,abs_one,one_mul]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl
    (max_le_max (mul_le_of_le_one_left (norm_nonneg _) hr1)
      (max_le_max (mul_le_of_le_one_left (norm_nonneg _) hr1)
        (mul_le_of_le_one_left (norm_nonneg _) hr1)))))

end SteklovLean.Realization.Finite.AnnulusGraph


