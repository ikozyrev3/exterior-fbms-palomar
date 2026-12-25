module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleEdgeLipschitz

@[expose] public section

/-!
# The auxiliary graph is bi-Lipschitz at its scale

On a patch of size `r` the auxiliary graph of a function with scaled norm at most `ε r` moves the points of
the annulus by a map with small Lipschitz constant. Hence the chord of the graph is at least `|x-y|/32`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The annulus itself. -/
theorem annulus_chord {c : ℝ} (hn : 1/4 ≤ neckScale c) {x y : Plane} (hx : Real.artanh c ≤ x.1)
    (hy : Real.artanh c ≤ y.1) (hd : dist x y ≤ 1) :
    dist x y/24 ≤ ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ := by
  have h := ambient_chord_lower hn (⟨x.1,hx⟩,(x.2 : AddCircle (2*Real.pi)))
    (⟨y.1,hy⟩,(y.2 : AddCircle (2*Real.pi)))
  rw [annulusCylinderPosition_coe,annulusCylinderPosition_coe,dist_eq_norm] at h
  refine le_trans ?_ (show _ ≤ _ from (div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr h)
  change _ ≤ (|y.1-x.1|+angleChord (((y.2 : ℝ) : Real.Angle)-((x.2 : ℝ) : Real.Angle)))/8
  have h₁ : |y.1-x.1| ≤ dist x y := by rw [abs_sub_comm,← Real.dist_eq]; exact le_max_left _ _
  have h₂ : |y.2-x.2| ≤ dist x y := by rw [abs_sub_comm,← Real.dist_eq]; exact le_max_right _ _
  have h₃ := angleChord_lower_bound_toReal ((y.2-x.2 : ℝ) : Real.Angle)
  have p := Real.pi_gt_three
  have b := abs_le.mp (h₂.trans hd)
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩] at h₃
  rw [← Real.Angle.coe_sub]
  have h₄ : dist x y ≤ |y.1-x.1|+|y.2-x.2| := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm,abs_sub_comm x.2]
    exact max_le (by linarith [abs_nonneg (y.2-x.2)]) (by linarith [abs_nonneg (y.1-x.1)])
  linarith [abs_nonneg (y.1-x.1)]

/-- The upper bound for the same chord. -/
theorem annulus_chord_upper {c : ℝ} (hn : 1/4 ≤ neckScale c) {x y : Plane} (hx : Real.artanh c ≤ x.1)
    (hy : Real.artanh c ≤ y.1) (hd : dist x y ≤ 1) (px : ‖annulusPosition c x.1 x.2‖ ≤ 4) :
    |annulusRadius c x.1-annulusRadius c y.1| ≤ 8*dist x y ∧
    ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ ≤ 12*dist x y := by
  have rad (z : Plane) : annulusRadius c z.1 ≤ ‖annulusPosition c z.1 z.2‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have e : ‖annulusPosition c z.1 z.2‖^2 = annulusRadius c z.1^2+annulusHeight c z.1^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [annulusPosition,annulusCoordinates,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      linear_combination annulusRadius c z.1^2*Real.sin_sq_add_cos_sq z.2
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have n0 : 0 < neckScale c := by linarith
  have low (t : ℝ) : neckScale c ≤ annulusRadius c t := le_mul_of_one_le_right n0.le (Real.one_le_cosh _)
  have h := ambient_chord_identity (c := c) (⟨x.1,hx⟩,(x.2 : AddCircle (2*Real.pi)))
    (⟨y.1,hy⟩,(y.2 : AddCircle (2*Real.pi)))
  rw [annulusCylinderPosition_coe,annulusCylinderPosition_coe,dist_eq_norm] at h
  change ‖_‖^2 = (annulusRadius c y.1-annulusRadius c x.1)^2+annulusRadius c x.1*annulusRadius c y.1*
    angleChord (((y.2 : ℝ) : Real.Angle)-((x.2 : ℝ) : Real.Angle))^2+(neckScale c*(y.1-x.1))^2 at h
  have d₁ : |y.1-x.1| ≤ dist x y := by rw [abs_sub_comm,← Real.dist_eq]; exact le_max_left _ _
  have d₂ : |y.2-x.2| ≤ dist x y := by rw [abs_sub_comm,← Real.dist_eq]; exact le_max_right _ _
  have a₁ : |annulusRadius c y.1-annulusRadius c x.1| ≤ 8*dist x y := by
    refine (radial_increment n0 (d₁.trans hd)).trans ?_
    exact mul_le_mul (by linarith [rad x]) d₁ (abs_nonneg _) (by norm_num)
  have a₂ : |angleChord (((y.2 : ℝ) : Real.Angle)-((x.2 : ℝ) : Real.Angle))| ≤ dist x y := by
    have z := angleChord_lift_lipschitz (y.2-x.2) 0
    have z₀ : angleChord ((0 : ℝ) : Real.Angle) = 0 := by rw [angleChord_coe]; simp
    rw [z₀,sub_zero,sub_zero] at z
    exact z.trans d₂
  have a₃ : |neckScale c*(y.1-x.1)| ≤ 4*dist x y := by
    rw [abs_mul,abs_of_pos n0]
    exact mul_le_mul (by linarith [rad x,low x.1]) d₁ (abs_nonneg _) (by norm_num)
  have b₁ := sq_le_sq' (abs_le.mp a₁).1 (abs_le.mp a₁).2
  have b₂ := sq_le_sq' (abs_le.mp a₂).1 (abs_le.mp a₂).2
  have b₃ := sq_le_sq' (abs_le.mp a₃).1 (abs_le.mp a₃).2
  have b₄ : annulusRadius c x.1*annulusRadius c y.1 ≤ 4*12 :=
    mul_le_mul ((rad x).trans px) (by linarith [(abs_le.mp a₁).2,rad x]) (n0.le.trans (low _)) (by norm_num)
  have b₅ := mul_le_mul b₄ b₂ (sq_nonneg _) (by norm_num)
  refine ⟨by rw [abs_sub_comm]; exact a₁,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [h]
  linarith [sq_nonneg (dist x y),mul_pow 8 (dist x y) 2,mul_pow 4 (dist x y) 2,mul_pow 12 (dist x y) 2]

/-- A map with small first jet on an open convex set has a small Lipschitz constant on the points of
the closure where it is continuous. -/
theorem closure_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Plane}
    {g : Plane → E} {K : ℝ} (ho : IsOpen S) (hv : Convex ℝ S) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hK : ∀ x ∈ S, ‖fderiv ℝ g x‖ ≤ K) {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (cx : ContinuousAt g x) (cy : ContinuousAt g y) : ‖g x-g y‖ ≤ K*‖x-y‖ := by
  have base : ∀ y ∈ S, ∀ x ∈ S, ‖g x-g y‖ ≤ K*‖x-y‖ := fun y hy x hx =>
    hv.norm_image_sub_le_of_norm_fderiv_le hg hK hy hx
  have n₁ : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have n₂ : NeBot (𝓝[S] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  have step : ∀ y ∈ S, ‖g x-g y‖ ≤ K*‖x-y‖ := fun y hy =>
    le_of_tendsto_of_tendsto ((cx.tendsto.mono_left nhdsWithin_le_nhds).sub_const _).norm
      ((((continuous_id.tendsto x).mono_left nhdsWithin_le_nhds).sub_const _).norm.const_mul K)
      (eventually_mem_nhdsWithin.mono fun x hx => base y hy x hx)
  exact le_of_tendsto_of_tendsto ((cy.tendsto.mono_left nhdsWithin_le_nhds).const_sub _).norm
    ((((continuous_id.tendsto y).mono_left nhdsWithin_le_nhds).const_sub _).norm.const_mul K)
    (eventually_mem_nhdsWithin.mono fun y hy => step y hy)

/-- The auxiliary graph is smooth where its correction is. -/
theorem auxSheet_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {u : Plane → ℝ} {x : Plane}
    (hp : ‖annulusPosition c x.1 x.2‖ ≤ 4) (hu : ContDiffAt ℝ 2 u x)
    (hd : ContDiffAt ℝ 2 (correction (normalPhase c) u) x) : ContDiffAt ℝ 2 (auxSheet c u) x := by
  obtain ⟨_,_,h⟩ := phase_jets 0
  have hs := (h c x.1 x.2 hc hc1 hp 0 (by simp)).1
  rw [add_zero] at hs
  have hs' : ContDiffAt ℝ 2 (normalPhase c) x := hs.of_le (by simp)
  have e : auxSheet c u = fun z => (normalPhase c z).1+u z • (normalPhase c z).2+
      correction (normalPhase c) u z := by
    funext z
    change _ = _+_+(endpoint (normalPhase c z,u z)-(normalPhase c z).1-u z • (normalPhase c z).2)
    unfold auxSheet
    abel
  rw [e]
  exact (hs'.fst.add (hu.smul hs'.snd)).add hd

/-- A positive Gram determinant makes the derivative injective. -/
theorem injective_of_detJet {Φ : Plane → ExteriorAmbient} {x : Plane} {n : ExteriorAmbient} {r : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hd : 0 < detJet (jet n Φ x.1 x.2 r)) :
    Function.Injective (fderiv ℝ Φ x) := by
  rw [jet_eq (t := x.1) (θ := x.2) hΦ n r] at hd
  let L := fderiv ℝ Φ x
  have hd' : 0 < inner ℝ (L (1,0)) (L (1,0))*inner ℝ (L (0,1)) (L (0,1))-
    inner ℝ (L (1,0)) (L (0,1))^2 := hd
  refine (injective_iff_map_eq_zero L).mpr fun w hw => ?_
  have sp : w = w.1 • ((1,0) : Plane)+w.2 • ((0,1) : Plane) := by ext <;> simp
  rw [sp,map_add,map_smul,map_smul] at hw
  have h₁ := congrArg (fun z => inner ℝ (L (1,0)) z) hw
  have h₂ := congrArg (fun z => inner ℝ (L (0,1)) z) hw
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,
    real_inner_comm (L (1,0)) (L (0,1))] at h₁ h₂
  exact Prod.ext
    (mul_right_cancel₀ hd'.ne' (by
      rw [Prod.fst_zero,zero_mul]
      linear_combination inner ℝ (L (0,1)) (L (0,1))*h₁-inner ℝ (L (1,0)) (L (0,1))*h₂))
    (mul_right_cancel₀ hd'.ne' (by
      rw [Prod.snd_zero,zero_mul]
      linear_combination inner ℝ (L (1,0)) (L (1,0))*h₂-inner ℝ (L (1,0)) (L (0,1))*h₁))

/-- **The chord of the auxiliary graph.** -/
theorem aux_chord {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ ∀ {S : Set Plane} {c t θ r e : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → 1/4 ≤ neckScale c → Real.artanh c ≤ t → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) ρ → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → 0 < r → r ≤ 1 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ e → e ≤ ε*r →
      ∀ x ∈ closure S, ∀ y ∈ closure S, Real.artanh c ≤ x.1 → Real.artanh c ≤ y.1 →
        ‖annulusPosition c x.1 x.2‖ ≤ 4 → ‖annulusPosition c y.1 y.2‖ ≤ 4 →
        ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 u y →
        dist x y/32 ≤ ‖auxSheet c u x-auxSheet c u y‖ ∧
        ‖auxSheet c u x-auxSheet c u y‖ ≤ 13*dist x y := by
  obtain ⟨ρ,δ,C,hρ,hδ,hC,hcorr⟩ := annulus_correction 1 ha ha1
  obtain ⟨η,hη,hgerm⟩ := correction_germ
  obtain ⟨B,_,hB,_,_,hphase⟩ := phase_control 1 ha ha1
  refine ⟨min ρ (1/2),min (min (δ/2) (η/2)) (1/(1000*(C+B+1))),by positivity,by positivity,?_⟩
  intro S c t θ r e u hc hc1 hn ht hp ho hv hs hd hr hr1 hu hun he x hx y hy tx ty px py cx cy
  have e0 : 0 ≤ e := (ENNReal.toReal_nonneg : 0 ≤ scaledHolderNorm S 2 α r u).trans hun
  have p₀ : 0 < min (min (δ/2) (η/2)) (1/(1000*(C+B+1))) := by positivity
  have q₁ : e ≤ δ/2 := he.trans ((mul_le_of_le_one_right p₀.le hr1).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have q₂ : e ≤ η/2 := he.trans ((mul_le_of_le_one_right p₀.le hr1).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have q₃ : e ≤ 1/(1000*(C+B+1))*r := he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have q₄ : 1000*(C+B+1)*e ≤ r := by
    have := mul_le_mul_of_nonneg_left q₃ (by positivity : 0 ≤ 1000*(C+B+1))
    rwa [← mul_assoc,mul_one_div_cancel (by positivity),one_mul] at this
  have q₅ : 1000*e ≤ r := by linarith [mul_nonneg hC e0,mul_nonneg hB e0]
  have q₆ : 1000*(C*e) ≤ r := by linarith [mul_nonneg hB e0]
  have q₇ : 1000*(B*e) ≤ r := by linarith [mul_nonneg hC e0]
  have e1 : e ≤ 1/1000 := by linarith
  obtain ⟨_,hm,hb⟩ := hcorr c t θ hc hc1 ht hp u ho hv (hs.trans (ball_subset_ball (min_le_left _ _)))
    hr hr1 (by linarith : e < δ) hu hun hd
  let g := correction (normalPhase c) u
  have jet₁ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
      (hf : MemScaledHolder S 2 α r f) {B : ℝ} (hB : scaledHolderNorm S 2 α r f ≤ B) (z : Plane)
      (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ B/r := by
    have h := (scaled_jet_le_scaledHolderNorm ho hf (show 1 ≤ 2 by norm_num) hz).trans hB
    rw [norm_iteratedFDeriv_one,pow_one] at h
    rwa [le_div_iff₀ hr,mul_comm]
  have val (z : Plane) (hz : z ∈ closure S) (cz : ContDiffAt ℝ 2 u z) : |u z| ≤ e := by
    have hh := (closed_jet_bound ho hu (show 0 ≤ 2 by decide) hz cz).trans hun
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
  have germ (z : Plane) (hz : z ∈ closure S) (tz : Real.artanh c ≤ z.1)
      (pz : ‖annulusPosition c z.1 z.2‖ ≤ 4) (cz : ContDiffAt ℝ 2 u z) : ContinuousAt g z :=
    (hgerm hc hc1 tz pz cz ((val z hz cz).trans_lt (by linarith))).1.continuousAt
  have l₁ : ‖u x-u y‖ ≤ e/r*‖x-y‖ := closure_lipschitz ho hv
    (fun z hz => (hu.2.2.2.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) (jet₁ hu hun) hx hy
    cx.continuousAt cy.continuousAt
  have l₂ : ‖g x-g y‖ ≤ C*e^2/r*‖x-y‖ := closure_lipschitz ho hv
    (fun z hz => (hm.2.2.2.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) (jet₁ hm hb) hx hy
    (germ x hx tx px cx) (germ y hy ty py cy)
  have near (z : Plane) (hz : z ∈ closure S) : dist z (t,θ) ≤ 1/2 :=
    mem_closedBall.mp (closure_minimal (hs.trans ((ball_subset_ball (min_le_right _ _)).trans
        ball_subset_closedBall)) isClosed_closedBall hz)
  have dxy : dist x y ≤ 1 := by linarith [dist_triangle_right x y (t,θ),near x hx,near y hy]
  have nl : ‖annulusNormal x.1 x.2-annulusNormal y.1 y.2‖ ≤ B*‖x-y‖ := by
    obtain ⟨hm₁,hb₁,_⟩ := hphase c t θ hc hc1 hp
    have diff (z : Plane) (hz : z ∈ ball (t,θ) 1) : DifferentiableAt ℝ (normalPhase c) z :=
      (hm₁.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have mem (z : Plane) (hz : z ∈ closure S) : z ∈ ball (t,θ) 1 :=
      mem_ball.mpr ((near z hz).trans_lt (by norm_num))
    have h := closure_lipschitz (g := normalPhase c) (K := B) isOpen_ball (convex_ball (t,θ) 1) diff
      (fun z hz => by
        have h := (scaled_jet_le_scaledHolderNorm isOpen_ball hm₁ (le_refl 1) hz).trans hb₁
        rwa [norm_iteratedFDeriv_one,one_pow,one_mul] at h)
      (subset_closure (mem x hx)) (subset_closure (mem y hy)) (diff x (mem x hx)).continuousAt
      (diff y (mem y hy)).continuousAt
    exact (norm_snd_le (normalPhase c x-normalPhase c y)).trans h
  have base := annulus_chord hn tx ty dxy
  have upper := (annulus_chord_upper hn tx ty dxy px).2
  have dec (z : Plane) : auxSheet c u z = annulusPosition c z.1 z.2+(u z • annulusNormal z.1 z.2+g z) := by
    change _ = _+(_+(endpoint (normalPhase c z,u z)-annulusPosition c z.1 z.2-u z • annulusNormal z.1 z.2))
    unfold auxSheet
    abel
  have n1 : ‖annulusNormal x.1 x.2‖ = 1 := by
    have h := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have l₃ : ‖u x • annulusNormal x.1 x.2-u y • annulusNormal y.1 y.2‖ ≤ (e/r+B*e)*‖x-y‖ := by
    have h : u x • annulusNormal x.1 x.2-u y • annulusNormal y.1 y.2 =
        (u x-u y) • annulusNormal x.1 x.2+u y • (annulusNormal x.1 x.2-annulusNormal y.1 y.2) := by
      module
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,n1,mul_one,Real.norm_eq_abs (u y)]
    have := mul_le_mul (val y hy cy) nl (norm_nonneg _) e0
    linarith
  have s₁ : e/r ≤ 1/1000 := by rw [div_le_iff₀ hr]; linarith
  have s₂ : C*e^2/r ≤ 1/1000 := by
    rw [div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_left e1 (mul_nonneg hC e0)
    linarith [show C*e^2 = C*e*e by ring,mul_nonneg hC e0]
  have all : ‖(u x • annulusNormal x.1 x.2+g x)-(u y • annulusNormal y.1 y.2+g y)‖ ≤ 1/100*‖x-y‖ := by
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add l₃ l₂).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [dec x,dec y,add_sub_add_comm]
  have tri := norm_sub_le_norm_add (annulusPosition c x.1 x.2-annulusPosition c y.1 y.2)
    ((u x • annulusNormal x.1 x.2+g x)-(u y • annulusNormal y.1 y.2+g y))
  have tri' := norm_add_le (annulusPosition c x.1 x.2-annulusPosition c y.1 y.2)
    ((u x • annulusNormal x.1 x.2+g x)-(u y • annulusNormal y.1 y.2+g y))
  rw [dist_eq_norm] at base upper ⊢
  constructor <;> linarith [norm_nonneg (x-y)]

end SteklovLean.Realization.Finite.StackOuter
