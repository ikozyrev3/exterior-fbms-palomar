module

public import SteklovLean.Realization.Finite.AnnulusGraphExterior
public import SteklovLean.Realization.Finite.ArticleStackingRelative
public import SteklovLean.Realization.Finite.ScaledAuxHolder
public import SteklovLean.Realization.Finite.SharpMiddleNorm
public import SteklovLean.Realization.Finite.SheetChord
public import SteklovLean.Realization.Finite.WallKernel

@[expose] public section

/-!
# Curvature of the outer sheets of the stacking at scale `r`

`scaled_aux_point` is the pointwise companion of `scaled_aux_holder`: the normalized curvature of the
auxiliary graph of `a u`, `u` a Jacobi field with scaled norm `M` at scale `r`, is at most `C a² M³`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder StripJacobi BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

theorem scaled_aux_point {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ρ ε C : ℝ, 0 < ρ ∧ 0 < ε ∧ 0 ≤ C ∧ ∀ {S : Set Plane} {c M a r : ℝ} {u : Plane → ℝ} {x : Plane},
      1/2 ≤ c → c < 1 → Real.artanh c ≤ x.1 → IsOpen S → Convex ℝ S → S ⊆ ball x ρ → x ∈ closure S →
      (∀ y ∈ S, ∀ z ∈ S, dist y z ≤ 2*r) → 0 < r → r ≤ 1 → r ≤ annulusRadius c x.1 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M → JacobiAt c u x →
      1 ≤ M → |a| ≤ r^2 → |a| *M ≤ r → |a| *M < ε →
      (∀ q, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) ((a • u) x) q ↔
        auxSheet c (a • u) x = q) ∧ ContDiffAt ℝ 2 (auxSheet c (a • u)) x ∧
      0 < detJet (jet (referenceNormal c (a • u) x.1 x.2) (auxSheet c (a • u)) x.1 x.2 r) ∧
      0 < inner ℝ (oriented (jet (referenceNormal c (a • u) x.1 x.2) (auxSheet c (a • u)) x.1 x.2 r))
        (referenceNormal c (a • u) x.1 x.2) ∧
      |auxSource c (a • u) x.1 x.2 r| ≤ C*a^2*M^3 := by
  obtain ⟨ρ,η,C,hρ,hη,hC,hcorr⟩ := annulus_correction 1 ha ha1
  obtain ⟨δ,K,hδ,hK,hcomp⟩ := compare_source
  obtain ⟨ζ,hζ,hgerm⟩ := correction_germ
  have K0 : 0 < K := by linarith
  refine ⟨ρ,min (min η (1/96)) (min ζ (δ/(C+1))),K*(C+100*(4*24^2+24^3)),hρ,by positivity,
    by positivity,?_⟩
  intro S c M a r u x hc hc1 ht ho hv hs hx hd hr hr1 hrL hu hn hj hM ha2 hm hsm
  have c0 : 0 < c := by linarith
  simp only [lt_min_iff] at hsm
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hsm
  obtain ⟨h2,hl,hp,hjac⟩ := hj
  let f := a • u
  have hf : MemScaledHolder S 2 α r f := hu.const_smul ho.uniqueDiffOn a
  have hnf : scaledHolderNorm S 2 α r f ≤ |a| *M := by
    unfold f
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  have hf2 : ContDiffAt ℝ 2 f x := h2.const_smul a
  have hval : |f x| ≤ |a| *M := by
    have hh := (closed_jet_bound ho hf (show 0 ≤ 2 by decide) hx hf2).trans hnf
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh
  obtain ⟨hdiff,hex⟩ := hgerm c0 hc1 ht hp hf2 (hval.trans_lt h₃)
  obtain ⟨_,hm',hb⟩ := hcorr c x.1 x.2 c0 hc1 ht hp f ho hv hs hr hr1 h₁ hf hnf hd
  have A0 : 0 ≤ |a| *M := by positivity
  have hsmall : C*(|a| *M)^2 < δ*r := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h₄
    have h₅ : C*(|a| *M) < δ := by linarith
    calc C*(|a| *M)^2 = C*(|a| *M)*(|a| *M) := by ring
      _ ≤ C*(|a| *M)*r := mul_le_mul_of_nonneg_left hm (by positivity)
      _ < δ*r := mul_lt_mul_of_pos_right h₅ hr
  obtain ⟨hdet,hpos,hb'⟩ := hcomp (a := a) (u := u) c0 hc1 hl hp ho hx hr1 h2 hdiff hf (hnf.trans hm)
    (hval.trans (by linarith)) hm' hb hsmall
  refine ⟨hex,auxSheet_contDiffAt c0 hc1 hp hf2 hdiff,hdet,hpos,hb'.trans ?_⟩
  have hjet (i : ℕ) (hi : i ≤ 2) :
      r^i*‖iteratedFDeriv ℝ i u x‖ ≤ annulusRadius c x.1^i*(4*M) := by
    apply ((closed_jet_bound ho hu hi hx h2).trans hn).trans
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 1/2) hl i) (by linarith : 0 ≤ M)
    interval_cases i <;> norm_num at hh ⊢ <;> linarith
  have hxo := offset_exterior c0 hc1 ht ((hval.trans h₂.le).trans (by linarith)) x.2
  have hx1 : 1 ≤ ‖sheet c f x‖ := by
    change 1+(f x)^2 ≤ ‖sheet c f x‖^2 at hxo
    nlinarith [sq_nonneg (f x),norm_nonneg (sheet c f x)]
  have hsrc := frechet_outer (u := u) (a := a) c0 hc1 h2 hr hrL hjet hjac hx1 hl
    (by linarith) ha2
  have M2 : M^2 ≤ M^3 := pow_le_pow_right₀ hM (by norm_num)
  have a2 : 0 ≤ a^2 := sq_nonneg a
  rw [mul_pow,sq_abs] at *
  rw [mul_assoc K,mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ K0.le
  refine (add_le_add le_rfl hsrc).trans ?_
  have := mul_le_mul_of_nonneg_left M2 (by positivity : 0 ≤ (C+100*(4*24^2))*a^2)
  linarith

theorem height_bound_of_norm {t θ : ℝ} (ht : 0 ≤ t) (h : ‖annulusPosition (4/5) t θ‖ ≤ 4) : t ≤ 16 := by
  have h₁ : annulusRadius (4/5) t ≤ ‖annulusPosition (4/5) t θ‖ := by
    have e : ‖annulusPosition (4/5) t θ‖^2 =
        annulusRadius (4/5) t^2+annulusHeight (4/5) t^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [annulusPosition,annulusCoordinates,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      linear_combination annulusRadius (4/5) t^2*Real.sin_sq_add_cos_sq θ
    have h0 : 0 ≤ annulusRadius (4/5) t := by
      have := stack_neck
      exact mul_nonneg (by linarith) (Real.cosh_pos t).le
    exact (sq_le_sq₀ h0 (norm_nonneg _)).mp (by rw [e]; linarith [sq_nonneg (annulusHeight (4/5) t)])
  have h₂ := stack_neck
  have h₃ : annulusRadius (4/5) t = neckScale (4/5)*Real.cosh t := rfl
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Real.cosh_pos t).le
  have h₅ : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht
  linarith [Real.sinh_lt_cosh t]

/-- Powers of `|log τ|` are absorbed by `√τ`. -/
theorem root_log_sq_small {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ*|Real.log τ|^2 ≤ κ ∧ 1 ≤ |Real.log τ| ∧ τ < 1 := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1/4) (by norm_num)
  have h' : ∀ᶠ τ : ℝ in 𝓝[>] 0, |Real.log τ*τ^(1/4:ℝ)| < Real.sqrt κ := by
    have := h.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (Real.sqrt_pos.mpr hκ)
  filter_upwards [h',Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),self_mem_nhdsWithin,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with τ h₁ h₂ ht h1
  change 0 < τ at ht
  refine ⟨?_,by rw [abs_of_nonpos (by linarith)]; linarith,h1⟩
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁.le 2
  rw [Real.sq_sqrt hκ.le,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _),mul_pow] at h₃
  have e : (τ^(1/4:ℝ))^2 = Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul ht.le]; norm_num
  rw [e] at h₃
  linarith

theorem jacobi_wall {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    {x : Plane} (hx : x ∈ wallRegion v δ) (hp : ‖annulusPosition (4/5) x.1 x.2‖ ≤ 4) :
    JacobiAt (4/5) (wallField b v w) x := by
  obtain ⟨h₁,h₂⟩ := wallField_solution b v w hd hd1 hx
  refine ⟨h₁.of_le (by simp),?_,hp,?_⟩
  · exact le_trans (by norm_num) (annulusRadius_ge_boundary_radius (c := 4/5) (by norm_num)
      (by norm_num) hx.1)
  · unfold cylinderJacobi at h₂
    have e : 2/Real.cosh x.1^2*wallField b v w (x.1,x.2) =
        2*wallField b v w x*(Real.cosh x.1)⁻¹^2 := by
      rw [inv_pow]; ring
    rw [← e]
    exact h₂

/-- **The outer sheets near the wall.** Let `f = b υ + ∑ wⱼ P(t,θ-vⱼ)` with `|b| ≤ L τ|log τ|` and
`∑|wⱼ| ≤ L τ`. On patches of size `r ≥ √τ` at distance at least `r` from the poles, the normalized
curvature of the auxiliary graph of `f` is at most `C τ²|log τ|⁶` in the scaled `C^{0,α}` norm. -/
theorem wall_source {α L : ℝ} (ha : 0 < α) (ha1 : α < 1) (hL : 0 < L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ r : ℝ, 0 < r → r ≤ 1/2 → τ ≤ r^2 →
      ∀ S T : Set Plane, IsOpen S → Convex ℝ S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
        (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ ρ) → S ⊆ wallRegion v r → T ⊆ closure S →
        T ⊆ wallRegion v r → (∀ x ∈ T, ‖annulusPosition (4/5) x.1 x.2‖ ≤ 4) →
        let f := wallField b v w
        (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition (4/5) x.1 x.2) (annulusNormal x.1 x.2) (f x) q ↔
            auxSheet (4/5) f x = q) ∧ ContDiffAt ℝ 2 (auxSheet (4/5) f) x ∧
          0 < detJet (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 r) ∧
          0 < inner ℝ (oriented (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 r))
            (referenceNormal (4/5) f x.1 x.2)) ∧
        (∀ x ∈ T, ∀ y ∈ T, dist x y/32 ≤ ‖auxSheet (4/5) f x-auxSheet (4/5) f y‖ ∧
          ‖auxSheet (4/5) f x-auxSheet (4/5) f y‖ ≤ 13*dist x y) ∧
        MemScaledHolder T 0 α r (fun x => auxSource (4/5) f x.1 x.2 r) ∧
        scaledHolderNorm T 0 α r (fun x => auxSource (4/5) f x.1 x.2 r) ≤
          C*(τ^2*|Real.log τ|^6) := by
  choose Cn hCn hj using fun n => wallField_jets n
  let Q := ∑ n ∈ Finset.range 4, Cn n
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hCn i) (by simp)
  obtain ⟨ρ₁,ε₁,C₁,hρ₁,hε₁,hC₁,point⟩ := scaled_aux_point ha ha1
  obtain ⟨ρ₂,ε₂,C₂,hρ₂,hε₂,hC₂,hold⟩ := scaled_aux_holder ha ha1
  obtain ⟨ρ₃,ε₃,hρ₃,hε₃,chord⟩ := aux_chord ha ha1
  let P := 5*(Q*(19*L)*4)+1
  have hP : 0 < P := by unfold P; positivity
  let ρ := min (min ρ₁ ρ₂) (min ρ₃ 1)/2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have r₁ : ρ < ρ₁ := by
    have := (min_le_left (min ρ₁ ρ₂) (min ρ₃ 1)).trans (min_le_left _ _); unfold ρ; linarith
  have r₂ : ρ < ρ₂ := by
    have := (min_le_left (min ρ₁ ρ₂) (min ρ₃ 1)).trans (min_le_right _ _); unfold ρ; linarith
  have r₄ : ρ < ρ₃ := by
    have := (min_le_right (min ρ₁ ρ₂) (min ρ₃ 1)).trans (min_le_left _ _); unfold ρ; linarith
  have r₃ : ρ ≤ 1 := by
    have := (min_le_right (min ρ₁ ρ₂) (min ρ₃ 1)).trans (min_le_right _ _); unfold ρ; linarith
  refine ⟨ρ,2*((C₁+C₂+1)*P^3),hρ,by positivity,?_⟩
  filter_upwards [root_log_sq_small (show 0 < min (min 1 ε₃) (min ε₁ ε₂/2)/P by positivity),
    self_mem_nhdsWithin] with τ ⟨sm,hl,t1⟩ ht
  change 0 < τ at ht
  intro J _ b v w hb hw r hr hr2 hτ S T ho hv hd hdρ hS hT hTr hpos f
  let l := |Real.log τ|
  change 1 ≤ l at hl
  let s := Real.sqrt τ
  have s0 : 0 < s := Real.sqrt_pos.mpr ht
  have ss : s*s = τ := Real.mul_self_sqrt ht.le
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr t1.le
  have hr1 : r ≤ 1 := by linarith
  have sr : s ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le,hτ⟩
  have t0 : 0 ≤ τ^2*l^6 := by positivity
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₁,hx₁⟩
  · have res := SharpMiddle.scaled_pair_norm (T := (∅ : Set Plane)) ha ha1 hr le_rfl
      (fun x => auxSource (4/5) f x.1 x.2 r) (by simp) (by simp)
    exact ⟨by simp,by simp,res.1,res.2.trans (by rw [mul_zero]; positivity)⟩
  let u := wallField (b/τ) v (fun j => w j/τ)
  have ef : f = τ • u := by
    funext x
    simp only [f,u,wallField,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ => by field_simp
  have cl (x : Plane) (hx : x ∈ closure S) (y : Plane) (hy : y ∈ S) : dist y x ≤ ρ :=
    closure_minimal (fun z hz => hdρ y hy z hz)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const) hx
  have low (x : Plane) (hx : x ∈ wallRegion v r) : 0 ≤ x.1 := wall_pos.trans hx.1
  have high (x : Plane) (hx : x ∈ S) : 1+x.1 ≤ 18 := by
    have h₁ := height_bound_of_norm (low x₁ (hTr hx₁)) (hpos x₁ hx₁)
    have h₂ := cl x₁ (hT hx₁) x hx
    have h₃ : |x.1-x₁.1| ≤ dist x x₁ := by rw [← Real.dist_eq]; exact le_max_left _ _
    have h₄ := le_abs_self (x.1-x₁.1)
    linarith
  have logr : |Real.log r| ≤ l := by
    have h₁ : Real.log τ ≤ Real.log r := Real.log_le_log ht (by
      calc τ = s*s := ss.symm
        _ ≤ 1*s := mul_le_mul_of_nonneg_right s1 s0.le
        _ ≤ r := by linarith)
    have h₂ := Real.log_nonpos hr.le hr1
    rw [abs_of_nonpos h₂]
    change _ ≤ |Real.log τ|
    rw [abs_of_nonpos (h₁.trans h₂)]
    linarith
  have mass (x : Plane) (hx : x ∈ S) : |b/τ| *(1+x.1)+∑ j, |w j/τ| ≤ 19*L*l := by
    have h₁ : |b/τ| ≤ L*l := by
      rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; change _ ≤ L*|Real.log τ| *τ; linarith
    have h₂ : ∑ j, |w j/τ| ≤ L := by
      simp only [abs_div,abs_of_pos ht,← Finset.sum_div]
      exact (div_le_iff₀ ht).mpr hw
    have h₃ := mul_le_mul h₁ (high x hx) (by linarith [low x (hS hx)]) (by positivity)
    have h₄ : L*1 ≤ L*l := mul_le_mul_of_nonneg_left hl hL.le
    linarith
  let N := Q*(19*L*l)*(4*l)
  have N0 : 0 ≤ N := by unfold N; positivity
  have jets (j : ℕ) (hj4 : j ≤ 2+1) (x : Plane) (hx : x ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ N := by
    rw [iteratedFDerivWithin_of_isOpen _ ho hx]
    have h₁ := (hj j (b/τ) v (fun j => w j/τ) hr hr1 x (hS hx)).2
    have cQ : Cn j ≤ Q := Finset.single_le_sum (f := Cn) (s := Finset.range 4)
      (fun i _ => (hCn i).le) (Finset.mem_range.mpr (by omega))
    have m0 : 0 ≤ |b/τ| *(1+x.1)+∑ j, |w j/τ| :=
      add_nonneg (mul_nonneg (abs_nonneg _) (by linarith [low x (hS hx)]))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h₂ : Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|) ≤ Q*(19*L*l) :=
      mul_le_mul cQ (mass x hx) m0 hQ.le
    have h₃ : r^j*sharp r j ≤ 4*l := by
      unfold sharp
      rw [mul_div_cancel₀ _ (by positivity)]; linarith
    calc _ ≤ r^j*(Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|)*sharp r j) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|)*(r^j*sharp r j) := by ring
      _ ≤ _ := mul_le_mul h₂ h₃ (by unfold sharp; positivity) (by positivity)
  obtain ⟨hu,hn⟩ := scaled_holder_from_jets_uniform hv ho ha ha1 hr N0 hd
    (fun x hx => ((hj 0 _ _ _ hr hr1 x (hS hx)).1.of_le (by simp)).contDiffWithinAt) jets
  let M := P*l^2
  have l2 : 1 ≤ l^2 := one_le_pow₀ hl
  have hM : 1 ≤ M := by
    have : 1 ≤ P := by unfold P; linarith [show 0 ≤ 5*(Q*(19*L)*4) by positivity]
    exact one_le_mul_of_one_le_of_one_le this l2
  have hn' : scaledHolderNorm S 2 α r u ≤ M := by
    refine hn.trans ?_
    have h₁ : (2:ℝ)^(1-α) ≤ 2 := by
      calc (2:ℝ)^(1-α) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc _ ≤ 5*N := mul_le_mul_of_nonneg_right (by push_cast; linarith) N0
      _ = 5*(Q*(19*L)*4)*l^2 := by simp only [N]; ring
      _ ≤ M := mul_le_mul_of_nonneg_right (by simp only [P]; linarith) (by positivity)
  have at0 : |τ| = τ := abs_of_pos ht
  have key : τ*M ≤ s*min (min 1 ε₃) (min ε₁ ε₂/2) := by
    have h := (le_div_iff₀ hP).mp sm
    calc τ*M = s*(s*l^2*P) := by rw [← ss]; simp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h s0.le
  have key₁ : τ*M ≤ r := key.trans ((mul_le_of_le_one_right s0.le
    ((min_le_left _ _).trans (min_le_left _ _))).trans sr)
  have key₃ : τ*M ≤ ε₃*r := key.trans (by
    rw [mul_comm]
    exact mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) sr s0.le hε₃.le)
  have key₂ : τ*M ≤ min ε₁ ε₂/2 := key.trans ((mul_le_of_le_one_left (by positivity) s1).trans
    (min_le_right _ _))
  have m₀ : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have mm₁ := min_le_left ε₁ ε₂
  have mm₂ := min_le_right ε₁ ε₂
  have jac (x : Plane) (hx : x ∈ T) : JacobiAt (4/5) u x :=
    jacobi_wall _ _ _ hr hr1 (hTr hx) (hpos x hx)
  have rad (x : Plane) (hx : x ∈ T) : r ≤ annulusRadius (4/5) x.1 :=
    hr2.trans (jac x hx).2.1
  have pt (x : Plane) (hx : x ∈ T) := point (a := τ) (by norm_num : (1/2:ℝ) ≤ 4/5) (by norm_num)
    (hTr hx).1 ho hv (fun y hy => (cl x (hT hx) y hy).trans_lt r₁) (hT hx) hd hr hr1 (rad x hx)
    hu hn' (jac x hx) hM (by rwa [at0]) (by rwa [at0]) (by rw [at0]; linarith)
  have semi := hold (S := S) (T := T) (c := 4/5) (t := x₁.1) (θ := x₁.2) (a := τ) (by norm_num) (by norm_num) (hTr hx₁).1
    (hpos x₁ hx₁) ho hv (fun y hy => (cl x₁ (hT hx₁) y hy).trans_lt r₂) hT hd hr hr1 hu hn'
    (fun x hx => ⟨jac x hx,(hTr hx).1⟩) hM (by rwa [at0]) (by rwa [at0]) (by rw [at0]; linarith)
  rw [← ef] at semi
  have M3 : τ^2*M^3 = P^3*(τ^2*l^6) := by simp only [M]; ring
  let D := (C₁+C₂+1)*P^3*(τ^2*l^6)
  have D0 : 0 ≤ D := by simp only [D]; positivity
  have b₁ : C₁*τ^2*M^3 ≤ D := by
    rw [mul_assoc,M3]
    have : 0 ≤ (C₂+1)*(P^3*(τ^2*l^6)) := by positivity
    simp only [D]; linarith
  have b₂ : C₂*τ^2*M^3 ≤ D := by
    rw [mul_assoc,M3]
    have : 0 ≤ (C₁+1)*(P^3*(τ^2*l^6)) := by positivity
    simp only [D]; linarith
  have hf : MemScaledHolder S 2 α r f := by rw [ef]; exact hu.const_smul ho.uniqueDiffOn τ
  have hnf : scaledHolderNorm S 2 α r f ≤ τ*M := by
    rw [ef,scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs,at0]
    exact mul_le_mul_of_nonneg_left hn' ht.le
  have sm (x : Plane) (hx : x ∈ T) : ContDiffAt ℝ 2 f x :=
    (wallField_solution b v w hr hr1 (hTr hx)).1.of_le (by simp)
  refine ⟨fun x hx => by rw [ef]; exact ⟨(pt x hx).1,(pt x hx).2.1,(pt x hx).2.2.1,(pt x hx).2.2.2.1⟩,
    fun x hx y hy => chord (t := x₁.1) (θ := x₁.2) (by norm_num) (by norm_num) stack_neck (hTr hx₁).1
      (hpos x₁ hx₁) ho hv (fun y hy => (cl x₁ (hT hx₁) y hy).trans_lt r₄) hd hr hr1 hf hnf key₃
      x (hT hx) y (hT hy) (hTr hx).1 (hTr hy).1 (hpos x hx) (hpos y hy) (sm x hx) (sm y hy),?_⟩
  have res := SharpMiddle.scaled_pair_norm (T := T) ha ha1 hr D0
    (fun x => auxSource (4/5) f x.1 x.2 r) (fun x hx => by rw [ef]; exact (pt x hx).2.2.2.2.trans b₁) ?_
  · refine ⟨res.1,res.2.trans (le_of_eq ?_)⟩
    simp only [D]; ring
  · intro x hx y hy
    by_cases h : x = y
    · subst h; rw [sub_self,abs_zero,mul_zero]; positivity
    have he := (mul_le_mul_of_nonneg_left (ofReal_holderQuotient_le T α
      (fun x => auxSource (4/5) f x.1 x.2 r) x y hx hy)
      (show 0 ≤ ENNReal.ofReal (r^α) from zero_le)).trans (semi.trans (ENNReal.ofReal_le_ofReal b₂))
    rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff D0,Real.norm_eq_abs,
      ← mul_div_assoc] at he
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) α)).mp he

/-- **The ends of the outer sheets.** Where `|X| ≥ 4` the auxiliary graph is the Euclidean normal graph,
and on unit patches of `(t,θ)` with weight `e^{δt}`, `δ < 1`, the normalized curvature is at most
`C τ²|log τ|²`, uniformly in `t`. -/
theorem wall_end {α δ L : ℝ} (hδ : δ < 1) (ha : 0 < α) (ha1 : α < 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ t θ : ℝ, T₀+2 ≤ t →
      ∀ S T : Set Plane, IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
        (∀ x ∈ T, 4 ≤ ‖annulusPosition (4/5) x.1 x.2‖) →
        let f := wallField b v w
        (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition (4/5) x.1 x.2) (annulusNormal x.1 x.2)
          (f x) q ↔ sheet (4/5) f x = q) ∧ auxSheet (4/5) f =ᶠ[𝓝 x] sheet (4/5) f) ∧
        MemScaledHolder T 0 α 1 (weightedAux δ (4/5) f) ∧
        scaledHolderNorm T 0 α 1 (weightedAux δ (4/5) f) ≤ C*(τ^2*|Real.log τ|^2) := by
  choose Cn hCn hj using fun n => wallField_jets n
  let Q := ∑ n ∈ Finset.range 4, Cn n
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hCn i) (by simp)
  obtain ⟨ε,C,hε,hC,main⟩ := polynomial_aux_end 1 hδ ha ha1
  have nk := stack_neck
  have nk0 : 0 < neckScale (4/5) := by linarith
  let P := 5*(Q*(3*L)*3)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨C*P^2/neckScale (4/5)+1,by positivity,?_⟩
  filter_upwards [root_log_sq_small (show 0 < ε*neckScale (4/5)/P by positivity),
    self_mem_nhdsWithin] with τ ⟨sm,hl,t1⟩ ht
  change 0 < τ at ht
  intro J _ b v w hb hw t θ hth S T ho hv hS hT hfar f
  let l := |Real.log τ|
  change 1 ≤ l at hl
  let s := Real.sqrt τ
  have s0 : 0 < s := Real.sqrt_pos.mpr ht
  have ss : s*s = τ := Real.mul_self_sqrt ht.le
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr t1.le
  have w0 := wall_pos
  let u := wallField (b/τ) v (fun j => w j/τ)
  have ef : f = τ • u := by
    funext x
    simp only [f,u,wallField,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ => by field_simp
  have near (x : Plane) (hx : x ∈ closure S) : |x.1-t| ≤ 1 := by
    have h : x ∈ closedBall (t,θ) 1 := closure_minimal (hS.trans ball_subset_closedBall) isClosed_closedBall hx
    rw [← Real.dist_eq]
    exact (le_max_left _ _).trans (mem_closedBall.mp h)
  have reg (x : Plane) (hx : x ∈ closure S) : x ∈ wallRegion v 1 := by
    have h := (abs_le.mp (near x hx)).1
    exact ⟨by linarith,fun j => by
      have : 0 ≤ angleChord ((-v j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
      linarith⟩
  let A := P*l
  have hA : 0 < A := by unfold A; positivity
  have mass (x : Plane) (hx : x ∈ S) : |b/τ| *(1+x.1)+∑ j, |w j/τ| ≤ 3*L*l*(1+t) := by
    have h₁ : |b/τ| ≤ L*l := by
      rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; change _ ≤ L*|Real.log τ| *τ; linarith
    have h₂ : ∑ j, |w j/τ| ≤ L := by
      simp only [abs_div,abs_of_pos ht,← Finset.sum_div]
      exact (div_le_iff₀ ht).mpr hw
    have h := abs_le.mp (near x (subset_closure hx))
    have h₃ := mul_le_mul h₁ (show 1+x.1 ≤ 2*(1+t) by linarith) (by linarith) (by positivity)
    have h₄ : L*1 ≤ L*l := mul_le_mul_of_nonneg_left hl hL.le
    have h₅ : 0 ≤ L*l*t := mul_nonneg (by positivity) (by linarith)
    linarith
  let N := Q*(3*L*l*(1+t))*3
  have t0 : 0 ≤ 1+t := by linarith
  have N0 : 0 ≤ N := by unfold N; positivity
  have jets (j : ℕ) (hj4 : j ≤ 2+1) (x : Plane) (hx : x ∈ S) :
      1^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ N := by
    rw [iteratedFDerivWithin_of_isOpen _ ho hx,one_pow,one_mul]
    have h₁ := (hj j (b/τ) v (fun j => w j/τ) one_pos le_rfl x (reg x (subset_closure hx))).2
    have cQ : Cn j ≤ Q := Finset.single_le_sum (f := Cn) (s := Finset.range 4)
      (fun i _ => (hCn i).le) (Finset.mem_range.mpr (by omega))
    have m0 : 0 ≤ |b/τ| *(1+x.1)+∑ j, |w j/τ| :=
      add_nonneg (mul_nonneg (abs_nonneg _) (by linarith [(abs_le.mp (near x (subset_closure hx))).1]))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have e : sharp 1 j = 3 := by simp [sharp]
    rw [e] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul cQ (mass x hx) m0 hQ.le) (by norm_num))
  have hd (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) : dist x y ≤ 2*1 := by
    have h₁ := mem_ball.mp (hS hx)
    have h₂ := mem_ball'.mp (hS hy)
    linarith [dist_triangle x (t,θ) y]
  obtain ⟨hu,hn⟩ := scaled_holder_from_jets_uniform hv ho ha ha1 one_pos N0 hd
    (fun x hx => ((hj 0 _ _ _ one_pos le_rfl x (reg x (subset_closure hx))).1.of_le
      (by simp)).contDiffWithinAt) jets
  have hn' : scaledHolderNorm S 2 α 1 u ≤ A*(1+t)^1 := by
    refine hn.trans ?_
    have h₁ : (2:ℝ)^(1-α) ≤ 2 := by
      calc (2:ℝ)^(1-α) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc _ ≤ 5*N := mul_le_mul_of_nonneg_right (by push_cast; linarith) N0
      _ = _ := by simp only [N,A,P]; ring
  have small : |τ| *A ≤ ε*neckScale (4/5) := by
    have h := (le_div_iff₀ hP).mp sm
    rw [abs_of_pos ht]
    have h₁ : l ≤ l^2 := le_self_pow₀ hl (by norm_num)
    calc τ*A = s*(s*l*P) := by rw [← ss]; simp only [A]; ring
      _ ≤ 1*(s*l^2*P) := mul_le_mul s1 (by gcongr) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h
  have half (x : ℝ) (hx : T₀ ≤ x) : 1/2 ≤ annulusRadius (4/5) x :=
    le_trans (by norm_num) (annulusRadius_ge_boundary_radius (c := 4/5) (by norm_num) (by norm_num) hx)
  have endj (x : Plane) (hx : x ∈ T) : EndJacobiAt (4/5) t u x := by
    have rx := reg x (hT hx)
    obtain ⟨h₁,h₂⟩ := wallField_solution (b/τ) v (fun j => w j/τ) one_pos le_rfl rx
    refine ⟨h₁.of_le (by simp),half _ rx.1,near x (hT hx),?_⟩
    have e : 2/Real.cosh x.1^2*u (x.1,x.2) = 2*u x*(Real.cosh x.1)⁻¹^2 := by
      rw [inv_pow]; ring
    rw [← e]
    exact h₂
  have res := main (S := S) (T := T) (c := 4/5) (t := t) (θ := θ) (A := A) (a := τ) (u := u)
    (by norm_num) (by norm_num) (by linarith) (half t (by linarith)) ho hv hS hT hu hn'
    (fun x hx => ⟨endj x hx,hfar x hx⟩) hA small
  rw [← ef] at res
  refine ⟨res.1,res.2.1,res.2.2.trans ?_⟩
  have e : C*(τ*A)^2/neckScale (4/5) = C*P^2/neckScale (4/5)*(τ^2*l^2) := by
    simp only [A]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The height of a sheet is small relative to its curvature on the end. -/
theorem wall_small {L : ℝ} (hL : 0 < L) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ x : Plane, T₀+1 ≤ x.1 →
        |wallField b v w x*curvature (4/5) x.1| ≤ 1/2 := by
  obtain ⟨C,hC,hj⟩ := wallField_jets 0
  filter_upwards [root_log_sq_small (show 0 < 1/(200*(C*L)) by positivity),self_mem_nhdsWithin]
    with τ ⟨sm,hl,t1⟩ ht
  change 0 < τ at ht
  intro J _ b v w hb hw x hx
  let l := |Real.log τ|
  change 1 ≤ l at hl
  have n0 := stack_neck
  have x0 : 0 ≤ x.1 := by linarith [wall_pos]
  have mem : x ∈ wallRegion v 1 := ⟨by linarith,fun j => by
    have : 0 ≤ angleChord ((-v j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
    linarith⟩
  have h := (hj b v w one_pos le_rfl x mem).2
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  have e : sharp 1 0 = 3 := by simp [sharp]
  rw [e] at h
  let s := Real.sqrt τ
  have s0 : 0 < s := Real.sqrt_pos.mpr ht
  have ss : s*s = τ := Real.mul_self_sqrt ht.le
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr t1.le
  have small : 200*(C*L)*(τ*l) ≤ 1 := by
    have h₁ : l ≤ l^2 := le_self_pow₀ hl (by norm_num)
    have h₂ : s*l^2 ≤ 1/(200*(C*L)) := sm
    have h₃ : τ*l ≤ s*l^2 := by
      calc τ*l = s*(s*l) := by rw [← ss]; ring
        _ ≤ 1*(s*l^2) := mul_le_mul s1 (by gcongr) (by positivity) zero_le_one
        _ = _ := one_mul _
    have := (le_div_iff₀ (by positivity : 0 < 200*(C*L))).mp (h₃.trans h₂)
    linarith
  have t0 : 0 ≤ τ*l := by positivity
  have mass : |b| *(1+x.1)+∑ j, |w j| ≤ 2*L*(τ*l)*(1+x.1) := by
    have h₁ : |b| *(1+x.1) ≤ L*(τ*l)*(1+x.1) := mul_le_mul_of_nonneg_right hb (by linarith)
    have h₂ : L*τ ≤ L*(τ*l)*(1+x.1) := by
      have : τ ≤ τ*l := le_mul_of_one_le_right ht.le hl
      calc L*τ ≤ L*(τ*l) := mul_le_mul_of_nonneg_left this hL.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have ch : 1+x.1 ≤ 2*Real.cosh x.1 := by
    have h₁ := Real.add_one_le_exp x.1
    have h₂ := Real.exp_pos (-x.1)
    rw [Real.cosh_eq]
    linarith
  have cp := Real.one_le_cosh x.1
  have cu : curvature (4/5) x.1 = 1/(neckScale (4/5)*Real.cosh x.1^2) := by
    unfold curvature annulusRadius
    have : neckScale (4/5) ≠ 0 := by linarith
    field_simp
  have c0 : 0 < curvature (4/5) x.1 := by rw [cu]; positivity
  rw [abs_mul,abs_of_pos c0]
  have f₁ : |wallField b v w x| ≤ C*L*(τ*l)*12*Real.cosh x.1 := by
    refine h.trans ?_
    calc C*(|b| *(1+x.1)+∑ j, |w j|)*3 ≤ C*(2*L*(τ*l)*(1+x.1))*3 := by gcongr
      _ ≤ C*(2*L*(τ*l)*(2*Real.cosh x.1))*3 := by gcongr
      _ = _ := by ring
  have f₂ : curvature (4/5) x.1*Real.cosh x.1 ≤ 4 := by
    rw [cu,one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    have : Real.cosh x.1 ≤ Real.cosh x.1^2 := le_self_pow₀ cp (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right n0 (sq_nonneg (Real.cosh x.1))
    linarith
  calc |wallField b v w x| *curvature (4/5) x.1 ≤ C*L*(τ*l)*12*Real.cosh x.1*curvature (4/5) x.1 :=
        mul_le_mul_of_nonneg_right f₁ c0.le
    _ = C*L*(τ*l)*12*(curvature (4/5) x.1*Real.cosh x.1) := by ring
    _ ≤ C*L*(τ*l)*12*4 := mul_le_mul_of_nonneg_left f₂ (by positivity)
    _ ≤ 1/2 := by linarith

end SteklovLean.Realization.Finite.StackOuter
