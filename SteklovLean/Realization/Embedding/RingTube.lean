module

public import SteklovLean.Realization.Embedding.GraphTube
public import SteklovLean.Realization.Finite.NearTailCurvature

@[expose] public section

/-! Heights on the matching ring `R ≤ |x| ≤ 4R`. Two derivatives of scaled size `S` give a slope
`S/R` and a second derivative `S/R²` up to the straight edge of a half ring, hence the tube
condition of `graph_tube`. The explicit tail of a bridge has the scaled size
`C (R² + a (1 + log (R/a)))`, so at `R = √τ` its second derivative is `O(|log τ|)`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail

/-- One derivative read from the scaled norm, on the closed ring. -/
theorem ring_jet {half : Bool} {k : ℕ} {α R S : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (m : MemScaledHolder (matchingRing half R) k α R f)
    (n : scaledHolderNorm (matchingRing half R) k α R f ≤ S) {j : ℕ} (hj : j ≤ k) {x : ℂ}
    (hx : x ∈ matchingRing half R) :
    ‖iteratedFDerivWithin ℝ j f (matchingRing half R) x‖ ≤ S/R^j := by
  have t := ENNReal.toReal_mono m.2.2.2.2.ne
    (weighted_jet_sup_le_eScaledHolderNorm (matchingRing half R) k j α R f hj)
  have i := ENNReal.toReal_mono (m.jet_sup_lt_top hj).ne (ofReal_norm_le_eSupNormOn _
    (iteratedFDerivWithin ℝ j f (matchingRing half R)) x hx)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at i
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at t
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left i (by positivity)).trans (t.trans n)

/-- Two derivatives of scaled size `S` on the closed ring `R ≤ |x| ≤ 4R`, up to the edge. -/
structure RingSize (half : Bool) (R S : ℝ) (f : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (matchingRing half R)
  jet : ∀ j ≤ 2, ∀ x ∈ matchingRing half R,
    ‖iteratedFDerivWithin ℝ j f (matchingRing half R) x‖ ≤ S/R^j

theorem RingSize.of_holder {half : Bool} {k : ℕ} {α R S : ℝ} (hk : 2 ≤ k) (hR : 0 < R) {f : ℂ → ℝ}
    (m : MemScaledHolder (matchingRing half R) k α R f)
    (n : scaledHolderNorm (matchingRing half R) k α R f ≤ S) : RingSize half R S f :=
  ⟨m.2.2.2.1.of_le (by exact_mod_cast hk),fun _ hj _ hx => ring_jet hR m n (hj.trans hk) hx⟩

theorem RingSize.mono {half : Bool} {R S S' : ℝ} (hR : 0 < R) {f : ℂ → ℝ} (h : RingSize half R S f)
    (hS : S ≤ S') : RingSize half R S' f :=
  ⟨h.smooth,fun j hj x hx => (h.jet j hj x hx).trans (by gcongr)⟩

theorem RingSize.congr {half : Bool} {R S : ℝ} {f g : ℂ → ℝ} (h : RingSize half R S f)
    (e : EqOn g f (matchingRing half R)) : RingSize half R S g :=
  ⟨h.smooth.congr e,fun j hj x hx => by
    rw [iteratedFDerivWithin_congr e hx]; exact h.jet j hj x hx⟩

theorem RingSize.add {half : Bool} {R S S' : ℝ} (hR : 0 < R) {f g : ℂ → ℝ} (h : RingSize half R S f)
    (h' : RingSize half R S' g) : RingSize half R (S+S') (fun x => f x+g x) := by
  refine ⟨h.smooth.add h'.smooth,fun j hj x hx => ?_⟩
  have hj' : ((j:ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  have e := iteratedFDerivWithin_add_apply (i := j) ((h.smooth x hx).of_le hj')
    ((h'.smooth x hx).of_le hj') (matching_unique half hR) hx
  change iteratedFDerivWithin ℝ j (fun x => f x+g x) _ x = _ at e
  rw [e,add_div]
  exact (norm_add_le _ _).trans (add_le_add (h.jet j hj x hx) (h'.jet j hj x hx))


/-- Slope and Lipschitz constant of the derivative on a convex part of the ring. -/
theorem ring_slope {half : Bool} {R S : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (m : RingSize half R S f) {T : Set ℂ} (hT : Convex ℝ T)
    (sub : T ⊆ matchingRing half R) :
    let D := fderivWithin ℝ f (matchingRing half R)
    (∀ x ∈ T, HasFDerivWithinAt f (D x) T x) ∧ (∀ x ∈ T, ‖D x‖ ≤ S/R) ∧
      ∀ x ∈ T, ∀ y ∈ T, ‖D x-D y‖ ≤ S/R^2*‖x-y‖ := by
  intro D
  have hu := matching_unique half hR
  have sm := m.smooth
  have sD : ContDiffOn ℝ 1 D (matchingRing half R) := sm.fderivWithin hu (by norm_num)
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · exact ((sm.differentiableOn (by norm_num) x (sub hx)).hasFDerivWithinAt).mono sub
  · have h := m.jet 1 (by norm_num) x (sub hx)
    rw [norm_iteratedFDerivWithin_one f (hu x (sub hx)),pow_one] at h
    exact h
  · refine hT.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := D)
      (f' := fderivWithin ℝ D (matchingRing half R)) (fun z hz =>
        ((sD.differentiableOn (by norm_num) z (sub hz)).hasFDerivWithinAt).mono sub)
      (fun z hz => ?_) hy hx
    have h := m.jet 2 le_rfl z (sub hz)
    rw [← norm_iteratedFDerivWithin_fderivWithin hu (sub hz),
      norm_iteratedFDerivWithin_one _ (hu z (sub hz))] at h
    exact h

/-- The plane read in the complex coordinate. -/
def toComplex : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm

theorem toComplex_apply (x : ℝ × ℝ) : toComplex x = ⟨x.1,x.2⟩ := rfl

theorem toComplex_norm (x : ℝ × ℝ) : ‖toComplex x‖ ≤ 2*‖x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |x.1|+|x.2| ≤ _
  have h₁ := norm_fst_le x
  have h₂ := norm_snd_le x
  rw [Real.norm_eq_abs] at h₁ h₂
  linarith

theorem toComplex_opNorm : ‖toComplex‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) toComplex_norm

/-- **The tube condition over a ring.** The height has scaled size `S` on `R ≤ |x| ≤ 4R`; then
`κ = C (1 + S/R²)` on every convex part of the ring, the straight edge included. -/
theorem ring_tube {Ψ : ExteriorAmbient → ExteriorAmbient} (hΨ : ContDiffAt ℝ 2 Ψ 0)
    (hid : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ ExteriorAmbient) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (half : Bool) {R S : ℝ} {f : ℂ → ℝ}, 0 < R → R ≤ ε → 0 ≤ S → S ≤ ε*R →
      RingSize half R S f →
      ∀ T : Set (ℝ × ℝ), Convex ℝ T → MapsTo toComplex T (matchingRing half R) →
      let G := articlePregluingVerticalGraphPoint fun x => f (toComplex x)
      ∃ D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ExteriorAmbient,
        (∀ x ∈ T, HasFDerivWithinAt (Ψ ∘ G) (D x) T x) ∧
        (∀ x, D x = (fderiv ℝ Ψ (G x)).comp (graphDerivative
          ((fderivWithin ℝ f (matchingRing half R) (toComplex x)).comp toComplex))) ∧
        ∀ x ∈ T, ∀ y ∈ T, 1/2*‖x-y‖ ≤ ‖Ψ (G x)-Ψ (G y)‖ ∧
          tubeCondition (C*(1+S/R^2)) (Ψ (G x)) (Ψ (G y)) (unitCross (D x)) (unitCross (D y)) := by
  obtain ⟨ε,C,hε,hC,key⟩ := graph_tube hΨ hid
  refine ⟨min (ε/16) 1,4*C,by positivity,by positivity,?_⟩
  intro half R S f hR hRε S0 hS m T hT sub G
  have r₁ : R ≤ ε/16 := hRε.trans (min_le_left _ _)
  have r₂ : R ≤ 1 := hRε.trans (min_le_right _ _)
  have s₁ : S/R ≤ ε/16 := by
    rw [div_le_iff₀ hR]
    exact hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  obtain ⟨d₁,d₂,d₃⟩ := ring_slope hR m (hT.linear_image toComplex.toLinearMap)
    (image_subset_iff.mpr sub)
  let D₀ := fderivWithin ℝ f (matchingRing half R)
  let l := fun x : ℝ × ℝ => (D₀ (toComplex x)).comp toComplex
  have img {x : ℝ × ℝ} (hx : x ∈ T) : toComplex x ∈ toComplex.toLinearMap '' T := ⟨x,hx,rfl⟩
  have val (x : ℝ × ℝ) (hx : x ∈ T) : |f (toComplex x)| ≤ S := by
    have h := m.jet 0 (by norm_num) _ (sub hx)
    rwa [norm_iteratedFDerivWithin_zero,pow_zero,div_one,Real.norm_eq_abs] at h
  have res := key (S := T) (h := fun x => f (toComplex x)) (l := l) (Λ := 4*(S/R^2)) hT
    (by positivity)
    (fun x hx => HasFDerivWithinAt.comp x (d₁ _ (img hx)) toComplex.hasFDerivWithinAt
      (fun y hy => img hy))
    (fun x hx => ?_) (fun x hx y hy => ?_) (fun x hx => ?_)
  · obtain ⟨k₁,k₂⟩ := res
    refine ⟨_,k₁,fun x => rfl,fun x hx y hy => ⟨(k₂ x hx y hy).1,(k₂ x hx y hy).2.mono ?_⟩⟩
    have : 0 ≤ S/R^2 := by positivity
    nlinarith
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (d₂ _ (img hx)) toComplex_opNorm (norm_nonneg _)
      ((norm_nonneg _).trans (d₂ _ (img hx)))
    exact this.trans (by linarith)
  · have e : l x-l y = (D₀ (toComplex x)-D₀ (toComplex y)).comp toComplex := by
      refine ContinuousLinearMap.ext fun w => rfl
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h₁ := d₃ _ (img hx) _ (img hy)
    rw [← map_sub] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (toComplex_norm (x-y))
      (by positivity : 0 ≤ S/R^2))
    calc _ ≤ S/R^2*(2*‖x-y‖)*2 := mul_le_mul h₂ toComplex_opNorm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hn : ‖toComplex x‖ ≤ 4*R := by
      have h := sub hx
      cases half
      · exact h.2
      · exact h.1.2
    have x₁ : |x.1| ≤ 4*R := (Complex.abs_re_le_norm (toComplex x)).trans hn
    have x₂ : |x.2| ≤ 4*R := (Complex.abs_im_le_norm (toComplex x)).trans hn
    have x₃ : S ≤ ε/16 := by
      have := (div_le_iff₀ hR).mp s₁
      nlinarith
    unfold articlePregluingVerticalGraphPoint
    refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
    rw [norm_smul,norm_smul,norm_smul,PiLp.norm_single,PiLp.norm_single,PiLp.norm_single,
      norm_one,mul_one,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [val x hx]

/-- **Size of the explicit tail** `B ± (𝔥₀+𝔥₁+β·x)` on a ring. -/
theorem forcedTail_size (half : Bool) {α M U : ℝ} (ha : 0 < α) (ha1 : α < 1) (hM : 0 < M)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b c sign R : ℝ) (B : ℝ × ℝ → ℝ), 0 < a → |sign| = 1 → 0 < R → R ≤ 1 →
      a/R ≤ 1/8 → |b|+|c| ≤ U*a → B 0 = 0 →
      MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      MemScaledHolder (matchingRing half R) 4 α R (forcedTail half a b c sign B) ∧
      scaledHolderNorm (matchingRing half R) 4 α R (forcedTail half a b c sign B) ≤
        C*(R^2+a*lg (a/R)) := by
  obtain ⟨K₀,middle⟩ := middle_ring half ha ha1 hM
  obtain ⟨C₂,hC₂,size⟩ := tail_size half ha ha1
  have coord (L : ℂ →L[ℝ] ℝ) : ∃ P : ℝ, 0 ≤ P ∧
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun z => L z) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun z => L z) ≤ P := by
    obtain ⟨P,_,h⟩ := matching_ring_norm half (isCompact_singleton (x := (0:ℝ)))
      (fun p : ℝ × ℂ => L p.2) ha ha1 (fun q _ z _ =>
        L.contDiff.contDiffAt.comp (q,z) contDiffAt_snd)
    obtain ⟨h₁,h₂⟩ := h 0 rfl
    exact ⟨P,(scaledHolderNorm_nonneg _ _ _ _ _).trans h₂,h₁,h₂⟩
  obtain ⟨P₁,p₁,m₁,n₁⟩ := coord Complex.reCLM
  obtain ⟨P₂,p₂,m₂,n₂⟩ := coord Complex.imCLM
  refine ⟨max K₀ 0+C₂+U*(P₁+P₂)+1,by positivity,?_⟩
  intro a b c sign R B hp hsg hR hR1 hq hbc hB0 mB nB
  have hu := matching_unique half hR
  obtain ⟨mb,nb⟩ := middle R B hR hB0 mB nB
  obtain ⟨uB,vB⟩ := ring_undilate half (f := pull B) hR (sq_nonneg R) mb
    (nb.trans (le_max_left K₀ 0)) fun y _ => by field_simp
  obtain ⟨uT,vT⟩ := size a R hp hR hR1 hq
  obtain ⟨u₁,v₁⟩ := ring_undilate half (f := fun x : ℂ => x.re) hR hR.le m₁ n₁
    fun y _ => by simp
  obtain ⟨u₂,v₂⟩ := ring_undilate half (f := fun x : ℂ => x.im) hR hR.le m₂ n₂
    fun y _ => by simp
  have uL := (u₁.const_smul hu b).add (u₂.const_smul hu c) hu
  have vL : scaledHolderNorm (matchingRing half R) 4 α R
      (fun x : ℂ => b*x.re+c*x.im) ≤ U*a*(P₁+P₂) := by
    refine (add_estimate hu (u₁.const_smul hu b) (u₂.const_smul hu c)).trans ?_
    rw [scaledHolderNorm_smul _ hu u₁ b,scaledHolderNorm_smul _ hu u₂ c,Real.norm_eq_abs,
      Real.norm_eq_abs]
    have b₁ : |b| ≤ U*a := by linarith [abs_nonneg c]
    have c₁ : |c| ≤ U*a := by linarith [abs_nonneg b]
    have i₁ := mul_le_mul b₁ (v₁.trans (mul_le_of_le_one_right p₁ hR1))
      (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)
    have i₂ := mul_le_mul c₁ (v₂.trans (mul_le_of_le_one_right p₂ hR1))
      (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)
    linarith
  have uS := uT.add uL hu
  have vS := (add_estimate hu uT uL).trans (add_le_add vT vL)
  obtain ⟨m,n⟩ := signed_add hu uB uS hsg
  refine ⟨m,n.trans ((add_le_add vB vS).trans ?_)⟩
  have l1 : 1 ≤ lg (a/R) := (lg_bounds (div_pos hp hR) hq).1
  have al : a ≤ a*lg (a/R) := le_mul_of_one_le_right hp.le l1
  have K0 : 0 ≤ max K₀ 0 := le_max_right _ _
  have w₀ : 0 ≤ U*(P₁+P₂) := by positivity
  have w := mul_le_mul_of_nonneg_left al w₀
  have z₁ : 0 ≤ R^2 := sq_nonneg R
  have z₂ : 0 ≤ a*lg (a/R) := hp.le.trans al
  nlinarith [mul_nonneg K0 z₂,mul_nonneg hC₂ z₁,mul_nonneg w₀ z₁]

end SteklovLean.Realization.Embedding
