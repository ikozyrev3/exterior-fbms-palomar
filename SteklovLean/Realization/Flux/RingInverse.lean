module

public import SteklovLean.Realization.Flux.CorrectedCut

@[expose] public section

/-!
# The inverse of the horizontal projection on a ring

`near_homeo`: a map `x ↦ x + h(x)` with a Lipschitz constant of `h` below one is a homeomorphism of the plane. `ring_inverse`: a map
that is `C¹`-close to the identity on a ring, or on a half ring if it maps the edge into the edge, has a continuous inverse on a
slightly smaller ring. `ring_inverse_deriv`: the inverse is of class `C¹`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ

theorem near_homeo {h : Plane → Plane} (hh : LipschitzWith (1/4) h) : ∃ F : Plane ≃ₜ Plane, ∀ x, F x = x+h x := by
  have ap : ApproximatesLinearOn (fun x => x+h x) ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) univ
      (1/4 : ℝ≥0) := by
    intro x _ y _
    have l := hh.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at l
    have e : x+h x-(y+h y)-((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) (x-y) = h x-h y := by
      change x+h x-(y+h y)-(x-y) = _
      abel
    rw [e]
    exact l
  have n : ‖((ContinuousLinearEquiv.refl ℝ Plane).symm : Plane →L[ℝ] Plane)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ Plane‖₊ = 1
    exact NNReal.eq ContinuousLinearMap.norm_id
  refine ⟨ap.toHomeomorph _ (.inr ?_),fun x => rfl⟩
  rw [n,inv_one]
  rw [← NNReal.coe_lt_coe]
  norm_num

/-- The retraction of the plane to the half plane. -/
def halfRet (x : Plane) : Plane := (max x.1 0,x.2)

theorem halfRet_lip : LipschitzWith 1 halfRet := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul]
  refine max_le_max ?_ le_rfl
  rw [Real.dist_eq,Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

theorem ring_shift {a b t : ℝ} {x y : Plane} (hx : x ∈ ring (a+2*t) (b-2*t)) (h : ‖x-y‖ ≤ t) : y ∈ ring a b := by
  have d := abs_le.mp (flatRadius_dist x y)
  rw [dist_eq_norm] at d
  exact ⟨by linarith [hx.1,d.2],by linarith [hx.2,d.1]⟩

/-- A map close to the identity is `x ↦ x + h(x)` with a small Lipschitz constant of `h`. -/
theorem nearId.lipschitz {D : Set Plane} {G : Plane → Plane} {a b e : ℝ} (h : nearId G (D ∩ ring a b) e) (cD : Convex ℝ D) (e0 : 0 ≤ e) :
    LipschitzOnWith (1/4) (fun x => G x-x) (D ∩ ring (a+2*(8*e)) (b-2*(8*e))) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm,dist_eq_norm]
  have q : ((1/4 : ℝ≥0) : ℝ) = 1/4 := by norm_num
  rw [q]
  rcases le_total (8*e) ‖x-y‖ with le | le
  · have sub {z : Plane} (hz : z ∈ D ∩ ring (a+2*(8*e)) (b-2*(8*e))) : z ∈ D ∩ ring a b :=
      ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    have := norm_sub_le (G x-x) (G y-y)
    linarith [h.value x (sub hx),h.value y (sub hy)]
  · have seg : segment ℝ x y ⊆ D ∩ ring a b := fun z hz => by
      refine ⟨cD.segment_subset hx.1 hy.1 hz,ring_shift hx.2 ?_⟩
      rw [norm_sub_rev]
      exact (norm_sub_le_of_mem_segment hz).trans (by rwa [norm_sub_rev])
    choose! G' dG nG using h.deriv
    have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => G x-x)
      (f' := fun z => G' z-ContinuousLinearMap.id ℝ Plane) (C := 1/8)
      (fun z hz => ((dG z (seg hz)).mono seg).sub (hasFDerivWithinAt_id z _))
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => nG z (seg hz) v)
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    exact key.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- **The inverse on the smaller ring.** -/
theorem ring_inverse {D : Set Plane} (hD : D = univ ∨ D = halfPlane) {G : Plane → Plane} {a b e : ℝ} (he : 0 ≤ e)
    (h : nearId G (D ∩ ring a b) e) (edge : D = halfPlane → ∀ x ∈ D ∩ ring a b, x.1 = 0 → (G x).1 = 0) :
    ∃ s : Plane → Plane, Continuous s ∧ (∀ y ∈ D ∩ ring (a+24*e) (b-24*e), s y ∈ D ∩ ring a b ∧ G (s y) = y ∧ ‖s y-y‖ ≤ e) ∧
      ∀ x ∈ D ∩ ring (a+24*e) (b-24*e), s (G x) = x ∧ G x ∈ D := by
  have cD : Convex ℝ D := by rcases hD with rfl | rfl; exacts [convex_univ,halfPlane_convex]
  have lip := h.lipschitz cD he
  set W := D ∩ ring (a+2*(8*e)) (b-2*(8*e))
  have sub : W ⊆ D ∩ ring a b := fun z hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  obtain ⟨h₁,l₁,e₁⟩ := (LipschitzWith.prod_fst.comp_lipschitzOnWith lip).extend_real
  obtain ⟨h₂,l₂,e₂⟩ := (LipschitzWith.prod_snd.comp_lipschitzOnWith lip).extend_real
  rw [one_mul] at l₁ l₂
  let cl : ℝ → ℝ := fun t => max (-e) (min e t)
  have lc : LipschitzWith 1 cl := (LipschitzWith.id.const_min e).const_max (-e)
  have bc (t : ℝ) : |cl t| ≤ e := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have ic {t : ℝ} (ht : |t| ≤ e) : cl t = t := by
    have := abs_le.mp ht
    simp only [cl,min_eq_right this.2,max_eq_right this.1]
  let H : Plane → Plane := fun x => (cl (h₁ x),cl (h₂ x))
  have lH : LipschitzWith (1/4) H := by
    have := (lc.comp l₁).prodMk (lc.comp l₂)
    rwa [one_mul,max_self] at this
  have bH (x : Plane) : ‖H x‖ ≤ e := max_le (bc _) (bc _)
  have iH {x : Plane} (hx : x ∈ W) : H x = G x-x := by
    have v := h.value x (sub hx)
    refine Prod.ext ?_ ?_
    · change cl (h₁ x) = _
      rw [← e₁ hx]; exact ic ((norm_fst_le _).trans v)
    · change cl (h₂ x) = _
      rw [← e₂ hx]; exact ic ((norm_snd_le _).trans v)
  obtain ⟨r,lr,rD,r0⟩ : ∃ r : Plane → Plane, LipschitzWith 1 r ∧ (∀ x ∈ D, r x = x) ∧
      ∀ x, x ∉ D → D = halfPlane ∧ x.1 < 0 ∧ r x = (0,x.2) := by
    rcases hD with rfl | rfl
    · exact ⟨id,LipschitzWith.id,fun _ _ => rfl,fun x hx => (hx (mem_univ x)).elim⟩
    · refine ⟨halfRet,halfRet_lip,fun x hx => Prod.ext (max_eq_left hx) rfl,fun x hx => ?_⟩
      have hx' : x.1 < 0 := not_le.mp hx
      exact ⟨rfl,hx',Prod.ext (max_eq_right hx'.le) rfl⟩
  obtain ⟨F,hF⟩ := near_homeo (h := H ∘ r) (by simpa using lH.comp lr)
  have eF {x : Plane} (hx : x ∈ W) : F x = G x := by
    rw [hF,comp_apply,rD x hx.1,iH hx]; abel
  refine ⟨F.symm,F.symm.continuous,fun y hy => ?_,fun x hx => ?_⟩
  · obtain ⟨x,rfl⟩ := F.surjective y
    rw [F.symm_apply_apply]
    have near : ‖x-F x‖ ≤ e := by
      rw [hF,sub_add_cancel_left,norm_neg]; exact bH _
    have r₁ : x ∈ ring (a+2*(8*e)) (b-2*(8*e)) := by
      refine ring_shift (t := e) ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩ ?_
      rwa [norm_sub_rev]
    have mD : x ∈ D := by
      by_contra hx
      obtain ⟨rfl,neg,rx⟩ := r0 x hx
      have y0 : 0 ≤ (F x).1 := hy.1
      have n₁ : |x.1-(F x).1| ≤ e := (norm_fst_le _).trans near
      have m : ((0:ℝ),x.2) ∈ W := by
        refine ⟨le_refl (0:ℝ),ring_shift (x := F x) (t := 2*e) ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩ ?_⟩
        have n₂ : ‖x-(0,x.2)‖ ≤ e := by
          refine max_le ?_ (by simpa using he)
          change |x.1-0| ≤ e
          rw [sub_zero,abs_of_neg neg]
          linarith [(abs_le.mp n₁).1]
        calc ‖F x-(0,x.2)‖ ≤ ‖F x-x‖+‖x-(0,x.2)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2*e := by rw [norm_sub_rev (F x)]; linarith
      have v : (F x).1 = x.1 := by
        rw [hF,comp_apply,rx,iH m]
        simp [edge rfl _ (sub m) rfl]
      linarith
    exact ⟨sub ⟨mD,r₁⟩,(eF ⟨mD,r₁⟩).symm,near⟩
  · have hW : x ∈ W := ⟨hx.1,by linarith [hx.2.1],by linarith [hx.2.2]⟩
    refine ⟨by rw [← eF hW,F.symm_apply_apply],?_⟩
    rcases hD with rfl | rfl
    · exact mem_univ _
    · have x0 : 0 ≤ x.1 := hx.1
      change 0 ≤ (G x).1
      have v : |(G x).1-x.1| ≤ e := (norm_fst_le _).trans (h.value x (sub hW))
      rcases le_total e x.1 with le | le
      · linarith [(abs_le.mp v).1]
      · have n : ‖x-(0,x.2)‖ = x.1 := by
          simp [Prod.norm_def,abs_of_nonneg x0,x0]
        have m : ((0:ℝ),x.2) ∈ W :=
          ⟨le_refl (0:ℝ),ring_shift (x := x) (t := e) ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩ (by rw [n]; exact le)⟩
        have l := lip.dist_le_mul x hW _ m
        rw [dist_eq_norm,dist_eq_norm,n] at l
        have l' := (norm_fst_le _).trans l
        have q : ((1/4 : ℝ≥0) : ℝ) = 1/4 := by norm_num
        rw [q] at l'
        simp only [Prod.fst_sub,edge rfl _ (sub m) rfl,sub_self,sub_zero,Real.norm_eq_abs] at l'
        linarith [(abs_le.mp l').1]

/-- A linear map close to the identity is invertible, with a bound for the inverse. -/
theorem near_equiv {A : Plane →L[ℝ] Plane} (h : ∀ v, ‖A v-v‖ ≤ 1/8*‖v‖) : ∃ B : Plane ≃L[ℝ] Plane, (B : Plane →L[ℝ] Plane) = A ∧
    (∀ v, ‖B.symm v‖ ≤ 2*‖v‖) ∧ 0 < planeDet A := by
  have low (v : Plane) : 7/8*‖v‖ ≤ ‖A v‖ := by
    have h₁ := norm_sub_norm_le v (A v)
    rw [norm_sub_rev] at h₁
    linarith [h v]
  have inj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := low v
    rw [hv,norm_zero] at this
    exact norm_le_zero_iff.mp (by linarith)
  let B : Plane ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv
  have eB : (B : Plane →L[ℝ] Plane) = A := by ext <;> rfl
  refine ⟨B,eB,fun v => ?_,?_⟩
  · have := low (B.symm v)
    have e : A (B.symm v) = v := by rw [← eB]; exact B.apply_symm_apply v
    rw [e] at this
    linarith [norm_nonneg (B.symm v)]
  · have n₁ := h (1,0)
    have n₂ := h (0,1)
    have u₁ : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp [Prod.norm_def]
    have u₂ : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [u₁] at n₁
    rw [u₂] at n₂
    obtain ⟨p₁,p₂⟩ := plane_abs n₁
    obtain ⟨p₃,p₄⟩ := plane_abs n₂
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at p₁ p₂ p₃ p₄
    unfold planeDet
    have m : |(A (1,0)).2*(A (0,1)).1| ≤ 1/8*(1/8) := by
      rw [abs_mul]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by norm_num)
    have := (abs_le.mp m).2
    have := (abs_le.mp p₁).1
    have := (abs_le.mp p₄).1
    nlinarith

theorem ring_nhds {D : Set Plane} {a b : ℝ} {x : Plane} (hx : x ∈ ring a b) : 𝓝[D ∩ ring a b] x = 𝓝[D] x :=
  nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds ((ring_open a b).mem_nhds hx))

/-- **The derivative of the inverse.** -/
theorem ring_inverse_deriv {D : Set Plane} {G s : Plane → Plane} {a b a' b' : ℝ} (cs : Continuous s)
    (inv : ∀ y ∈ D ∩ ring a' b', s y ∈ D ∩ ring a b ∧ G (s y) = y) {y : Plane} (hy : y ∈ D ∩ ring a' b') {B : Plane ≃L[ℝ] Plane}
    (dG : HasFDerivWithinAt G (B : Plane →L[ℝ] Plane) (D ∩ ring a b) (s y)) :
    HasFDerivWithinAt s (B.symm : Plane →L[ℝ] Plane) D y := by
  have H := HasFDerivWithinAt.of_local_left_inverse (s := D ∩ ring a' b') (a := y) (g := s) (f := G) (t := D ∩ ring a b)
    (tendsto_nhdsWithin_iff.mpr ⟨cs.continuousWithinAt,by filter_upwards [self_mem_nhdsWithin] with z hz using (inv z hz).1⟩) dG hy
    (by filter_upwards [self_mem_nhdsWithin] with z hz using (inv z hz).2)
  exact H.mono_of_mem_nhdsWithin (by rw [← ring_nhds hy.2]; exact self_mem_nhdsWithin)

/-- The derivative of the inverse is continuous. -/
theorem ring_inverse_smooth {D : Set Plane} (uD : UniqueDiffOn ℝ D) {G s : Plane → Plane} {a b a' b' e : ℝ}
    (h : nearId G (D ∩ ring a b) e) (cs : Continuous s) (inv : ∀ y ∈ D ∩ ring a' b', s y ∈ D ∩ ring a b ∧ G (s y) = y) :
    ContDiffOn ℝ 1 s (D ∩ ring a' b') := by
  have uW := uD.inter (ring_open a b)
  have uW' := uD.inter (ring_open a' b')
  have dG {x : Plane} (hx : x ∈ D ∩ ring a b) : ∃ B : Plane ≃L[ℝ] Plane, (B : Plane →L[ℝ] Plane) = fderivWithin ℝ G (D ∩ ring a b) x ∧
      HasFDerivWithinAt G (B : Plane →L[ℝ] Plane) (D ∩ ring a b) x := by
    obtain ⟨G',d,n⟩ := h.deriv x hx
    obtain ⟨B,eB,-⟩ := near_equiv n
    exact ⟨B,by rw [eB,d.fderivWithin (uW x hx)],by rw [eB]; exact d⟩
  have key {y : Plane} (hy : y ∈ D ∩ ring a' b') : HasFDerivWithinAt s
      (ContinuousLinearMap.inverse (fderivWithin ℝ G (D ∩ ring a b) (s y))) (D ∩ ring a' b') y := by
    obtain ⟨B,eB,d⟩ := dG (inv y hy).1
    rw [← eB,ContinuousLinearMap.inverse_equiv]
    exact (ring_inverse_deriv cs inv hy d).mono inter_subset_left
  have c : ContinuousOn (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ G (D ∩ ring a b) (s y))) (D ∩ ring a' b') := by
    have c₁ : ContinuousOn (fun y => fderivWithin ℝ G (D ∩ ring a b) (s y)) (D ∩ ring a' b') :=
      (h.smooth.continuousOn_fderivWithin uW (by norm_num)).comp cs.continuousOn fun y hy => (inv y hy).1
    intro y hy
    obtain ⟨B,eB,-⟩ := dG (inv y hy).1
    have c₂ := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) B).continuousAt
    rw [eB] at c₂
    exact ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse) c₂ (c₁ y hy)
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiffOn_succ_iff_fderivWithin uW']
  exact ⟨fun y hy => (key hy).differentiableWithinAt,by simp,
    contDiffOn_zero.mpr (c.congr fun y hy => (key hy).fderivWithin (uW' y hy))⟩

end SteklovLean.Realization.Flux
