module

public import SteklovLean.Realization.Finite.AnnulusGraphJetHolder
public import SteklovLean.Realization.Finite.AnnulusGraphNormalHolder
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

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

theorem phase_components {S : Set Plane} {a B c : ℝ} (ho : IsOpen S)
    (hm : MemScaledHolder S 2 a 1 (normalPhase c))
    (hn : scaledHolderNorm S 2 a 1 (normalPhase c) ≤ B)
    (L : E × E →L[ℝ] E) (hl : ‖L‖ ≤ 1) :
    MemScaledHolder S 2 a 1 (L ∘ normalPhase c) ∧
    scaledHolderNorm S 2 a 1 (L ∘ normalPhase c) ≤ B := by
  exact ⟨memScaledHolder_linear_post ho.uniqueDiffOn L hm,
    (scaledHolderNorm_linear_post_le ho.uniqueDiffOn L hm).trans
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg hl).trans hn)⟩

theorem scaled_value_pair {S : Set Plane} {a B r : ℝ} {v : Plane → E}
    (ho : IsOpen S) (hv : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r v) (hn : scaledHolderNorm S 2 a r v ≤ B)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (h₁ : ContinuousAt v x) (h₂ : ContinuousAt v y) :
    r^a * ‖v x - v y‖ ≤ 2*B*dist x y^a := by
  have hr := hm.2.2.1
  have hb : 0 ≤ B := ENNReal.toReal_nonneg.trans hn
  have he : eScaledHolderNorm S 2 a r v ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hm.2.2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal hn
  have ht := hm.weighted_lower_jet_holder_le hv ho.uniqueDiffOn hd (by decide : 0 < 2)
  rw [eHolderSeminormOn_jet_zero,Nat.cast_zero,zero_add] at ht
  have hh := ht.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hh
  have hl : (1:ℝ) ≤ 2 := by norm_num
  have hh' : ENNReal.ofReal (r^a) * eHolderSeminormOn S a v ≤ ENNReal.ofReal (2*B) := by
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1-a ≤ 1 by linarith [hm.1])) hb))
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have : NeBot (𝓝[S ×ˢ S] (x,y)) := mem_closure_iff_nhdsWithin_neBot.mp hxy
  have hleft : ContinuousAt (fun z : Plane × Plane => r^a * ‖v z.1-v z.2‖) (x,y) :=
    continuousAt_const.mul ((h₁.comp (f := Prod.fst) continuousAt_fst).sub (h₂.comp (f := Prod.snd) continuousAt_snd)).norm
  have hright : ContinuousAt (fun z : Plane × Plane => 2*B * dist z.1 z.2^a) (x,y) :=
    continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const (Or.inr hm.1.le))
  refine le_of_tendsto_of_tendsto (hleft.continuousWithinAt (s := S ×ˢ S)) hright.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun z hz => ?_)
  exact holder_pair (by positivity) (by positivity) hh' hz.1 hz.2

theorem phase_value_pair {S : Set Plane} {a B : ℝ} {v : Plane → E}
    (ho : IsOpen S) (hv : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*1)
    (hm : MemScaledHolder S 2 a 1 v) (hn : scaledHolderNorm S 2 a 1 v ≤ B)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (h₁ : ContinuousAt v x) (h₂ : ContinuousAt v y) :
    ‖v x - v y‖ ≤ 2*B*dist x y^a := by
  simpa using scaled_value_pair ho hv hd hm hn hx hy h₁ h₂

theorem split_pair {S : Set Plane} {a B r : ℝ} {p v : Plane → E} {f : Plane → ℝ}
    (ho : IsOpen S) (hv : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hr1 : r ≤ 1)
    (hp : MemScaledHolder S 2 a 1 p) (hp' : scaledHolderNorm S 2 a 1 p ≤ B)
    (hn : MemScaledHolder S 2 a 1 v) (hn' : scaledHolderNorm S 2 a 1 v ≤ B)
    (hf : MemScaledHolder S 2 a r f) (hf' : scaledHolderNorm S 2 a r f ≤ r)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (px : ContDiffAt ℝ 2 p x) (py : ContDiffAt ℝ 2 p y)
    (vx : ContDiffAt ℝ 2 v x) (vy : ContDiffAt ℝ 2 v y)
    (fx : ContDiffAt ℝ 2 f x) (fy : ContDiffAt ℝ 2 f y) :
    let X := fun z => p z + f z • v z
    let Z := fun z : Plane => jet (v z) X z.1 z.2 r
    r^a * ‖Z x-Z y‖ ≤ (2*B+2*(productConstant 2 : ℝ)*B) * dist x y^a := by
  intro X Z
  have hr := hf.2.2.1
  have hb : 0 ≤ B := ENNReal.toReal_nonneg.trans hn'
  have h1 (u) (hu : u ∈ S) (w) (hw : w ∈ S) : dist u w ≤ 2*1 := by linarith [hd u hu w hw]
  have hra : r^a ≤ 1 := Real.rpow_le_one hr.le hr1 hf.1.le
  have hbase := closed_jet_pair ho hv h1 hp hp' hx hy px py
  rw [Real.one_rpow,one_mul,one_mul] at hbase
  have hvv := phase_value_pair ho hv h1 hn hn' hx hy vx.continuousAt vy.continuousAt
  let g := fun z => f z • v z
  have hvr := hn.change_radius hr
  have hvr' : scaledHolderNorm S 2 a r v ≤ B :=
    (scaledHolderNorm_radius_le hn hr le_rfl (by simpa using hr1 : r ≤ 1*1)).trans
      (by simpa using hn')
  have hg : MemScaledHolder S 2 a r g := hf.smul hv ho.uniqueDiffOn (by positivity) hd hvr
  have hg' : scaledHolderNorm S 2 a r g ≤ (productConstant 2 : ℝ)*r*B := by
    apply (scaledHolderNorm_bilinear_le hv ho.uniqueDiffOn 2 (ContinuousLinearMap.lsmul ℝ ℝ)
      hf hvr hd).trans
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity)
      ContinuousLinearMap.opNorm_lsmul_le) hf' ENNReal.toReal_nonneg (by positivity))
      hvr' ENNReal.toReal_nonneg (by positivity)
  have hcorr := closed_jet_pair ho hv hd hg hg' hx hy (fx.smul vx) (fy.smul vy)
  let P := fun z : Plane => jet (v z) p z.1 z.2 r
  let G := fun z : Plane => jet 0 g z.1 z.2 r
  have hP : ‖P x-P y‖ ≤ 2*B * dist x y^a := by
    have h := (jet_radius_pair (X := p) x y hr hr1).trans hbase
    rw [Prod.norm_def,max_le_iff] at h ⊢
    exact ⟨hvv,h.2⟩
  have he (z : Plane) (hz : ContDiffAt ℝ 2 p z) (hfz : ContDiffAt ℝ 2 f z)
      (hvz : ContDiffAt ℝ 2 v z) : Z z = G z + P z := by
    have heq : X-p = g := by ext1 w; simp [X,g]
    apply sub_eq_iff_eq_add.mp
    unfold Z P G
    rw [jet_sub (X := p) (Y := X) hz (hz.add (hfz.smul hvz)),heq]
  have hG : r^a * ‖G x-G y‖ ≤ 2*(productConstant 2 : ℝ)*B * dist x y^a := by
    apply le_of_mul_le_mul_left _ hr
    rw [mul_left_comm]
    exact hcorr.trans_eq (by ring)
  rw [he x px fx vx,he y py fy vy,add_sub_add_comm,add_mul,add_comm (2*B*_)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ r^a)).trans
    (by rw [mul_add]; exact add_le_add hG ((mul_le_of_le_one_left (norm_nonneg _) hra).trans hP))

theorem sheet_holder {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ R K : ℝ, 0 ≤ K ∧ ∀ {S T : Set Plane} {c t θ r : ℝ} {f : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 a r f → scaledHolderNorm S 2 a r f ≤ r →
      (∀ x ∈ T, ContDiffAt ℝ 2 f x ∧ |f x| ≤ 1/4 ∧
        1/2 ≤ annulusRadius c x.1 ∧ ‖annulusPosition c x.1 x.2‖ ≤ 4) →
      let J := fun x : Plane => jet (referenceNormal c f x.1 x.2) (sheet c f) x.1 x.2 r
      (∀ x ∈ T, ContDiffAt ℝ 2 (sheet c f) x ∧ ‖J x‖ ≤ R ∧ regularJet (J x) ∧ 1/32 ≤ detJet (J x)) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^a * ‖J x-J y‖ ≤ K * dist x y^a := by
  obtain ⟨R,hR⟩ := reference_bound
  obtain ⟨L,hL,h⟩ := reference_pair R
  obtain ⟨B,_,hB,_,_,hphase⟩ := phase_control 2 ha ha1
  have hl : 0 ≤ L := by linarith
  refine ⟨R,L*(2*B+2*(productConstant 2 : ℝ)*B),by positivity,?_⟩
  intro S T c t θ r f hc hc1 hp ho hv hsub ht hd hr1 hf hn hg J
  have hr := hf.2.2.1
  have hb (x) (hx : x ∈ T) (n : E) (hu : ‖n‖ = 1) :=
    hR n hc hc1 (hg x hx).2.2.2 hu hr hr1 (hg x hx).1
      (fun i hi => (closed_jet_bound ho hf hi (ht hx) (hg x hx).1).trans hn)
  constructor
  · intro x hx
    obtain ⟨hx',hval,hlo,_⟩ := hg x hx
    have hd' := hx'.differentiableAt (by simp)
    have ht' := (direction hd' ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
      rfl (by simp [Prod.norm_def])).1
    have ha' := (direction hd' ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
      rfl (by simp [Prod.norm_def])).1
    have hs : |f x*curvature c x.1| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul hval (curvature_le_two hc hc1 hlo) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hreg : regularJet (J x) := unit_normal (f := fun u v => f (u,v)) hc hc1 ht' ha' hs
    obtain ⟨hs',hr'⟩ := hb x hx _ hreg.1
    refine ⟨hs',hr',hreg,?_⟩
    apply le_trans _ (gram_lower (f := fun u v => f (u,v)) hc hc1 ht' ha' hs)
    nlinarith [show (1/2:ℝ)^4 ≤ annulusRadius c x.1 ^ 4 from pow_le_pow_left₀ (by norm_num) hlo 4]
  intro x hx y hy
  obtain ⟨hm,hm',_⟩ := hphase c t θ hc hc1 hp
  have hs := memScaledHolder_subset ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub hm
  have hs' := (scaledHolderNorm_subset_le ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub hm).trans hm'
  obtain ⟨h₁,h₁'⟩ := phase_components ho hs hs' _ (ContinuousLinearMap.norm_fst_le ..)
  obtain ⟨h₂,h₂'⟩ := phase_components ho hs hs' _ (ContinuousLinearMap.norm_snd_le ..)
  have hh (z) (hz : z ∈ T) : ContDiffAt ℝ 2 (normalPhase c) z := by
    obtain ⟨_,_,hj⟩ := phase_jets 2
    have hh := (hj c z.1 z.2 hc hc1 (hg z hz).2.2.2 0 (by simp)).1
    rw [add_zero] at hh
    exact hh.of_le (by simp)
  have hp' := split_pair ho hv hd hr1 h₁ h₁' h₂ h₂' hf hn (ht hx) (ht hy)
    (hh x hx).fst (hh y hy).fst (hh x hx).snd (hh y hy).snd (hg x hx).1 (hg y hy).1
  have hn' (z) (hz : z ∈ T) : ‖annulusNormal z.1 z.2‖ = 1 := by
    have he := annulusNormal_unit z.1 z.2
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (annulusNormal z.1 z.2)]
  have hpair := h (r := r) hc hc1 x y (hg x hx).2.2.1 (hg y hy).2.2.1
    (hg x hx).1 (hg y hy).1 (hg x hx).2.1 (hg y hy).2.1
    (hb x hx _ (hn' x hx)).2 (hb y hy _ (hn' y hy)).2
  apply (mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ r^a)).trans
  rw [mul_left_comm,mul_assoc L]
  exact mul_le_mul_of_nonneg_left hp' hl

theorem sheet_holder_transfer {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ r M : ℝ} {f : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 a r f → scaledHolderNorm S 2 a r f ≤ r →
      (∀ x ∈ T, ContDiffAt ℝ 2 f x ∧ |f x| ≤ 1/4 ∧
        1/2 ≤ annulusRadius c x.1 ∧ ‖annulusPosition c x.1 x.2‖ ≤ 4) →
      (∀ x ∈ T, ContDiffAt ℝ 2 (correction (normalPhase c) f) x) →
      MemScaledHolder S 2 a r (correction (normalPhase c) f) →
      scaledHolderNorm S 2 a r (correction (normalPhase c) f) ≤ M → M ≤ δ*r →
      let n := fun x : Plane => referenceNormal c f x.1 x.2
      ENNReal.ofReal (r^a) * eHolderSeminormOn T a
        (fun x => r^2 * jetTrace (jet (n x) (auxSheet c f) x.1 x.2 1) -
          r^2 * jetTrace (jet (n x) (sheet c f) x.1 x.2 1)) ≤ ENNReal.ofReal (C*M) := by
  obtain ⟨R,K,hK,h⟩ := sheet_holder ha ha1
  obtain ⟨δ,L,hδ,hL,htr⟩ := trace_holder_transfer R (b := 1/32) (by norm_num)
  refine ⟨δ/2,L*(K+δ+1)*2,by positivity,by positivity,?_⟩
  intro S T c t θ r M f hc hc1 hp ho hv hs ht hd hr1 hf hn hg hj hm hb hsmall n
  obtain ⟨hreg,hpair⟩ := h hc hc1 hp ho hv hs ht hd hr1 hf hn hg
  rw [← correction_eq] at hj hm hb
  rw [mul_assoc _ 2 M]
  refine htr (sheet c f) (auxSheet c f) n ho hv ht hd hm hb hK (by linarith) ?_ hpair
  intro x hx
  obtain ⟨hx',hx''⟩ := hreg x hx
  have hy := (hj x hx).add hx'
  change ContDiffAt ℝ 2 (auxSheet c f - sheet c f + sheet c f) x at hy
  rw [sub_add_cancel] at hy
  exact ⟨hx',hy,hx''⟩

end SteklovLean.Realization.Finite.AnnulusGraph


