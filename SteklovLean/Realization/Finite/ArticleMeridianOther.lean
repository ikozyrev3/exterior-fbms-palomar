module

public import SteklovLean.Realization.Finite.ArticleAngleIncrement
public import SteklovLean.Realization.Finite.ArticleMeridianLift

@[expose] public section

/-! The argument about another pole lifts over the entire local coordinate ball. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open Metric

theorem poleDisk_ball_lift {T r : ℝ} (p k : HalfCylinder T)
    (hr : 0 < r) (hr1 : r < Real.pi) (hm : r < (k.1 : ℝ) - T)
    (hd : 2*r ≤ cylinderPoleChordSeparation k p) :
    let U := {q | ‖cylinderPoleCoordinates k q‖ < r}
    ∃ f : C(↥U,ℝ), ∀ q : ↥U, (f q : Real.Angle) =
      (Complex.arg (poleDisk p (ofOriginal q.val)) : Real.Angle) := by
  intro U
  let B := ball (0 : ℝ × ℝ) r
  let _ : ContractibleSpace ↥B := (convex_ball _ _).contractibleSpace
    ⟨0,mem_ball_self hr⟩
  let _ : LocallyPathConnectedSpace ↥B := (convex_ball _ _).locallyPathConnectedSpace
  have bound (z : ↥B) : ‖z.val‖ < r := by simpa only [B,mem_ball,dist_zero_right] using z.property
  have height (z : ↥B) : T ≤ (k.1 : ℝ) + z.val.1 := by
    have h := norm_fst_le z.val
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1,bound z]
  let g : ↥B → HalfCylinder T := fun z =>
    (⟨(k.1 : ℝ) + z.val.1,height z⟩,k.2 + (z.val.2 : AddCircle (2*Real.pi)))
  have cg : Continuous g := (continuous_const.add continuous_subtype_val.fst).subtype_mk height
    |>.prodMk (continuous_const.add ((AddCircle.continuous_mk' _).comp continuous_subtype_val.snd))
  have ne (z : ↥B) : g z ≠ p := by
    intro e
    have h := hd
    rw [← e,cylinderPoleChordSeparation] at h
    simp only [g,add_sub_cancel_left] at h
    have a := norm_fst_le z.val
    have b := norm_snd_le z.val
    rw [Real.norm_eq_abs] at a b
    exact (not_lt_of_ge h) (by apply lt_of_le_of_lt (add_le_add a ((angleChord_coe_le_abs z.val.2).trans b)); linarith [bound z])
  let _ := cylinderFilledTopology T
  have ho := isOpenEmbedding_ofOriginal (cylinderSingleEndCharts T)
    (cylinderSingleEndRadii _) (cylinderSingleEndGeometry _).radius_pos
    (cylinderSingleEndGeometry _).target_eq
  let u := fun z => poleDisk p (ofOriginal (g z))
  have cu : Continuous u := (poleDisk_continuous p).comp (ho.continuous.comp cg)
  have nz (z) : u z ≠ 0 := fun e => ne z (ofOriginal_injective ((poleDisk_zero _ _).mp e))
  let a : C(↥B,Real.Angle) := ⟨fun z => Complex.arg (u z),
    continuous_iff_continuousAt.mpr fun z =>
      (Complex.continuousAt_arg_coe_angle (nz z)).comp (f := u) cu.continuousAt⟩
  let o : ↥B := ⟨0,mem_ball_self hr⟩
  obtain ⟨l,⟨_,hl⟩,_⟩ := angle_cover.existsUnique_continuousMap_lifts a o
    (a o).toReal (Real.Angle.coe_toReal _)
  let b : ↥U → ↥B := fun q => ⟨cylinderPoleCoordinates k q.val,by
    rw [show B = ball _ _ from rfl,mem_ball,dist_zero_right];exact q.property⟩
  have cb : Continuous b := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun q => ?_) _
    apply ContinuousAt.comp (f := @Subtype.val _ (· ∈ U))
      (cylinderPoleCoordinates_continuousAt_of_ne_cut k q.val ?_) continuous_subtype_val.continuousAt
    intro e
    have h := norm_snd_le (cylinderPoleCoordinates k q.val)
    rw [Real.norm_eq_abs] at h
    change |Real.Angle.toReal (q.val.2 - k.2)| ≤ ‖cylinderPoleCoordinates k q.val‖ at h
    rw [e,Real.Angle.coe_neg,Real.Angle.neg_coe_pi,Real.Angle.toReal_pi,abs_of_pos Real.pi_pos] at h
    exact (not_lt_of_ge h) (lt_trans q.property hr1)
  refine ⟨⟨l ∘ b,l.continuous.comp cb⟩,fun q => ?_⟩
  have eg : g (b q) = q.val := by
    apply Prod.ext
    · exact Subtype.ext (add_sub_cancel _ _)
    change k.2 + (Real.Angle.toReal (q.val.2 - k.2) : AddCircle (2*Real.pi)) = q.val.2
    rw [show (Real.Angle.toReal (q.val.2 - k.2) : AddCircle (2*Real.pi)) = q.val.2 - k.2 from
      Real.Angle.coe_toReal _]
    abel
  exact (congrFun hl (b q)).trans (by simp [a,u,eg])

variable {U V : Type} [Fintype U] [Fintype V] {c τ d κ : ℝ}
variable {A : FiniteDoublingData c U V}

theorem fullGraphs.other_seam_lift (h : fullGraphs A τ d)
    (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (ht : 0 < τ)
    (hs : fullShellControl A τ d κ) (hr : 400*Real.sqrt τ < Real.pi)
    (i : Fin 2) (j k : U)
    (hd : 2*(400*Real.sqrt τ) ≤ cylinderPoleChordSeparation (A.fullPole k).val (A.fullPole j).val) :
    ∃ f : C(Real.Angle,ℝ), ∀ φ : Real.Angle, (f φ : Real.Angle) =
      (Complex.arg (poleDisk (A.fullPole j).val
        (ofOriginal (h.sourceEdge hc hc1 ht i k φ).2.val)) : Real.Angle) := by
  obtain ⟨l,hl⟩ := poleDisk_ball_lift _ _ (by positivity) hr (hs i k).1 hd
  let q := fun φ => (h.sourceEdge hc hc1 ht i k φ).2.val
  have hq : Continuous q := by
    have hR : Continuous (fullRay (4*Real.sqrt τ)) :=
      (continuous_const.mul Real.Angle.continuous_cos).prodMk
        (continuous_const.mul Real.Angle.continuous_sin)
    apply (h hc hc1 i k).choose_spec.choose_spec.1.comp_continuous hR
    intro φ
    apply fullCircle_subset (Real.sqrt_pos.mpr ht)
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _
  have m (φ) := (h.seam_source_disk hc hc1 hn ht hs i k φ).1
  exact ⟨⟨fun φ => l ⟨q φ,m φ⟩,l.continuous.comp (hq.subtype_mk _)⟩,
    fun φ => hl ⟨q φ,m φ⟩⟩

open ForceBallField

open Classical in
def seamLifts (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (i : Fin 2) (j k : U), ∃ f : C(Real.Angle,ℝ), ∀ φ : Real.Angle,
    (f φ : Real.Angle) = (Complex.arg (poleDisk (A.fullPole j).val
      (ofOriginal (h.sourceEdge hc hc1 ht i k φ).2.val)) : Real.Angle) -
        (if k = j then φ else 0)

theorem matched_seamLifts (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
    z.val = input γ b (branchRadius γ b) d F →
    seamLifts (ForceBallField.referenceData γ b d z)
      (ForceBallField.referenceWaist γ b d) d := by
  obtain ⟨ε,he,he1,E⟩ := matched_seam_gap γ b
  obtain ⟨δ,hδ,H⟩ := fullGraphs.seam_lift (U := ZMod γ) (V := ZMod b)
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [E,P,matched_fullShellControl γ b one_pos,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b))
      (show 0 < min (δ/2) (ε/400) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d e p s t hd hd1 F hF z hz
  obtain ⟨z₁,h₁,_,_,_,hv,_⟩ := p F hF
  obtain ⟨z₂,h₂,_,hs⟩ := s F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  subst z₁ z₂
  obtain ⟨a,b'⟩ := le_min_iff.mp
    (show Real.sqrt (referenceWaist γ b d) ≤ _ from t _ hv)
  have hn := critical_neck_lower hd hd1
  intro h hc hc1 ht i j k
  by_cases eq : k = j
  · subst k
    simpa only [ite_true] using H h hc hc1 hn ht (by linarith) hs i j
  have gap := (e F hF z hz).1.2 (.inl k) (.inl j) (fun a => eq (Sum.inl.inj a))
  simp only [ite_eq_right eq,sub_zero]
  apply h.other_seam_lift hc hc1 hn ht hs (by linarith [Real.pi_gt_three])
  exact le_trans (by linarith : 2*(400*Real.sqrt (referenceWaist γ b d)) ≤ 6*ε) gap

end SteklovLean.Realization.Finite.BridgeScale
