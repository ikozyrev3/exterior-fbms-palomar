module

public import SteklovLean.Realization.Finite.ArticleForceCuts
public import SteklovLean.Realization.Finite.ArticlePhysicalCuts

@[expose] public section

/-! The seam alone controls pole exclusion, even if no coordinates for
the full interior of a recentered disk are available. -/
noncomputable section
open Set Topology Filter
open scoped unitInterval
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds ForceBallField

theorem chord_contract (θ : Real.Angle) (t : I) :
    angleChord ((t.val * θ.toReal : ℝ) : Real.Angle) ≤ angleChord θ := by
  have h (x : ℝ) (hx : |x| ≤ Real.pi) :
      angleChord (x : Real.Angle) = 2 * Real.sin (|x|/2) := by
    rw [angleChord_coe,mul_comm, norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      Real.abs_sin_eq_sin_abs_of_abs_le_pi]
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [Real.pi_pos]
  have ha := Real.Angle.abs_toReal_le_pi θ
  have ht : |t.val * θ.toReal| ≤ |θ.toReal| := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
  have he := h θ.toReal ha
  rw [Real.Angle.coe_toReal] at he
  rw [he,h _ (ht.trans ha)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_nonneg (t.val*θ.toReal),Real.pi_pos]) (by linarith) (by linarith)

variable {T : ℝ}

theorem chord_joined (p q : HalfCylinder T) :
    JoinedIn {x | cylinderPoleChordSeparation p x ≤ cylinderPoleChordSeparation p q} p q := by
  let θ : Real.Angle := q.2 - p.2
  let a : ℝ := q.1 - (p.1 : ℝ)
  let u := fun t : I => (p.1 : ℝ) + t.val*a
  have hu (t : I) : T ≤ u t := by
    unfold u a
    nlinarith [show T ≤ (p.1 : ℝ) from p.1.property,show T ≤ (q.1 : ℝ) from q.1.property,
      t.property.1,t.property.2]
  let f : I → HalfCylinder T := fun t => (⟨u t,hu t⟩,p.2 + ((t.val*θ.toReal : ℝ) :
    AddCircle (2*Real.pi)))
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ hu)
      (continuous_const.add ((AddCircle.continuous_mk' _).comp
        (continuous_subtype_val.mul continuous_const)))
    unfold u
    fun_prop
  have h0 : f 0 = p := by simp [f,u]
  have h1 : f 1 = q := by
    apply Prod.ext
    · exact Subtype.ext (by simp [f,u,a])
    · change p.2 + (((1:I).val*θ.toReal : ℝ) : AddCircle (2*Real.pi)) = q.2
      have H : (θ.toReal : AddCircle (2*Real.pi)) = q.2 - p.2 := Real.Angle.coe_toReal θ
      rw [show (1:I).val = 1 by rfl,one_mul,H]
      abel
  refine ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => ?_⟩
  change cylinderPoleChordSeparation p (f t) ≤ _
  unfold cylinderPoleChordSeparation
  apply add_le_add
  · change |u t - (p.1 : ℝ)| ≤ |a|
    rw [show u t - (p.1 : ℝ) = t.val*a by unfold u; ring,abs_mul,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
  · have h : (f t).2 - p.2 = ((t.val*θ.toReal : ℝ) : AddCircle (2*Real.pi)) :=
      add_sub_cancel_left _ _
    change angleChord ((f t).2 - p.2) ≤ _
    rw [h]
    exact chord_contract θ t

theorem chord_hits_rim (p q : HalfCylinder T) (D K : Set (HalfCylinder T))
    (hD : IsClosed D) (hK : IsClosed K) (hcover : D ∪ K = univ)
    (hp : p ∈ K) (hq : q ∈ D) :
    ∃ x ∈ D ∩ K, cylinderPoleChordSeparation p x ≤ cylinderPoleChordSeparation p q := by
  obtain ⟨f,hf⟩ := chord_joined p q
  have hu : (univ : Set I) ⊆ f ⁻¹' D ∪ f ⁻¹' K := by
    rw [← preimage_union,hcover,preimage_univ]
  obtain ⟨t,_,ht,ht'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (hD.preimage f.continuous) (hK.preimage f.continuous) hu
    ⟨1,mem_univ _,show f 1 ∈ D by simpa using hq⟩
    ⟨0,mem_univ _,show f 0 ∈ K by simpa using hp⟩
  exact ⟨f t,⟨ht,ht'⟩,hf t⟩

variable {c : ℝ}

def rimControl (ρ : ℝ) (D : Set (HalfCylinder (Real.artanh c)))
    (p : HalfCylinder (Real.artanh c)) : Prop :=
  ∃ S K : Set (HalfCylinder (Real.artanh c)), D ⊆ S ∧ IsClosed S ∧ IsClosed K ∧ S ∪ K = univ ∧ p ∈ K ∧
    ∀ x ∈ S ∩ K, ρ ≤ annulusPhysicalPoleRadiusBetween p x

theorem rimControl_chord (D : Set (HalfCylinder (Real.artanh c)))
    (p : HalfCylinder (Real.artanh c)) {ρ τ : ℝ} (h : rimControl ρ D p)
    (H : ∀ x, cylinderPoleChordSeparation p x < τ → annulusPhysicalPoleRadiusBetween p x < ρ) :
    ∀ q ∈ D, τ ≤ cylinderPoleChordSeparation p q := by
  obtain ⟨S,K,hsub,hS,hK,hu,hp,hb⟩ := h
  intro q hq
  obtain ⟨x,hx,hxq⟩ := chord_hits_rim p q S K hS hK hu hp (hsub hq)
  exact le_trans (le_of_not_gt fun hlt => (hb x hx).not_gt (H x hlt)) hxq


variable {U V : Type} [Fintype U] [Fintype V]

def rimCutEnds (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ {E : Type} [Finite E] (D : Fin 2 → Set (HalfCylinder (Real.artanh c)))
    (P : E → Set ExteriorAmbient),
    (∀ i, IsClosed (D i)) → (∀ i, IsCompact (closure ((D i)ᶜ))) →
    (∀ i j, rimControl (Real.sqrt τ) (D i) (A.fullPole j).val) →
    (∀ i j, rimControl (Real.sqrt τ) (D i) (boundaryCylinderPoint c (A.boundaryAngle j))) →
    (∀ e, IsCompact (P e)) →
    Nat.card (SourceEnd ↥(cutSheetUnion (doublingSheets τ d A) D P)) = 2

theorem rimCutEnds_of_window {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ i, ((A.fullPole i).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      0 < doublingSlope τ d A → properCutPair τ d A → rimCutEnds A τ d := by
  filter_upwards [waist_chord_physical hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d H hd hd1 v hv τ A ha hs hp
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  intro E _ D P hD hb hi hj
  apply properCutPair_two_ends hc.1 hc.2
    ((realizationCriticalParameter_criticality hd1.le).trans_ne hd.ne') hp hs D P hD hb
  intro i q hq
  refine ⟨fun j => rimControl_chord _ _ (hi i j) (fun x => H v hv _ x (ha j)) q hq,
    fun j => rimControl_chord _ _ (hj i j) (fun x => H v hv _ x ?_) q hq⟩
  change Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d + 2
  unfold realizationCriticalHeight
  linarith [Real.log_nonneg ((one_le_div hd).mpr hd1.le)]


theorem genusZero_rim_cut_ends (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      rimCutEnds (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  filter_upwards [genusZero_proper_cuts b,rimCutEnds_of_window (U := Fin 0) (V := ZMod b)
    (genusZeroGamma_pos b)] with d h K
  exact K _ le_rfl _ (fun i => Fin.elim0 i) h.1 h.2


end SteklovLean.Realization.Finite.BridgeScale
