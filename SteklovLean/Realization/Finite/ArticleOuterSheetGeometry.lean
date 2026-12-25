module

public import SteklovLean.Realization.Finite.ArticlePregluingEnds

@[expose] public section

/-! Continuity and properness of the auxiliary exponential on retained
parameter sets, allowing unbounded height at the ends. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open AnnulusGraph (endpoint ExpEndpoint)
local notation "V₃" => ExteriorAmbient

theorem cylinderNormal_continuous (c : ℝ) : Continuous (articleAnnulusCylinderNormal c) := by
  have hz : Continuous (fun q : HalfCylinder (Real.artanh c) =>
      (AddCircle.homeomorphCircle' q.2 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.homeomorphCircle'.continuous.comp continuous_snd)
  have ht : Continuous (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs := Real.continuous_sinh.comp ht
  have hcosh := Real.continuous_cosh.comp ht
  have hn := (hcosh.inv₀ (fun _ => (Real.cosh_pos _).ne')).neg
  unfold articleAnnulusCylinderNormal
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hn.mul (Complex.continuous_re.comp hz)
  · exact hn.mul (Complex.continuous_im.comp hz)
  · simp only [Real.tanh_eq_sinh_div_cosh]
    exact hs.div hcosh (fun _ => (Real.cosh_pos _).ne')

theorem endpoint_relative :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p N : V₃) (t : ℝ), 1 ≤ ‖p‖ → ‖N‖ = 1 →
      |t| ≤ ε*‖p‖ →
      ContinuousAt endpoint ((p,N),t) ∧
      (∀ y, ExpEndpoint p N t y ↔ endpoint ((p,N),t) = y) ∧
      ‖p‖ ≤ 4 + 2*‖endpoint ((p,N),t)‖ := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,_,_,he⟩ := AnnulusGraph.compact_flow
  refine ⟨min (η/10) (1/10),by positivity,?_⟩
  intro p N t hp hn ht
  rcases le_total ‖p‖ 4 with h|h
  · have hq : (p,N) ∈ V := hK (AnnulusGraph.phase_ball (p := (p,N)) hp h hn.le
      (subset_closure (mem_ball_self (by norm_num))))
    have ht' : |t| < η/2 := by
      have hu := ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p))
      linarith [mul_le_mul_of_nonneg_left h hη.le]
    have E : endpoint =ᶠ[𝓝 ((p,N),t)] fun z => (β z).1 := by
      filter_upwards [(hV.prod isOpen_ball).mem_nhds
        (show ((p,N),t) ∈ V ×ˢ ball 0 (η/2) from ⟨hq,by simpa [mem_ball] using ht'⟩)]
        with z hz
      exact (he _ hz.1 z.2 (by simpa [mem_ball] using hz.2)).1
    have cβ := hβ.continuousOn.continuousAt ((hV.prod isOpen_ball).mem_nhds
      (show ((p,N),t) ∈ V ×ˢ ball 0 η from ⟨hq,by
        simpa [mem_ball] using (show |t| < η by linarith)⟩))
    exact ⟨cβ.fst.congr_of_eventuallyEq E,(he _ hq _ ht').2,
      by linarith [norm_nonneg (endpoint ((p,N),t))]⟩
  · have hu := ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg p))
    have hflat : 3+2*|t| *‖N‖ < ‖p‖ := by rw [hn]; linarith
    have G : Continuous (fun z : (V₃ × V₃) × ℝ => 3+2*|z.2| *‖z.1.2‖) := by fun_prop
    have E : endpoint =ᶠ[𝓝 ((p,N),t)] fun z => z.1.1 + z.2 • z.1.2 := by
      filter_upwards [G.continuousAt.eventually_lt
        (continuous_fst.fst.norm.continuousAt) hflat] with z hz
      exact (AnnulusGraph.relative_flat hz).1
    have H := AnnulusGraph.relative_flat hflat
    refine ⟨(show Continuous (fun z : (V₃ × V₃) × ℝ => z.1.1 + z.2 • z.1.2) by fun_prop)
      |>.continuousAt.congr_of_eventuallyEq E,?_,?_⟩
    · rw [H.1]
      exact H.2.1
    · rw [H.1]
      have hl := norm_sub_le (p+t • N) (t • N)
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,hn] at hl
      linarith

theorem outerSheet_proper :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ (D : Set (HalfCylinder (Real.artanh c))) (f : HalfCylinder (Real.artanh c) → ℝ),
      IsClosed D → ContinuousOn f D →
      (∀ q ∈ D, |f q| ≤ ε*‖annulusCylinderPosition c q‖) →
      ContinuousOn (outerSheet c f) D ∧ IsProperMap (D.domRestrict (outerSheet c f)) ∧
      IsClosed (outerSheet c f '' D) ∧
      ∀ q ∈ D, ∀ y, ExpEndpoint (annulusCylinderPosition c q) (articleAnnulusCylinderNormal c q)
        (f q) y ↔ outerSheet c f q = y := by
  obtain ⟨ε,hε,H⟩ := endpoint_relative
  refine ⟨ε,hε,?_⟩
  intro c hc hc1 D f hD hf hb
  have hN (q) : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  have hq (q) (hx : q ∈ D) := H _ _ _ (annulusCylinderPosition_exterior hc hc1 q) (hN q) (hb q hx)
  have hc' : ContinuousOn (outerSheet c f) D := by
    intro q hx
    exact (hq q hx).1.tendsto.comp
      (((annulusCylinderPosition_isClosedEmbedding hc hc1).continuous.prodMk
        (cylinderNormal_continuous c)).continuousWithinAt.prodMk (hf q hx)).tendsto
  have hp : IsProperMap (D.domRestrict (outerSheet c f)) := by
    have hP := ((annulusCylinderPosition_isClosedEmbedding hc hc1).comp
      hD.isClosedEmbedding_subtypeVal).isProperMap
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hc'.domRestrict,?_⟩
    intro K hK
    obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
    refine (hP.isCompact_preimage (isCompact_closedBall (0:V₃) (4+2*B))).of_isClosed_subset
      (hK.isClosed.preimage hc'.domRestrict) ?_
    intro q hx
    rw [mem_preimage,mem_closedBall,dist_zero_right]
    exact (hq q.val q.property).2.2.trans
      (by gcongr; exact hB (outerSheet c f q.val) hx)
  refine ⟨hc',hp,?_,fun q hx => (hq q hx).2.1⟩
  simpa only [Set.range_domRestrict] using hp.isClosedMap.isClosed_range


end SteklovLean.Realization.Finite.BridgeScale
